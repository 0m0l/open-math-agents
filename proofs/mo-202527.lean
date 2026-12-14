import OMAStatements.S_mo_202527

/-!
# Counterexample to nontriviality of the generalized Radon kernel when dim X > dim Y

We instantiate `X = Circle × Circle` (dimension 2), `Y = Circle` (dimension 1), and
`Z = (Circle × Circle) × Circle` (dimension 3) with projections `p = Prod.fst`,
`q = Prod.snd`, and a strictly positive `C^∞` density `m = K · μZ` whose Fourier modes
pair every character `(z₁, z₂) ↦ z₁^(-m) z₂^(-n)` on `X` with a distinct positive mode
`w^(α(m,n))` on `Y`. Every smooth `φ` in `ker(R)` has vanishing Fourier moments and hence
vanishes identically by Stone-Weierstrass on `C(Circle × Circle, ℂ)`.
-/

namespace OMA.P_mo_202527

open scoped Manifold ContDiff ComplexConjugate NNReal
open MeasureTheory Set Filter

noncomputable local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
noncomputable local instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle
local instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩

abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)
abbrev T1 : Type := Circle
abbrev T2 : Type := Circle × Circle
abbrev Z3 : Type := (Circle × Circle) × Circle

/-- Continuous linear equivalence between 1-dimensional Euclidean space and `ℝ`. -/
noncomputable def e1Equiv : E1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Continuous linear equivalence between the model space of `Z3` and `(ℝ × ℝ) × ℝ`. -/
noncomputable def e3Equiv : ((E1 × E1) × E1) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (e1Equiv.prodCongr e1Equiv).prodCongr e1Equiv

/-! ### Smoothness of projections as submersions -/

lemma isSubmersion_fst {E HX X F HY Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ E HX)
    [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace HY] (IY : ModelWithCorners ℝ F HY)
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y] :
    Manifold.IsSubmersion (IX.prod IY) IX ∞ (Prod.fst : X × Y → X) := by
  refine ⟨F, inferInstance, inferInstance, fun ⟨x, y⟩ => ?_⟩
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (E × F))
    ((chartAt HX x).prod (chartAt HY y)) (chartAt HX x)
    ⟨mem_chart_source HX x, mem_chart_source HY y⟩
    (mem_chart_source HX x)
    (IsManifold.mem_maximalAtlas_prod
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y))
    (IsManifold.chart_mem_maximalAtlas x)
    (fun ⟨_, _⟩ hab => hab.1) ?_
  intro u hu
  simp only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.prod_target,
    ModelWithCorners.range_prod, modelWithCorners_prod_coe_symm,
    Set.mem_inter_iff, Set.mem_prod] at hu
  have hu1 : u.1 ∈ range IX := hu.2.1
  have ht1 : IX.symm u.1 ∈ (chartAt HX x).target := hu.1.1
  change ((chartAt HX x).extend IX)
      (((chartAt HX x).symm (IX.symm u.1), (chartAt HY y).symm (IY.symm u.2)).1) = u.1
  dsimp [OpenPartialHomeomorph.extend]
  rw [(chartAt HX x).right_inv ht1, IX.right_inv hu1]

lemma isSubmersion_snd {E HX X F HY Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ E HX)
    [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace HY] (IY : ModelWithCorners ℝ F HY)
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y] :
    Manifold.IsSubmersion (IX.prod IY) IY ∞ (Prod.snd : X × Y → Y) := by
  refine ⟨E, inferInstance, inferInstance, fun ⟨x, y⟩ => ?_⟩
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodComm ℝ E F)
    ((chartAt HX x).prod (chartAt HY y)) (chartAt HY y)
    ⟨mem_chart_source HX x, mem_chart_source HY y⟩
    (mem_chart_source HY y)
    (IsManifold.mem_maximalAtlas_prod
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y))
    (IsManifold.chart_mem_maximalAtlas y)
    (fun ⟨_, _⟩ hab => hab.2) ?_
  intro u hu
  simp only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.prod_target,
    ModelWithCorners.range_prod, modelWithCorners_prod_coe_symm,
    Set.mem_inter_iff, Set.mem_prod] at hu
  have hu2 : u.2 ∈ range IY := hu.2.2
  have ht2 : IY.symm u.2 ∈ (chartAt HY y).target := hu.1.2
  change ((chartAt HY y).extend IY)
      (((chartAt HX x).symm (IX.symm u.1), (chartAt HY y).symm (IY.symm u.2)).2) = u.2
  dsimp [OpenPartialHomeomorph.extend]
  rw [(chartAt HY y).right_inv ht2, IY.right_inv hu2]

/-! ### Encoding `ℤ × ℤ` into positive integers and rapid-decay weights -/

def zToNat (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1

lemma zToNat_injective : Function.Injective zToNat := by
  intro x y h
  unfold zToNat at h
  split_ifs at h with hx hy hy
  · omega
  · have hyneg : y < 0 := Int.lt_of_not_ge hy
    omega
  · have hxneg : x < 0 := Int.lt_of_not_ge hx
    omega
  · have hxneg : x < 0 := Int.lt_of_not_ge hx
    have hyneg : y < 0 := Int.lt_of_not_ge hy
    omega

lemma natAbs_le_zToNat (z : ℤ) : z.natAbs ≤ zToNat z := by
  unfold zToNat
  split_ifs <;> omega

lemma add_le_pair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have : b ≤ b * b := Nat.le_mul_self b
    omega
  · have : 0 ≤ a * a := Nat.zero_le _
    omega

def alpha (p : ℤ × ℤ) : ℕ :=
  Nat.pair (zToNat p.1) (zToNat p.2) + 1

lemma alpha_pos (p : ℤ × ℤ) : 0 < alpha p := by
  unfold alpha
  omega

lemma alpha_injective : Function.Injective alpha := by
  intro p q h
  unfold alpha at h
  have hp : Nat.pair (zToNat p.1) (zToNat p.2) = Nat.pair (zToNat q.1) (zToNat q.2) := by
    omega
  have hu := congrArg Nat.unpair hp
  simp only [Nat.unpair_pair] at hu
  exact Prod.ext (zToNat_injective (congrArg Prod.fst hu))
    (zToNat_injective (congrArg Prod.snd hu))

lemma natAbs_sum_le_two_mul_alpha (p : ℤ × ℤ) :
    p.1.natAbs + p.2.natAbs + alpha p ≤ 2 * alpha p := by
  have h1 := natAbs_le_zToNat p.1
  have h2 := natAbs_le_zToNat p.2
  have h3 := add_le_pair (zToNat p.1) (zToNat p.2)
  unfold alpha
  omega

noncomputable def weight (p : ℤ × ℤ) : ℝ :=
  1 / ((Nat.factorial (alpha p) : ℝ) * 4 ^ alpha p)

lemma weight_pos (p : ℤ × ℤ) : 0 < weight p := by
  unfold weight
  positivity

lemma weight_nonneg (p : ℤ × ℤ) : 0 ≤ weight p :=
  (weight_pos p).le

lemma summable_weight_mul_pow (r : ℕ) :
    Summable (fun p : ℤ × ℤ => weight p * (2 * (alpha p : ℝ)) ^ r) := by
  have hbase : Summable (fun k : ℕ => (2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ r)).const_smul ((2 : ℝ) ^ r)
  have hcomp : Summable (fun p : ℤ × ℤ =>
      (2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ alpha p / (Nat.factorial (alpha p) : ℝ))) :=
    hbase.comp_injective alpha_injective
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (weight_nonneg p) (by positivity))
    (fun p => ?_) hcomp
  have hk_le : (alpha p : ℝ) ≤ (2 : ℝ) ^ alpha p := by
    exact_mod_cast (Nat.lt_pow_self (n := alpha p) one_lt_two).le
  have hpow : (2 * (alpha p : ℝ)) ^ r ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ alpha p := by
    calc (2 * (alpha p : ℝ)) ^ r
        = (2 : ℝ) ^ r * (alpha p : ℝ) ^ r := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ alpha p) ^ r := by gcongr
      _ = (2 : ℝ) ^ r * (2 : ℝ) ^ (alpha p * r) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ r * (2 : ℝ) ^ (r * alpha p) := by rw [mul_comm (alpha p) r]
      _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ alpha p := by rw [pow_mul]
  have hfour : (1 : ℝ) ≤ 4 ^ alpha p := by
    exact_mod_cast Nat.one_le_pow (alpha p) 4 (by norm_num)
  unfold weight
  rw [one_div]
  calc ((Nat.factorial (alpha p) : ℝ) * 4 ^ alpha p)⁻¹ * (2 * (alpha p : ℝ)) ^ r
      ≤ (Nat.factorial (alpha p) : ℝ)⁻¹ * ((2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ alpha p) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hfour
    _ = (2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ alpha p / (Nat.factorial (alpha p) : ℝ)) := by
          ring

lemma summable_weight : Summable weight := by
  simpa using summable_weight_mul_pow 0

lemma tsum_weight_le_one_third : ∑' p : ℤ × ℤ, weight p ≤ 1 / 3 := by
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h => by omega)
  have hinj : Function.Injective (fun p : ℤ × ℤ => alpha p - 1) := by
    intro p q h
    have hp := alpha_pos p
    have hq := alpha_pos q
    have hadd := congrArg (· + 1) h
    simp only [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq] at hadd
    exact alpha_injective hadd
  have hle : ∀ p : ℤ × ℤ, weight p ≤ (1 / 4 : ℝ) ^ ((alpha p - 1) + 1) := by
    intro p
    have hp := alpha_pos p
    rw [Nat.sub_add_cancel hp]
    unfold weight
    have hfac : (1 : ℝ) ≤ Nat.factorial (alpha p) := by
      exact_mod_cast Nat.factorial_pos (alpha p)
    calc 1 / ((Nat.factorial (alpha p) : ℝ) * 4 ^ alpha p)
        ≤ 1 / (1 * 4 ^ alpha p) := by gcongr
      _ = (1 / 4 : ℝ) ^ alpha p := by simp [one_div, inv_pow]
  have h1 : ∑' p : ℤ × ℤ, weight p ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
    summable_weight.tsum_le_tsum_of_inj (fun p => alpha p - 1) hinj
      (fun _ _ => by positivity) hle hgeom
  have hval : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = 1 / 3 := by
    have hmul : (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) =
        (fun k : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by
      ext k; ring
    rw [hmul, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Smoothness of the real-coordinate series and lifted kernel on `Z3` -/

noncomputable def angleLin (p : ℤ × ℤ) : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
  ((-p.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) +
  ((-p.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) +
  ((alpha p : ℝ) • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))

lemma angleLin_apply (p : ℤ × ℤ) (θ : (ℝ × ℝ) × ℝ) :
    angleLin p θ = (-p.1 : ℝ) * θ.1.1 + (-p.2 : ℝ) * θ.1.2 + (alpha p : ℝ) * θ.2 := by
  simp [angleLin]

lemma norm_angleLin_le (p : ℤ × ℤ) : ‖angleLin p‖ ≤ 2 * (alpha p : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
  rw [angleLin_apply, Real.norm_eq_abs]
  have h1 : |θ.1.1| ≤ ‖θ‖ := (abs_le.mpr (by
    have hfst : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
    have hx : |θ.1.1| ≤ ‖θ.1‖ := norm_fst_le θ.1
    have := hx.trans hfst
    exact ⟨neg_le_of_abs_le this, le_of_abs_le this⟩))
  have h2 : |θ.1.2| ≤ ‖θ‖ := (abs_le.mpr (by
    have hfst : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
    have hy : |θ.1.2| ≤ ‖θ.1‖ := norm_snd_le θ.1
    have := hy.trans hfst
    exact ⟨neg_le_of_abs_le this, le_of_abs_le this⟩))
  have h3 : |θ.2| ≤ ‖θ‖ := norm_snd_le θ
  have habs1 : |(-p.1 : ℝ)| = (p.1.natAbs : ℝ) := by
    rw [abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs2 : |(-p.2 : ℝ)| = (p.2.natAbs : ℝ) := by
    rw [abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsum : (p.1.natAbs : ℝ) + (p.2.natAbs : ℝ) + (alpha p : ℝ) ≤ 2 * (alpha p : ℝ) := by
    exact_mod_cast natAbs_sum_le_two_mul_alpha p
  calc |(-p.1 : ℝ) * θ.1.1 + (-p.2 : ℝ) * θ.1.2 + (alpha p : ℝ) * θ.2|
      ≤ |(-p.1 : ℝ) * θ.1.1 + (-p.2 : ℝ) * θ.1.2| + |(alpha p : ℝ) * θ.2| := abs_add_le _ _
    _ ≤ (|(-p.1 : ℝ) * θ.1.1| + |(-p.2 : ℝ) * θ.1.2|) + |(alpha p : ℝ) * θ.2| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ = (p.1.natAbs : ℝ) * |θ.1.1| + (p.2.natAbs : ℝ) * |θ.1.2| + (alpha p : ℝ) * |θ.2| := by
          simp only [abs_mul, habs1, habs2, Nat.abs_cast]
    _ ≤ (p.1.natAbs : ℝ) * ‖θ‖ + (p.2.natAbs : ℝ) * ‖θ‖ + (alpha p : ℝ) * ‖θ‖ := by
          gcongr
    _ = ((p.1.natAbs : ℝ) + (p.2.natAbs : ℝ) + (alpha p : ℝ)) * ‖θ‖ := by ring
    _ ≤ (2 * (alpha p : ℝ)) * ‖θ‖ := by gcongr

lemma norm_iteratedFDeriv_cos_le (r : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ r Real.cos y‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by ring, Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_cos_le_one y
  · subst hk
    rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_sin_le_one y

noncomputable def kernelReal (θ : (ℝ × ℝ) × ℝ) : ℝ :=
  2 + ∑' p : ℤ × ℤ, weight p * Real.cos (angleLin p θ)

lemma contDiff_kernelReal : ContDiff ℝ ∞ kernelReal := by
  refine contDiff_const.add ?_
  refine contDiff_tsum (v := fun r p => weight p * (2 * (alpha p : ℝ)) ^ r) ?_
    (fun r _ => summable_weight_mul_pow r) ?_
  · intro p
    exact contDiff_const.mul (Real.contDiff_cos.comp (angleLin p).contDiff)
  · intro r p θ _
    let mulW : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (weight p)
    have hfun : (fun x => weight p * Real.cos (angleLin p x)) =
        (mulW ∘ (Real.cos ∘ angleLin p)) := by
      ext x; simp [mulW, smul_eq_mul, mul_comm]
    have hc : ContDiff ℝ ∞ (Real.cos ∘ angleLin p) := Real.contDiff_cos.comp (angleLin p).contDiff
    have hrle : ((r : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [hfun, mulW.iteratedFDeriv_comp_left hc.contDiffAt hrle]
    have hmul_le := mulW.norm_iteratedFDeriv_comp_left hc.contDiffAt (x := θ) hrle
    have hmul_norm : ‖mulW‖ ≤ weight p := by
      refine ContinuousLinearMap.opNorm_le_bound _ (weight_nonneg p) fun t => ?_
      simp [mulW, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p), mul_comm]
    have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ r Real.cos (angleLin p θ)) (fun _ : Fin r => angleLin p)
    have hprod : (∏ _i : Fin r, ‖angleLin p‖) = ‖angleLin p‖ ^ r := by simp
    rw [hprod] at hcomp
    have hcos := norm_iteratedFDeriv_cos_le r (angleLin p θ)
    have hlin := norm_angleLin_le p
    calc ‖mulW.compContinuousMultilinearMap
            (iteratedFDeriv ℝ r (Real.cos ∘ angleLin p) θ)‖
        = ‖iteratedFDeriv ℝ r (mulW ∘ (Real.cos ∘ angleLin p)) θ‖ := by
            rw [mulW.iteratedFDeriv_comp_left hc.contDiffAt hrle]
      _ ≤ ‖mulW‖ * ‖iteratedFDeriv ℝ r (Real.cos ∘ angleLin p) θ‖ := hmul_le
      _ = ‖mulW‖ * ‖(iteratedFDeriv ℝ r Real.cos (angleLin p θ)).compContinuousLinearMap
            (fun _ : Fin r => angleLin p)‖ := by
            rw [(angleLin p).iteratedFDeriv_comp_right Real.contDiff_cos θ hrle]
      _ ≤ weight p * (‖iteratedFDeriv ℝ r Real.cos (angleLin p θ)‖ * ‖angleLin p‖ ^ r) := by
            gcongr
            · exact weight_nonneg p
      _ ≤ weight p * (1 * (2 * (alpha p : ℝ)) ^ r) := by
            gcongr
            · exact weight_nonneg p
      _ = weight p * (2 * (alpha p : ℝ)) ^ r := by ring

noncomputable def kernelTerm (p : ℤ × ℤ) (z : Z3) : ℝ :=
  weight p * (((z.1.1 : ℂ) ^ (-p.1) * (z.1.2 : ℂ) ^ (-p.2) * (z.2 : ℂ) ^ (alpha p : ℤ)).re)

noncomputable def kernelFun (z : Z3) : ℝ :=
  2 + ∑' p : ℤ × ℤ, kernelTerm p z

lemma kernelTerm_abs_le (p : ℤ × ℤ) (z : Z3) : |kernelTerm p z| ≤ weight p := by
  unfold kernelTerm
  rw [abs_mul, abs_of_pos (weight_pos p)]
  have hnorm : ‖(z.1.1 : ℂ) ^ (-p.1) * (z.1.2 : ℂ) ^ (-p.2) * (z.2 : ℂ) ^ (alpha p : ℤ)‖ = 1 := by
    simp [Circle.norm_coe]
  have hre : |((z.1.1 : ℂ) ^ (-p.1) * (z.1.2 : ℂ) ^ (-p.2) * (z.2 : ℂ) ^ (alpha p : ℤ)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq hnorm
  exact mul_le_of_le_one_right (weight_nonneg p) hre

lemma summable_kernelTerm (z : Z3) : Summable (fun p => kernelTerm p z) :=
  summable_weight.of_norm_bounded (fun p => by simpa [Real.norm_eq_abs] using kernelTerm_abs_le p z)

lemma kernelFun_bounds (z : Z3) : 1 ≤ kernelFun z ∧ kernelFun z ≤ 3 := by
  have hsum : |∑' p : ℤ × ℤ, kernelTerm p z| ≤ 1 / 3 := by
    calc |∑' p : ℤ × ℤ, kernelTerm p z|
        ≤ ∑' p : ℤ × ℤ, |kernelTerm p z| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_kernelTerm z).norm
      _ ≤ ∑' p : ℤ × ℤ, weight p :=
            (summable_kernelTerm z).abs.tsum_le_tsum (fun p => kernelTerm_abs_le p z) summable_weight
      _ ≤ 1 / 3 := tsum_weight_le_one_third
  have hneg := neg_le_of_abs_le hsum
  have hpos := le_of_abs_le hsum
  unfold kernelFun
  exact ⟨by linarith, by linarith⟩

lemma one_le_kernelFun (z : Z3) : 1 ≤ kernelFun z := (kernelFun_bounds z).1
lemma kernelFun_le_three (z : Z3) : kernelFun z ≤ 3 := (kernelFun_bounds z).2
lemma kernelFun_pos (z : Z3) : 0 < kernelFun z := by linarith [one_le_kernelFun z]

lemma kernelFun_comp_exp (θ : (ℝ × ℝ) × ℝ) :
    kernelFun ((Circle.exp θ.1.1, Circle.exp θ.1.2), Circle.exp θ.2) = kernelReal θ := by
  unfold kernelFun kernelReal kernelTerm
  congr 1
  refine tsum_congr fun p => ?_
  congr 1
  have h1 : (Circle.exp θ.1.1 : ℂ) ^ (-p.1) = Complex.exp (((-p.1 : ℝ) * θ.1.1 : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have h2 : (Circle.exp θ.1.2 : ℂ) ^ (-p.2) = Complex.exp (((-p.2 : ℝ) * θ.1.2 : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have h3 : (Circle.exp θ.2 : ℂ) ^ (alpha p : ℤ) =
      Complex.exp (((alpha p : ℝ) * θ.2 : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul]
  have hcast : (((-p.1 : ℝ) * θ.1.1 : ℝ) + ((-p.2 : ℝ) * θ.1.2 : ℝ) + ((alpha p : ℝ) * θ.2 : ℝ) : ℂ) =
      ((-p.1 : ℝ) * θ.1.1 + (-p.2 : ℝ) * θ.1.2 + (alpha p : ℝ) * θ.2 : ℝ) := by
    push_cast; rfl
  rw [hcast, Complex.exp_ofReal_mul_I_re, angleLin_apply]

/-! ### Local `arcsin` charts on `Circle` and smoothness of `kernelFun` -/

lemma exists_exp_eq (z₀ : Circle) : ∃ t₀ : ℝ, Circle.exp t₀ = z₀ := by
  obtain ⟨θ, hθ⟩ := AddCircle.homeomorphCircle'.surjective z₀
  induction θ using QuotientAddGroup.induction_on with
  | H t => exact ⟨t, hθ⟩

lemma mem_Ioo_pi_div_two_of_cos_pos {δ : ℝ} (hδ : δ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : 0 < Real.cos δ) : δ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rcases hδ with ⟨h1, h2⟩
  constructor
  · by_contra hle
    push Not at hle
    have hcos_le : Real.cos δ ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith
  · by_contra hle
    push Not at hle
    have hcos_le : Real.cos δ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith

lemma circle_exp_arcsin_eq {u : Circle} (hu : 0 < (u : ℂ).re) :
    Circle.exp (Real.arcsin (u : ℂ).im) = u := by
  ext
  rw [Circle.coe_exp, Complex.exp_mul_I]
  have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have him_sq : (u : ℂ).im ^ 2 < 1 := by nlinarith [sq_nonneg (u : ℂ).re, hu]
  have hsin : Real.sin (Real.arcsin (u : ℂ).im) = (u : ℂ).im :=
    Real.sin_arcsin (by nlinarith) (by nlinarith)
  have hcos : Real.cos (Real.arcsin (u : ℂ).im) = (u : ℂ).re := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (u : ℂ).im ^ 2 = (u : ℂ).re ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hu.le]
  apply Complex.ext
  · simp [Complex.cos_ofReal_re, hcos]
  · simp [Complex.sin_ofReal_re, hsin]

noncomputable def circleRealChart (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    OpenPartialHomeomorph Circle ℝ where
  toFun z := t₀ + Real.arcsin ((z * z₀⁻¹ : Circle) : ℂ).im
  invFun t := Circle.exp t
  source := { z : Circle | 0 < ((z * z₀⁻¹ : Circle) : ℂ).re }
  target := Set.Ioo (t₀ - Real.pi / 2) (t₀ + Real.pi / 2)
  map_source' z hz := by
    have hsq : ((z * z₀⁻¹ : Circle) : ℂ).re ^ 2 + ((z * z₀⁻¹ : Circle) : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe (z * z₀⁻¹)
    have hre_pos : 0 < ((z * z₀⁻¹ : Circle) : ℂ).re ^ 2 := sq_pos_of_pos hz
    have him_sq : ((z * z₀⁻¹ : Circle) : ℂ).im ^ 2 < 1 := by linarith
    have him1 : ((z * z₀⁻¹ : Circle) : ℂ).im < 1 := by
      by_contra h
      push Not at h
      have : 1 ≤ ((z * z₀⁻¹ : Circle) : ℂ).im * ((z * z₀⁻¹ : Circle) : ℂ).im := by nlinarith
      linarith [show ((z * z₀⁻¹ : Circle) : ℂ).im ^ 2 =
        ((z * z₀⁻¹ : Circle) : ℂ).im * ((z * z₀⁻¹ : Circle) : ℂ).im from sq _]
    have him2 : -1 < ((z * z₀⁻¹ : Circle) : ℂ).im := by
      by_contra h
      push Not at h
      have : 1 ≤ ((z * z₀⁻¹ : Circle) : ℂ).im * ((z * z₀⁻¹ : Circle) : ℂ).im := by nlinarith
      linarith [show ((z * z₀⁻¹ : Circle) : ℂ).im ^ 2 =
        ((z * z₀⁻¹ : Circle) : ℂ).im * ((z * z₀⁻¹ : Circle) : ℂ).im from sq _]
    have ha := Real.arcsin_lt_pi_div_two.mpr him1
    have hb := Real.neg_pi_div_two_lt_arcsin.mpr him2
    exact ⟨by linarith, by linarith⟩
  map_target' t ht := by
    change 0 < ((Circle.exp t * z₀⁻¹ : Circle) : ℂ).re
    have hexp : Circle.exp t * z₀⁻¹ = Circle.exp (t - t₀) := by
      rw [← ht₀, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
    rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  left_inv' z hz := by
    have h := circle_exp_arcsin_eq hz
    rw [Circle.exp_add, ht₀, h, mul_comm z z₀⁻¹, mul_inv_cancel_left]
  right_inv' t ht := by
    have hexp : Circle.exp t * z₀⁻¹ = Circle.exp (t - t₀) := by
      rw [← ht₀, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
    rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.arcsin_sin (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  open_source := by
    refine isOpen_lt continuous_const ?_
    exact Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_mul_const z₀⁻¹))
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine continuous_const.add (Real.continuous_arcsin.comp ?_)
    exact Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_mul_const z₀⁻¹))
  continuousOn_invFun := Circle.exp.continuous.continuousOn

noncomputable def circleChart (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    OpenPartialHomeomorph Circle E1 :=
  (circleRealChart z₀ t₀ ht₀).transHomeomorph e1Equiv.symm.toHomeomorph

lemma circleChart_mem_maximalAtlas (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    circleChart z₀ t₀ ht₀ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro z hz
    have hmul : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w * z₀⁻¹) :=
      contMDiff_id.mul contMDiff_const
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) :=
      contMDiff_coe_sphere
    have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => ((w * z₀⁻¹ : Circle) : ℂ).im) :=
      Complex.imCLM.contDiff.contMDiff.comp (hcoe.comp hmul)
    have hsq : ((z * z₀⁻¹ : Circle) : ℂ).re ^ 2 + ((z * z₀⁻¹ : Circle) : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe (z * z₀⁻¹)
    have hz_pos : 0 < ((z * z₀⁻¹ : Circle) : ℂ).re := hz
    have him_ne1 : ((z * z₀⁻¹ : Circle) : ℂ).im ≠ 1 := by
      intro heq
      rw [heq] at hsq
      nlinarith [hz_pos]
    have him_ne_neg1 : ((z * z₀⁻¹ : Circle) : ℂ).im ≠ -1 := by
      intro heq
      rw [heq] at hsq
      nlinarith [hz_pos]
    have harcsin : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arcsin ((z * z₀⁻¹ : Circle) : ℂ).im :=
      (Real.contDiffAt_arcsin him_ne_neg1 him_ne1).contMDiffAt
    have harc_comp : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
        (Real.arcsin ∘ (fun w : Circle => ((w * z₀⁻¹ : Circle) : ℂ).im)) z :=
      harcsin.comp z (him z)
    have hreal : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleRealChart z₀ t₀ ht₀) z :=
      contMDiffAt_const.add harc_comp
    have hchart : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (circleChart z₀ t₀ ht₀) z :=
      (e1Equiv.symm.contDiff.contMDiff.contMDiffAt).comp z hreal
    exact hchart.contMDiffWithinAt
  · intro x _
    have h1 : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun y : E1 => Circle.exp (e1Equiv y)) :=
      contMDiff_circleExp.comp e1Equiv.contDiff.contMDiff
    exact (h1 x).contMDiffWithinAt

lemma contMDiff_kernelFun :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ kernelFun := by
  intro z₀
  obtain ⟨t₁₀, ht₁₀⟩ := exists_exp_eq z₀.1.1
  obtain ⟨t₂₀, ht₂₀⟩ := exists_exp_eq z₀.1.2
  obtain ⟨t₃₀, ht₃₀⟩ := exists_exp_eq z₀.2
  let e₁ := circleChart z₀.1.1 t₁₀ ht₁₀
  let e₂ := circleChart z₀.1.2 t₂₀ ht₂₀
  let e₃ := circleChart z₀.2 t₃₀ ht₃₀
  let eZ := (e₁.prod e₂).prod e₃
  have heZ_atlas : eZ ∈ IsManifold.maximalAtlas (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ Z3 :=
    IsManifold.mem_maximalAtlas_prod
      (IsManifold.mem_maximalAtlas_prod
        (circleChart_mem_maximalAtlas z₀.1.1 t₁₀ ht₁₀)
        (circleChart_mem_maximalAtlas z₀.1.2 t₂₀ ht₂₀))
      (circleChart_mem_maximalAtlas z₀.2 t₃₀ ht₃₀)
  have hz₀_mem : z₀ ∈ eZ.source := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 < ((z₀.1.1 * z₀.1.1⁻¹ : Circle) : ℂ).re; simp
    · change 0 < ((z₀.1.2 * z₀.1.2⁻¹ : Circle) : ℂ).re; simp
    · change 0 < ((z₀.2 * z₀.2⁻¹ : Circle) : ℂ).re; simp
  have hwritten : ContMDiffWithinAt
      𝓘(ℝ, (E1 × E1) × E1) 𝓘(ℝ, ℝ) ∞
      ((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) ∘ kernelFun ∘
        (eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))).symm)
      ((eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))).symm ⁻¹' eZ.source ∩
        range (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)))
      ((eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))) z₀) := by
    have hcomp : ContMDiff 𝓘(ℝ, (E1 × E1) × E1) 𝓘(ℝ, ℝ) ∞ (kernelReal ∘ e3Equiv) :=
      (contDiff_kernelReal.comp e3Equiv.contDiff).contMDiff
    have heq : ((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) ∘ kernelFun ∘
        (eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))).symm) = (kernelReal ∘ e3Equiv) := by
      ext x
      change kernelFun ((Circle.exp (e1Equiv x.1.1), Circle.exp (e1Equiv x.1.2)),
        Circle.exp (e1Equiv x.2)) = kernelReal (e3Equiv x)
      exact kernelFun_comp_exp (e3Equiv x)
    rw [heq]
    exact (hcomp _).contMDiffWithinAt
  have hwithin := (OpenPartialHomeomorph.contMDiffWithinAt_writtenInExtend_iff
    heZ_atlas (IsManifold.chart_mem_maximalAtlas (kernelFun z₀))
    hz₀_mem (mem_univ _) (fun _ _ => mem_univ _)).mp hwritten
  exact hwithin.contMDiffAt (eZ.open_source.mem_nhds hz₀_mem)

/-! ### Measures on `Circle`, `T2`, `Z3` and smooth density verification -/

noncomputable def μCircle : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' (volume : Measure (AddCircle (2 * Real.pi)))

instance instIsFiniteMeasureCircle : IsFiniteMeasure μCircle := by
  refine ⟨?_⟩
  rw [μCircle, Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, AddCircle.measure_univ]
  exact ENNReal.ofReal_lt_top

instance isOpenPosMeasure_μCircle : Measure.IsOpenPosMeasure μCircle := by
  refine ⟨fun U hU hne => ?_⟩
  rw [μCircle, Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable hU.measurableSet]
  have hU' : IsOpen (AddCircle.homeomorphCircle' ⁻¹' U) :=
    hU.preimage AddCircle.homeomorphCircle'.continuous
  obtain ⟨z, hz⟩ := hne
  have hne' : (AddCircle.homeomorphCircle' ⁻¹' U).Nonempty :=
    ⟨AddCircle.homeomorphCircle'.symm z, by
      rw [Set.mem_preimage, AddCircle.homeomorphCircle'.apply_symm_apply]; exact hz⟩
  exact (hU'.measure_pos volume hne').ne'

noncomputable def μT2 : Measure T2 := μCircle.prod μCircle
noncomputable def μZ3 : Measure Z3 := μT2.prod μCircle

instance : IsFiniteMeasure μT2 := Measure.prod.instIsFiniteMeasure μCircle μCircle
instance : IsFiniteMeasure μZ3 := Measure.prod.instIsFiniteMeasure μT2 μCircle

instance isOpenPosMeasure_μT2 : Measure.IsOpenPosMeasure μT2 := by
  unfold μT2
  infer_instance

lemma measurePreserving_circleExp (a : ℝ) :
    MeasurePreserving Circle.exp (volume.restrict (Set.Ioc a (a + 2 * Real.pi))) μCircle := by
  have h1 := AddCircle.measurePreserving_mk (2 * Real.pi) a
  have h2 : MeasurePreserving AddCircle.homeomorphCircle'
      (volume : Measure (AddCircle (2 * Real.pi))) μCircle :=
    ⟨AddCircle.homeomorphCircle'.continuous.measurable, rfl⟩
  exact h2.comp h1

lemma circleRealChart_map_μCircle (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    Measure.map (circleRealChart z₀ t₀ ht₀)
      (μCircle.restrict (circleRealChart z₀ t₀ ht₀).source) =
      volume.restrict (circleRealChart z₀ t₀ ht₀).target := by
  let c := circleRealChart z₀ t₀ ht₀
  have ha : MeasurePreserving Circle.exp
      (volume.restrict (Set.Ioc (t₀ - Real.pi) (t₀ + Real.pi))) μCircle := by
    convert measurePreserving_circleExp (t₀ - Real.pi) using 2
    ring
  have hpre : Circle.exp ⁻¹' c.source ∩ Set.Ioc (t₀ - Real.pi) (t₀ + Real.pi) = c.target := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨ht, h1, h2⟩
      have hexp : Circle.exp t * z₀⁻¹ = Circle.exp (t - t₀) := by
        rw [← ht₀, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
      have hcos : 0 < Real.cos (t - t₀) := by
        change 0 < ((Circle.exp t * z₀⁻¹ : Circle) : ℂ).re at ht
        rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at ht
        exact ht
      have hmem := mem_Ioo_pi_div_two_of_cos_pos ⟨by linarith, by linarith⟩ hcos
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · intro ht
      exact ⟨c.map_target ht, by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hrest : μCircle.restrict c.source = Measure.map Circle.exp (volume.restrict c.target) := by
    rw [← ha.map_eq, Measure.restrict_map Circle.exp.continuous.measurable c.open_source.measurableSet]
    rw [Measure.restrict_restrict (Circle.exp.continuous.measurable c.open_source.measurableSet), hpre]
  have hc_meas : Measurable c :=
    (continuous_const.add (Real.continuous_arcsin.comp
      (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_mul_const z₀⁻¹))))).measurable
  rw [hrest, Measure.map_map hc_meas Circle.exp.continuous.measurable]
  have hcomp : (fun t => c (Circle.exp t)) =ᵐ[volume.restrict c.target] id :=
    ae_restrict_of_forall_mem isOpen_Ioo.measurableSet fun t ht => c.right_inv ht
  change Measure.map (fun t => c (Circle.exp t)) (volume.restrict c.target) =
    volume.restrict (circleRealChart z₀ t₀ ht₀).target
  exact (Measure.map_congr hcomp).trans Measure.map_id

lemma circleChart_map_μCircle (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    Measure.map (circleChart z₀ t₀ ht₀)
      (μCircle.restrict (circleChart z₀ t₀ ht₀).source) =
      Measure.map e1Equiv.symm (volume.restrict (circleRealChart z₀ t₀ ht₀).target) := by
  have hc_meas : Measurable (circleRealChart z₀ t₀ ht₀) :=
    (continuous_const.add (Real.continuous_arcsin.comp
      (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_mul_const z₀⁻¹))))).measurable
  have hmap : (circleChart z₀ t₀ ht₀ : Circle → E1) = e1Equiv.symm ∘ circleRealChart z₀ t₀ ht₀ := rfl
  rw [hmap, ← Measure.map_map e1Equiv.symm.continuous.measurable hc_meas]
  exact congrArg (Measure.map e1Equiv.symm) (circleRealChart_map_μCircle z₀ t₀ ht₀)

noncomputable def mRadon : Measure Z3 :=
  μZ3.withDensity (fun z => ENNReal.ofReal (kernelFun z))

lemma isFiniteMeasure_mRadon : IsFiniteMeasure mRadon := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have hcont : Continuous kernelFun := contMDiff_kernelFun.continuous
  exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

lemma map_withDensity_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (f : α → β) (hf : Measurable f) (g : β → ENNReal) (hg : Measurable g) :
    Measure.map f (ν.withDensity (g ∘ f)) = (ν.map f).withDensity g := by
  ext s hs
  have hind : (fun a => (f ⁻¹' s).indicator (g ∘ f) a) = fun a => s.indicator g (f a) := by
    ext a
    by_cases ha : f a ∈ s <;> simp [ha]
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs, hind,
    lintegral_map (hg.indicator hs) hf]

private lemma measurable_circleChart (z₀ : Circle) (t₀ : ℝ) (ht₀ : Circle.exp t₀ = z₀) :
    Measurable (circleChart z₀ t₀ ht₀) := by
  have hc : Measurable (circleRealChart z₀ t₀ ht₀) :=
    (continuous_const.add (Real.continuous_arcsin.comp
      (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_mul_const z₀⁻¹))))).measurable
  exact e1Equiv.symm.continuous.measurable.comp hc

lemma kernel_isSmoothPositiveDensity :
    OMA.S_mo_202527.IsSmoothPositiveDensity (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) mRadon := by
  have hvol2 : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume :=
    Measure.volume_eq_prod ℝ ℝ
  have hvol3 : (volume : Measure ((ℝ × ℝ) × ℝ)) = (volume : Measure (ℝ × ℝ)).prod volume :=
    Measure.volume_eq_prod (ℝ × ℝ) ℝ
  have hinv3 : Measure.IsAddLeftInvariant (volume : Measure ((ℝ × ℝ) × ℝ)) := by
    refine ⟨fun a => ?_⟩
    have hmap_add : (fun x : (ℝ × ℝ) × ℝ => a + x) =
        Prod.map (Prod.map (a.1.1 + ·) (a.1.2 + ·)) (a.2 + ·) := rfl
    have ha1 : Measurable (fun t : ℝ => a.1.1 + t) := measurable_const_add _
    have ha2 : Measurable (fun t : ℝ => a.1.2 + t) := measurable_const_add _
    have ha3 : Measurable (fun t : ℝ => a.2 + t) := measurable_const_add _
    rw [hvol3, hvol2, hmap_add, ← Measure.map_prod_map _ _ (ha1.prodMap ha2) ha3,
      ← Measure.map_prod_map _ _ ha1 ha2,
      map_add_left_eq_self volume a.1.1,
      map_add_left_eq_self volume a.1.2,
      map_add_left_eq_self volume a.2]
  have : (volume : Measure ((ℝ × ℝ) × ℝ)).IsAddHaarMeasure := ⟨⟩
  refine ⟨isFiniteMeasure_mRadon, Measure.map e3Equiv.symm volume,
    e3Equiv.symm.isAddHaarMeasure_map volume, fun z₀ => ?_⟩
  obtain ⟨t₁₀, ht₁₀⟩ := exists_exp_eq z₀.1.1
  obtain ⟨t₂₀, ht₂₀⟩ := exists_exp_eq z₀.1.2
  obtain ⟨t₃₀, ht₃₀⟩ := exists_exp_eq z₀.2
  let c₁ := circleRealChart z₀.1.1 t₁₀ ht₁₀
  let c₂ := circleRealChart z₀.1.2 t₂₀ ht₂₀
  let c₃ := circleRealChart z₀.2 t₃₀ ht₃₀
  let e₁ := circleChart z₀.1.1 t₁₀ ht₁₀
  let e₂ := circleChart z₀.1.2 t₂₀ ht₂₀
  let e₃ := circleChart z₀.2 t₃₀ ht₃₀
  let eZ := (e₁.prod e₂).prod e₃
  refine ⟨eZ, ⟨⟨by change 0 < ((z₀.1.1 * z₀.1.1⁻¹ : Circle) : ℂ).re; simp,
    by change 0 < ((z₀.1.2 * z₀.1.2⁻¹ : Circle) : ℂ).re; simp⟩,
    by change 0 < ((z₀.2 * z₀.2⁻¹ : Circle) : ℂ).re; simp⟩,
    IsManifold.mem_maximalAtlas_prod
      (IsManifold.mem_maximalAtlas_prod
        (circleChart_mem_maximalAtlas z₀.1.1 t₁₀ ht₁₀)
        (circleChart_mem_maximalAtlas z₀.1.2 t₂₀ ht₂₀))
      (circleChart_mem_maximalAtlas z₀.2 t₃₀ ht₃₀),
    fun x => kernelReal (e3Equiv x),
    (contDiff_kernelReal.comp e3Equiv.contDiff).contDiffOn, ?_, ?_⟩
  · intro x _
    change 0 < kernelReal ((e1Equiv x.1.1, e1Equiv x.1.2), e1Equiv x.2)
    rw [← kernelFun_comp_exp]
    exact kernelFun_pos _
  · have hm_source : eZ.source = (e₁.source ×ˢ e₂.source) ×ˢ e₃.source := rfl
    have hext_eq : (eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) : Z3 → (E1 × E1) × E1) = eZ := rfl
    have hext_tgt : (eZ.extend (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))).target = eZ.target := by
      ext ⟨⟨a, b⟩, c⟩
      simp only [OpenPartialHomeomorph.extend_target, Set.mem_inter_iff]
      have hmem : ((a, b), c) ∈ range (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) := by
        simp
      exact ⟨fun h => h.1, fun h => ⟨h, hmem⟩⟩
    rw [hext_eq, hext_tgt]
    have hZ_meas : Measurable (eZ : Z3 → (E1 × E1) × E1) :=
      ((measurable_circleChart z₀.1.1 t₁₀ ht₁₀).prodMap (measurable_circleChart z₀.1.2 t₂₀ ht₂₀)).prodMap
        (measurable_circleChart z₀.2 t₃₀ ht₃₀)
    have he3_tgt : e3Equiv.symm ⁻¹' eZ.target = (c₁.target ×ˢ c₂.target) ×ˢ c₃.target := by
      ext ⟨⟨x₁, x₂⟩, x₃⟩
      simp [eZ, e₁, e₂, e₃, c₁, c₂, c₃, circleChart, e3Equiv]
    have hmap_μZ : Measure.map eZ (μZ3.restrict eZ.source) =
        (Measure.map e3Equiv.symm volume).restrict eZ.target := by
      rw [hm_source, μZ3, μT2]
      rw [← Measure.prod_restrict (e₁.source ×ˢ e₂.source) e₃.source]
      rw [← Measure.prod_restrict e₁.source e₂.source]
      have hm1 := measurable_circleChart z₀.1.1 t₁₀ ht₁₀
      have hm2 := measurable_circleChart z₀.1.2 t₂₀ ht₂₀
      have hm3 := measurable_circleChart z₀.2 t₃₀ ht₃₀
      have he1s := e1Equiv.symm.continuous.measurable
      have h12 : Measure.map (Prod.map e₁ e₂) ((μCircle.restrict e₁.source).prod (μCircle.restrict e₂.source)) =
          Measure.map (Prod.map e1Equiv.symm e1Equiv.symm)
            ((volume.restrict c₁.target).prod (volume.restrict c₂.target)) := by
        rw [← Measure.map_prod_map _ _ hm1 hm2, ← Measure.map_prod_map _ _ he1s he1s,
          circleChart_map_μCircle, circleChart_map_μCircle]
      have h123 : Measure.map (eZ : Z3 → (E1 × E1) × E1)
          (((μCircle.restrict e₁.source).prod (μCircle.restrict e₂.source)).prod (μCircle.restrict e₃.source)) =
          Measure.map e3Equiv.symm
            (((volume.restrict c₁.target).prod (volume.restrict c₂.target)).prod (volume.restrict c₃.target)) := by
        have hmap_eq : (eZ : Z3 → (E1 × E1) × E1) = Prod.map (Prod.map e₁ e₂) e₃ := rfl
        have he3_eq : (e3Equiv.symm : ((ℝ × ℝ) × ℝ) → (E1 × E1) × E1) =
            Prod.map (Prod.map e1Equiv.symm e1Equiv.symm) e1Equiv.symm := rfl
        rw [hmap_eq, ← Measure.map_prod_map _ _ (hm1.prodMap hm2) hm3, h12, circleChart_map_μCircle]
        rw [Measure.map_prod_map _ _ (he1s.prodMap he1s) he1s]
        rw [← he3_eq]
      rw [h123]
      rw [Measure.prod_restrict c₁.target c₂.target]
      rw [Measure.prod_restrict (c₁.target ×ˢ c₂.target) c₃.target]
      rw [← hvol2, ← hvol3]
      rw [Measure.restrict_map e3Equiv.symm.continuous.measurable eZ.open_target.measurableSet, he3_tgt]
    have hρ_eq : ∀ z ∈ eZ.source, kernelFun z = kernelReal (e3Equiv (eZ z)) := by
      intro z hz
      have hleft : eZ.symm (eZ z) = z := eZ.left_inv hz
      change kernelFun z = kernelReal ((e1Equiv (eZ z).1.1, e1Equiv (eZ z).1.2), e1Equiv (eZ z).2)
      rw [← kernelFun_comp_exp]
      exact congrArg kernelFun hleft.symm
    rw [mRadon, restrict_withDensity eZ.open_source.measurableSet]
    have hwd : (μZ3.restrict eZ.source).withDensity (fun z => ENNReal.ofReal (kernelFun z)) =
        (μZ3.restrict eZ.source).withDensity ((fun x => ENNReal.ofReal (kernelReal (e3Equiv x))) ∘ eZ) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem eZ.open_source.measurableSet] with z hz
      exact congrArg ENNReal.ofReal (hρ_eq z hz)
    rw [hwd]
    have hg_meas : Measurable (fun x => ENNReal.ofReal (kernelReal (e3Equiv x))) :=
      (ENNReal.continuous_ofReal.comp (contDiff_kernelReal.continuous.comp e3Equiv.continuous)).measurable
    rw [map_withDensity_comp (μZ3.restrict eZ.source) eZ hZ_meas
      (fun x => ENNReal.ofReal (kernelReal (e3Equiv x))) hg_meas, hmap_μZ]

/-! ### Fourier computation and Stone-Weierstrass -/

lemma integral_circle_zpow (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂μCircle = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  have ha := measurePreserving_circleExp 0
  have hcont : Continuous (fun z : Circle => (z : ℂ) ^ n) :=
    continuous_subtype_val.zpow₀ n (fun z => Or.inl (Circle.coe_ne_zero z))
  rw [← ha.map_eq, integral_map ha.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [zero_add, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have heq : ∀ t : ℝ, (Circle.exp t : ℂ) ^ n = Complex.exp (((n : ℂ) * Complex.I) * t) := by
    intro t
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; ring
  simp_rw [heq]
  split_ifs with hn
  · subst hn
    simp
  · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero)]
    have hexp : Complex.exp ((n : ℂ) * Complex.I * (2 * Real.pi)) = 1 := by
      rw [show (n : ℂ) * Complex.I * (2 * Real.pi) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    simp [hexp]

lemma radon_kernel_eq_zero (φ : T2 → ℝ)
    (hker : OMA.S_mo_202527.InRadonKernel ((𝓡 1).prod (𝓡 1)) (𝓡 1) Prod.fst Prod.snd mRadon φ) :
    φ = 0 := by
  rcases hker with ⟨hφ_smooth, hφ_int⟩
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hmoments : ∀ m₀ n₀ : ℤ,
      ∫ x : T2, (φ x : ℂ) * (x.1 : ℂ) ^ (-m₀) * (x.2 : ℂ) ^ (-n₀) ∂μT2 = 0 := by
    intro m₀ n₀
    let k₀ : ℤ := (alpha (m₀, n₀) : ℤ)
    have hk₀_pos : 0 < k₀ := Int.natCast_pos.mpr (alpha_pos (m₀, n₀))
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
    have hzpow : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ) ^ (-k₀)) := by
      have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
      have hconjPow : ContDiff ℝ ∞ (fun c : ℂ => (Complex.conjCLE c) ^ k₀.toNat) :=
        Complex.conjCLE.contDiff.pow k₀.toNat
      have heq : (fun w : Circle => (w : ℂ) ^ (-k₀)) =
          (fun w : Circle => (Complex.conjCLE (w : ℂ)) ^ k₀.toNat) := by
        ext w
        rw [Complex.conjCLE_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
          ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
        congr 1
        have : (k₀.toNat : ℤ) = k₀ := Int.toNat_of_nonneg hk₀_pos.le
        linarith
      rw [heq]
      exact hconjPow.contMDiff.comp hcoe
    let ψ₁ : T1 → ℝ := fun w => ((w : ℂ) ^ (-k₀)).re
    let ψ₂ : T1 → ℝ := fun w => ((w : ℂ) ^ (-k₀)).im
    have hψ₁ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ₁ := Complex.reCLM.contDiff.contMDiff.comp hzpow
    have hψ₂ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ₂ := Complex.imCLM.contDiff.contMDiff.comp hzpow
    have hint1 := hφ_int ψ₁ hψ₁
    have hint2 := hφ_int ψ₂ hψ₂
    have hk_cont : Continuous kernelFun := contMDiff_kernelFun.continuous
    have hm_int (ψ : T1 → ℝ) :
        ∫ z : Z3, φ z.1 * ψ z.2 ∂mRadon = ∫ z : Z3, kernelFun z * (φ z.1 * ψ z.2) ∂μZ3 := by
      unfold mRadon
      have hnn : (fun z : Z3 => ENNReal.ofReal (kernelFun z)) =
          (fun z : Z3 => ((Real.toNNReal ∘ kernelFun) z : ENNReal)) := by
        ext z; rfl
      rw [hnn, integral_withDensity_eq_integral_smul
        (continuous_real_toNNReal.comp hk_cont).measurable]
      refine integral_congr_ae (ae_of_all μZ3 fun z => ?_)
      change (kernelFun z).toNNReal • (φ z.1 * ψ z.2) = kernelFun z * (φ z.1 * ψ z.2)
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (kernelFun z) (kernelFun_pos z).le]
    rw [hm_int ψ₁] at hint1
    rw [hm_int ψ₂] at hint2
    have hC_int1 : Integrable (fun z : Z3 => kernelFun z * (φ z.1 * ψ₁ z.2)) μZ3 :=
      (hk_cont.mul ((hφ_cont.comp continuous_fst).mul (hψ₁.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (α := Z3) _)
    have hC_int2 : Integrable (fun z : Z3 => kernelFun z * (φ z.1 * ψ₂ z.2)) μZ3 :=
      (hk_cont.mul ((hφ_cont.comp continuous_fst).mul (hψ₂.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (α := Z3) _)
    have hzeroC : ∫ z : Z3, (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀) ∂μZ3 = 0 := by
      have heq_cplx : (fun z : Z3 => (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀)) =
          fun z : Z3 => ((kernelFun z * (φ z.1 * ψ₁ z.2) : ℝ) : ℂ) +
            Complex.I * ((kernelFun z * (φ z.1 * ψ₂ z.2) : ℝ) : ℂ) := by
        ext z
        apply Complex.ext <;> simp [ψ₁, ψ₂, mul_comm, mul_left_comm, mul_assoc]
      have h1C : Integrable (fun z : Z3 => ((kernelFun z * (φ z.1 * ψ₁ z.2) : ℝ) : ℂ)) μZ3 :=
        (Complex.continuous_ofReal.comp
          (hk_cont.mul ((hφ_cont.comp continuous_fst).mul (hψ₁.continuous.comp continuous_snd)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (α := Z3) _)
      have h2C : Integrable
          (fun z : Z3 => Complex.I * ((kernelFun z * (φ z.1 * ψ₂ z.2) : ℝ) : ℂ)) μZ3 :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hk_cont.mul ((hφ_cont.comp continuous_fst).mul (hψ₂.continuous.comp continuous_snd))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (α := Z3) _)
      rw [heq_cplx, integral_add h1C h2C, integral_const_mul]
      have hir1 : ∫ z : Z3, ((kernelFun z * (φ z.1 * ψ₁ z.2) : ℝ) : ℂ) ∂μZ3 =
          ((∫ z : Z3, kernelFun z * (φ z.1 * ψ₁ z.2) ∂μZ3 : ℝ) : ℂ) := integral_complex_ofReal
      have hir2 : ∫ z : Z3, ((kernelFun z * (φ z.1 * ψ₂ z.2) : ℝ) : ℂ) ∂μZ3 =
          ((∫ z : Z3, kernelFun z * (φ z.1 * ψ₂ z.2) ∂μZ3 : ℝ) : ℂ) := integral_complex_ofReal
      rw [hir1, hir2, hint1, hint2]
      simp
    obtain ⟨C, hC_bound⟩ := isCompact_univ.bddAbove_image hφ_cont.abs.continuousOn
    have hC : ∀ x : T2, |φ x| ≤ C := fun x => hC_bound ⟨x, mem_univ x, rfl⟩
    have hC_nonneg : 0 ≤ C := (abs_nonneg (φ (1, 1))).trans (hC (1, 1))
    let fTerm (p : ℤ × ℤ) (z : Z3) : ℂ :=
      (φ z.1 : ℂ) * (kernelTerm p z : ℂ) * (z.2 : ℂ) ^ (-k₀)
    have hf_cont (p : ℤ × ℤ) : Continuous (fTerm p) := by
      refine ((Complex.continuous_ofReal.comp (hφ_cont.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp ?_)).mul
        ((continuous_subtype_val.comp continuous_snd).zpow₀ (-k₀)
          (fun z => Or.inl (Circle.coe_ne_zero z.2)))
      refine continuous_const.mul (Complex.continuous_re.comp ?_)
      have c1 : Continuous (fun z : Z3 => (z.1.1 : ℂ) ^ (-p.1)) :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).zpow₀ (-p.1)
          (fun z => Or.inl (Circle.coe_ne_zero z.1.1))
      have c2 : Continuous (fun z : Z3 => (z.1.2 : ℂ) ^ (-p.2)) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).zpow₀ (-p.2)
          (fun z => Or.inl (Circle.coe_ne_zero z.1.2))
      have c3 : Continuous (fun z : Z3 => (z.2 : ℂ) ^ (alpha p : ℤ)) :=
        (continuous_subtype_val.comp continuous_snd).zpow₀ (alpha p : ℤ)
          (fun z => Or.inl (Circle.coe_ne_zero z.2))
      exact (c1.mul c2).mul c3
    have htsum_eq : (fun z : Z3 => (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀)) =
        fun z : Z3 => (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) + ∑' p : ℤ × ℤ, fTerm p z := by
      ext z
      have hsumm : Summable (fun p => (kernelTerm p z : ℂ)) :=
        Complex.summable_ofReal.mpr (summable_kernelTerm z)
      have hmul1 : ((∑' p : ℤ × ℤ, kernelTerm p z : ℝ) : ℂ) = ∑' p : ℤ × ℤ, (kernelTerm p z : ℂ) :=
        Complex.ofReal_tsum (fun p => kernelTerm p z)
      unfold kernelFun fTerm
      have h2 : (φ z.1 : ℂ) * 2 * (z.2 : ℂ) ^ (-k₀) =
          2 * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) := by ring
      have hsum2 : (φ z.1 : ℂ) * (∑' p : ℤ × ℤ, (kernelTerm p z : ℂ)) * (z.2 : ℂ) ^ (-k₀) =
          ∑' p : ℤ × ℤ, (φ z.1 : ℂ) * (kernelTerm p z : ℂ) * (z.2 : ℂ) ^ (-k₀) := by
        rw [← hsumm.tsum_mul_left, ← (hsumm.mul_left (φ z.1 : ℂ)).tsum_mul_right]
      rw [Complex.ofReal_add, Complex.ofReal_ofNat, hmul1, mul_add, add_mul, h2, hsum2]
    have h0_const : ∫ z : Z3, (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) ∂μZ3 = 0 := by
      rw [integral_const_mul]
      have hcont_base : Continuous (fun z : Z3 => (φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) :=
        (Complex.continuous_ofReal.comp (hφ_cont.comp continuous_fst)).mul
          ((continuous_subtype_val.comp continuous_snd).zpow₀ (-k₀)
            (fun z => Or.inl (Circle.coe_ne_zero z.2)))
      have hint_base : Integrable (fun z : Z3 => (φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) μZ3 :=
        hcont_base.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hprod := MeasureTheory.integral_prod _ hint_base
      have hne0 : (-k₀ : ℤ) ≠ 0 := by omega
      rw [μZ3, hprod]
      simp_rw [MeasureTheory.integral_const_mul, integral_circle_zpow (-k₀),
        if_neg hne0, mul_zero, integral_zero, mul_zero]
    have hbound : ∀ p : ℤ × ℤ, ∀ z : Z3, ‖fTerm p z‖ ≤ C * weight p := by
      intro p z
      unfold fTerm
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        norm_zpow, Circle.norm_coe, one_zpow, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hC z.1) (kernelTerm_abs_le p z) (abs_nonneg _) hC_nonneg
    have hterm_int (p : ℤ × ℤ) : Integrable (fTerm p) μZ3 :=
      (hf_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (α := Z3) _)
    have hsum_norm : Summable (fun p : ℤ × ℤ => ∫ z : Z3, ‖fTerm p z‖ ∂μZ3) := by
      refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun z => norm_nonneg _))
        (fun p => ?_) (summable_weight.mul_left (C * (μZ3 Set.univ).toReal))
      calc ∫ z : Z3, ‖fTerm p z‖ ∂μZ3
          ≤ ∫ _z : Z3, C * weight p ∂μZ3 :=
            integral_mono (hterm_int p).norm (integrable_const _) (hbound p)
        _ = C * (μZ3 Set.univ).toReal * weight p := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
            ring
    have h2_cont : Continuous (fun z : Z3 => (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀))) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp (hφ_cont.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).zpow₀ (-k₀)
          (fun z => Or.inl (Circle.coe_ne_zero z.2))))
    have h2_int : Integrable (fun z : Z3 => (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀))) μZ3 :=
      h2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfull_cont : Continuous
        (fun z : Z3 => (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀)) :=
      ((Complex.continuous_ofReal.comp (hφ_cont.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp hk_cont)).mul
        ((continuous_subtype_val.comp continuous_snd).zpow₀ (-k₀)
          (fun z => Or.inl (Circle.coe_ne_zero z.2)))
    have hfull_int : Integrable
        (fun z : Z3 => (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀)) μZ3 :=
      hfull_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htsum_integrable : Integrable (fun z : Z3 => ∑' p : ℤ × ℤ, fTerm p z) μZ3 := by
      have hdiff : (fun z : Z3 => ∑' p : ℤ × ℤ, fTerm p z) =
          fun z : Z3 => (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀) -
            (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) := by
        ext z
        have hz : (φ z.1 : ℂ) * (kernelFun z : ℂ) * (z.2 : ℂ) ^ (-k₀) =
            (2 : ℂ) * ((φ z.1 : ℂ) * (z.2 : ℂ) ^ (-k₀)) + ∑' p : ℤ × ℤ, fTerm p z :=
          congrFun htsum_eq z
        rw [hz]
        ring
      rw [hdiff]
      exact hfull_int.sub h2_int
    rw [htsum_eq, integral_add h2_int htsum_integrable, h0_const, zero_add,
      ← integral_tsum_of_summable_integral_norm hterm_int hsum_norm] at hzeroC
    have heval (p : ℤ × ℤ) : ∫ z : Z3, fTerm p z ∂μZ3 =
        if p = (m₀, n₀) then (weight (m₀, n₀) : ℂ) * (Real.pi : ℂ) *
          ∫ x : T2, (φ x : ℂ) * (x.1 : ℂ) ^ (-m₀) * (x.2 : ℂ) ^ (-n₀) ∂μT2
        else 0 := by
      have hterm_prod : ∫ z : Z3, fTerm p z ∂μZ3 =
          ∫ x : T2, ∫ w : T1, fTerm p (x, w) ∂μCircle ∂μT2 :=
        MeasureTheory.integral_prod _ (hterm_int p)
      rw [hterm_prod]
      have hinner (x : T2) : ∫ w : T1, fTerm p (x, w) ∂μCircle =
          if p = (m₀, n₀) then (weight (m₀, n₀) : ℂ) * (Real.pi : ℂ) *
            ((φ x : ℂ) * (x.1 : ℂ) ^ (-m₀) * (x.2 : ℂ) ^ (-n₀))
          else 0 := by
        let uX : ℂ := (x.1 : ℂ) ^ (-p.1) * (x.2 : ℂ) ^ (-p.2)
        have hre_split (w : T1) : ((kernelTerm p (x, w) : ℝ) : ℂ) =
            (weight p : ℂ) * ((1 / 2 : ℂ) * (uX * (w : ℂ) ^ (alpha p : ℤ) +
              (star uX) * (w : ℂ) ^ (-(alpha p : ℤ)))) := by
          unfold kernelTerm
          push_cast
          congr 1
          have hc : ((uX * (w : ℂ) ^ (alpha p : ℤ)).re : ℂ) =
              (1 / 2 : ℂ) * (uX * (w : ℂ) ^ (alpha p : ℤ) +
                conj (uX * (w : ℂ) ^ (alpha p : ℤ))) := by
            rw [Complex.add_conj]
            simp
          have hwconj : conj ((w : ℂ) ^ (alpha p : ℤ)) = (w : ℂ) ^ (-(alpha p : ℤ)) := by
            rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, ← zpow_neg]
          rw [hc, map_mul, hwconj]
          simp [uX, mul_assoc]
        have hf_eq (w : T1) : fTerm p (x, w) =
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * uX) * (w : ℂ) ^ ((alpha p : ℤ) - k₀) +
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * conj uX) * (w : ℂ) ^ (-(alpha p : ℤ) - k₀) := by
          unfold fTerm
          rw [hre_split]
          have hpow1 : (w : ℂ) ^ (alpha p : ℤ) * (w : ℂ) ^ (-k₀) = (w : ℂ) ^ ((alpha p : ℤ) - k₀) := by
            rw [← zpow_add₀ (Circle.coe_ne_zero w), sub_eq_add_neg]
          have hpow2 : (w : ℂ) ^ (-(alpha p : ℤ)) * (w : ℂ) ^ (-k₀) =
              (w : ℂ) ^ (-(alpha p : ℤ) - k₀) := by
            rw [← zpow_add₀ (Circle.coe_ne_zero w), sub_eq_add_neg]
          calc (φ x : ℂ) * ((weight p : ℂ) * ((1 / 2 : ℂ) *
                  (uX * (w : ℂ) ^ (alpha p : ℤ) + star uX * (w : ℂ) ^ (-(alpha p : ℤ))))) *
                (w : ℂ) ^ (-k₀)
              = ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * uX) *
                  ((w : ℂ) ^ (alpha p : ℤ) * (w : ℂ) ^ (-k₀)) +
                ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * star uX) *
                  ((w : ℂ) ^ (-(alpha p : ℤ)) * (w : ℂ) ^ (-k₀)) := by ring
            _ = _ := by rw [hpow1, hpow2]; rfl
        simp_rw [hf_eq]
        have hcont_a : Continuous (fun w : T1 =>
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * uX) *
              (w : ℂ) ^ ((alpha p : ℤ) - k₀)) :=
          continuous_const.mul (continuous_subtype_val.zpow₀ _
            (fun w => Or.inl (Circle.coe_ne_zero w)))
        have hint_a : Integrable (fun w : T1 =>
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * uX) *
              (w : ℂ) ^ ((alpha p : ℤ) - k₀)) μCircle :=
          hcont_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hcont_b : Continuous (fun w : T1 =>
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * conj uX) *
              (w : ℂ) ^ (-(alpha p : ℤ) - k₀)) :=
          continuous_const.mul (continuous_subtype_val.zpow₀ _
            (fun w => Or.inl (Circle.coe_ne_zero w)))
        have hint_b : Integrable (fun w : T1 =>
            ((weight p : ℂ) * (1 / 2 : ℂ) * (φ x : ℂ) * conj uX) *
              (w : ℂ) ^ (-(alpha p : ℤ) - k₀)) μCircle :=
          hcont_b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul,
          integral_circle_zpow, integral_circle_zpow]
        have hneg_ne : -(alpha p : ℤ) - k₀ ≠ 0 := by
          have := alpha_pos p
          omega
        rw [if_neg hneg_ne, mul_zero, add_zero]
        by_cases hp : p = (m₀, n₀)
        · subst hp
          have hsub : (alpha (m₀, n₀) : ℤ) - k₀ = 0 := by simp [k₀]
          rw [if_pos hsub]
          simp [uX]
          ring
        · have hsub : (alpha p : ℤ) - k₀ ≠ 0 := by
            intro h0
            apply hp
            apply alpha_injective
            have hk0 : k₀ = (alpha (m₀, n₀) : ℤ) := rfl
            omega
          rw [if_neg hsub, mul_zero, if_neg hp]
      simp_rw [hinner]
      split_ifs with hp
      · subst hp
        rw [integral_const_mul]
      · simp
    simp_rw [heval] at hzeroC
    rw [tsum_ite_eq] at hzeroC
    have hcoeff_ne : (weight (m₀, n₀) : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos _).ne')
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact (mul_eq_zero.mp hzeroC).resolve_left hcoeff_ne
  let charFun (m n : ℤ) : C(T2, ℂ) :=
    ⟨fun x => (x.1 : ℂ) ^ m * (x.2 : ℂ) ^ n,
      (continuous_subtype_val.comp continuous_fst |>.zpow₀ m
        (fun x => Or.inl (Circle.coe_ne_zero x.1))).mul
      (continuous_subtype_val.comp continuous_snd |>.zpow₀ n
        (fun x => Or.inl (Circle.coe_ne_zero x.2)))⟩
  let trigSpan : Submodule ℂ C(T2, ℂ) :=
    Submodule.span ℂ (Set.range (fun p : ℤ × ℤ => charFun p.1 p.2))
  let trigAlg : StarSubalgebra ℂ C(T2, ℂ) :=
    { trigSpan with
      one_mem' := by
        refine Submodule.subset_span ⟨(0, 0), ?_⟩
        ext x; simp [charFun]
      algebraMap_mem' := by
        intro c
        rw [Algebra.algebraMap_eq_smul_one]
        exact trigSpan.smul_mem c (Submodule.subset_span ⟨(0, 0), by ext x; simp [charFun]⟩)
      mul_mem' := by
        intro f g hf hg
        induction hf using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨m₁, n₁⟩, rfl⟩
          induction hg using Submodule.span_induction with
          | mem _ h2 =>
            rcases h2 with ⟨⟨m₂, n₂⟩, rfl⟩
            refine Submodule.subset_span ⟨(m₁ + m₂, n₁ + n₂), ?_⟩
            ext x
            change (x.1 : ℂ) ^ (m₁ + m₂) * (x.2 : ℂ) ^ (n₁ + n₂) =
              ((x.1 : ℂ) ^ m₁ * (x.2 : ℂ) ^ n₁) * ((x.1 : ℂ) ^ m₂ * (x.2 : ℂ) ^ n₂)
            rw [zpow_add₀ (Circle.coe_ne_zero x.1), zpow_add₀ (Circle.coe_ne_zero x.2)]
            ring
          | zero => simp
          | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact trigSpan.add_mem ih1 ih2
          | smul c _ _ ih => rw [mul_smul_comm]; exact trigSpan.smul_mem c ih
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact trigSpan.add_mem ih1 ih2
        | smul c _ _ ih => rw [smul_mul_assoc]; exact trigSpan.smul_mem c ih
      star_mem' := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨m, n⟩, rfl⟩
          refine Submodule.subset_span ⟨(-m, -n), ?_⟩
          ext x
          change ((x.1 : ℂ) ^ (-m) * (x.2 : ℂ) ^ (-n)) =
            star ((x.1 : ℂ) ^ m * (x.2 : ℂ) ^ n)
          simp only [Complex.star_def, map_mul, map_zpow₀, ← Circle.coe_inv_eq_conj,
            Circle.coe_inv, inv_zpow, ← zpow_neg]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [star_add]; exact trigSpan.add_mem ih1 ih2
        | smul c _ _ ih => rw [star_smul]; exact trigSpan.smul_mem (star c) ih }
  have hsep : trigAlg.SeparatesPoints := by
    intro x y hxy
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      refine ⟨charFun 0 1, ⟨charFun 0 1, Submodule.subset_span ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
      simpa [charFun] using Subtype.coe_ne_coe.mpr h2
    · refine ⟨charFun 1 0, ⟨charFun 1 0, Submodule.subset_span ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
      simpa [charFun] using Subtype.coe_ne_coe.mpr h1
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints trigAlg hsep
  have hint_zero_alg : ∀ g ∈ trigAlg, ∫ x : T2, (φ x : ℂ) * g x ∂μT2 = 0 := by
    intro g hg
    change g ∈ trigSpan at hg
    induction hg using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨⟨m, n⟩, rfl⟩
      have hm := hmoments (-m) (-n)
      simp only [neg_neg] at hm
      have heq : (fun x : T2 => (φ x : ℂ) * (charFun m n) x) =
          fun x : T2 => (φ x : ℂ) * (x.1 : ℂ) ^ m * (x.2 : ℂ) ^ n := by
        ext x
        change (φ x : ℂ) * ((x.1 : ℂ) ^ m * (x.2 : ℂ) ^ n) = _
        ring
      rw [heq]
      exact hm
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ ih1 ih2 =>
      have hi1 : Integrable (fun x : T2 => (φ x : ℂ) * g₁ x) μT2 :=
        ((Complex.continuous_ofReal.comp hφ_cont).mul g₁.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (α := T2) _)
      have hi2 : Integrable (fun x : T2 => (φ x : ℂ) * g₂ x) μT2 :=
        ((Complex.continuous_ofReal.comp hφ_cont).mul g₂.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (α := T2) _)
      simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add]
      rw [integral_add hi1 hi2, ih1, ih2, add_zero]
    | smul c g₁ hg₁ ih =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      rw [integral_const_mul, ih, mul_zero]
  let L : C(T2, ℂ) → ℂ := fun g => ∫ x : T2, (φ x : ℂ) * g x ∂μT2
  have hL_cont : Continuous L := by
    obtain ⟨C, hC_bound⟩ := isCompact_univ.bddAbove_image hφ_cont.abs.continuousOn
    have hC : ∀ x : T2, |φ x| ≤ C := fun x => hC_bound ⟨x, mem_univ x, rfl⟩
    have hC_nonneg : 0 ≤ C := (abs_nonneg (φ (1, 1))).trans (hC (1, 1))
    rw [Metric.continuous_iff]
    intro g ε hε
    let K : ℝ := C * (μT2 Set.univ).toReal + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun {g'} hg' => ?_⟩
    rw [dist_eq_norm] at hg' ⊢
    dsimp [L]
    have hi1 : Integrable (fun x : T2 => (φ x : ℂ) * g' x) μT2 :=
      ((Complex.continuous_ofReal.comp hφ_cont).mul g'.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (α := T2) _)
    have hi2 : Integrable (fun x : T2 => (φ x : ℂ) * g x) μT2 :=
      ((Complex.continuous_ofReal.comp hφ_cont).mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (α := T2) _)
    rw [← integral_sub hi1 hi2]
    have hstep1 : ‖∫ x : T2, ((φ x : ℂ) * g' x - (φ x : ℂ) * g x) ∂μT2‖ ≤
        C * (μT2 Set.univ).toReal * ‖g' - g‖ := by
      calc ‖∫ x : T2, ((φ x : ℂ) * g' x - (φ x : ℂ) * g x) ∂μT2‖
          ≤ ∫ x : T2, ‖(φ x : ℂ) * g' x - (φ x : ℂ) * g x‖ ∂μT2 := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : T2, C * ‖g' - g‖ ∂μT2 := by
              refine integral_mono (hi1.sub hi2).norm (integrable_const _) fun x => ?_
              rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hC x) (ContinuousMap.norm_coe_le_norm (g' - g) x)
                (norm_nonneg _) hC_nonneg
        _ = C * (μT2 Set.univ).toReal * ‖g' - g‖ := by
              rw [integral_const, smul_eq_mul, Measure.real_def]
              ring
    have hstep2 : C * (μT2 Set.univ).toReal * ‖g' - g‖ ≤
        C * (μT2 Set.univ).toReal * (ε / K) :=
      mul_le_mul_of_nonneg_left hg'.le (by positivity)
    have hstep3 : C * (μT2 Set.univ).toReal * (ε / K) < K * (ε / K) := by
      refine mul_lt_mul_of_pos_right ?_ (div_pos hε hK_pos)
      dsimp [K]
      linarith
    have hstep4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK_pos.ne'
    linarith
  have hL_zero : ∀ g : C(T2, ℂ), L g = 0 := by
    intro g
    have hg_clos : g ∈ trigAlg.topologicalClosure := by rw [hdense]; trivial
    change g ∈ closure (trigAlg : Set C(T2, ℂ)) at hg_clos
    have hsub : closure (trigAlg : Set C(T2, ℂ)) ⊆ L ⁻¹' {0} :=
      (isClosed_singleton.preimage hL_cont).closure_subset_iff.mpr hint_zero_alg
    exact hsub hg_clos
  let φC : C(T2, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp hφ_cont⟩
  have hsq_zeroC := hL_zero φC
  have hsq_zero : ∫ x : T2, φ x ^ 2 ∂μT2 = 0 := by
    have heq : (fun x : T2 => (φ x : ℂ) * φC x) = fun x : T2 => ((φ x ^ 2 : ℝ) : ℂ) := by
      ext x; simp [φC, sq]
    have hre := congrArg Complex.re hsq_zeroC
    dsimp [L] at hre
    rw [heq, integral_complex_ofReal, Complex.ofReal_re] at hre
    exact hre
  have hae : (fun x : T2 => φ x ^ 2) =ᵐ[μT2] 0 := by
    have hcont2 : Continuous (fun x : T2 => φ x ^ 2) := hφ_cont.pow 2
    exact (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (φ x))
      (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (α := T2) _))).mp
      hsq_zero
  have hfun0 : (fun x : T2 => φ x ^ 2) = 0 :=
    ((hφ_cont.pow 2).ae_eq_iff_eq μT2 continuous_zero).mp hae
  ext x
  have hx := congrFun hfun0 x
  exact sq_eq_zero_iff.mp hx

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_202527.main) := by
  intro hmain
  have hrange : Set.range Circle.exp = (Set.univ : Set Circle) :=
    Set.range_eq_univ.mpr exists_exp_eq
  have hpre : IsPreconnected (Set.univ : Set Circle) := by
    rw [← hrange]
    exact isPreconnected_range Circle.exp.continuous
  have : PreconnectedSpace Circle := ⟨hpre⟩
  have : ConnectedSpace Circle := ⟨inferInstance⟩
  have hdim1 : Module.finrank ℝ E1 = 1 := by simp [E1]
  have hdim2 : Module.finrank ℝ (E1 × E1) = 2 := by
    rw [Module.finrank_prod, hdim1]
  have hp_surj : Function.Surjective (Prod.fst : Z3 → T2) := fun x => ⟨(x, 1), rfl⟩
  have hq_surj : Function.Surjective (Prod.snd : Z3 → T1) := fun y => ⟨((1, 1), y), rfl⟩
  have hp_sub : Manifold.IsSubmersion (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.fst : Z3 → T2) :=
    isSubmersion_fst ((𝓡 1).prod (𝓡 1)) (𝓡 1)
  have hq_sub : Manifold.IsSubmersion (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 1) ∞
      (Prod.snd : Z3 → T1) :=
    isSubmersion_snd ((𝓡 1).prod (𝓡 1)) (𝓡 1)
  have hlt1 : Module.finrank ℝ (E1 × E1) > Module.finrank ℝ E1 := by rw [hdim1, hdim2]; decide
  have hlt2 : 0 < Module.finrank ℝ E1 := by rw [hdim1]; decide
  have hres := hmain ((𝓡 1).prod (𝓡 1)) (𝓡 1) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
    (Prod.fst : Z3 → T2) (Prod.snd : Z3 → T1) mRadon
    hlt1 hlt2 hp_sub hp_surj hq_sub hq_surj kernel_isSmoothPositiveDensity
  rcases hres.1 with ⟨φ, hker, hne⟩
  exact hne (radon_kernel_eq_zero φ hker)

end OMA.P_mo_202527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202527.main) := OMA.P_mo_202527.disproof_aux
