import OMAStatements.S_mo_500613

open scoped Manifold
open Set Function Filter Topology OMA.S_mo_500613

private noncomputable def mkPlane (a b : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then a else b)

private lemma mkPlane_zero (a b : ℝ) : mkPlane a b 0 = a := rfl
private lemma mkPlane_one (a b : ℝ) : mkPlane a b 1 = b := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma continuous_mkPlane {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mkPlane (f x) (g x)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma hasDerivAt_mkPlane {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => mkPlane (f s) (g s)) (mkPlane f' g') t := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s (i : Fin 2) => if i = 0 then f s else g s)
      (fun i : Fin 2 => if i = 0 then f' else g') t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasDerivAt_plane_coord {ξ : ℝ → Plane} {ξ' : Plane} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) (i : Fin 2) :
    HasDerivAt (fun s => ξ s i) (ξ' i) t := by
  let L : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hξ

universe v

private structure MyM : Type v where
  val : Set.Ioi (0 : ℝ) × ℝ

private def myMEquiv : MyM.{v} ≃ Set.Ioi (0 : ℝ) × ℝ where
  toFun := MyM.val
  invFun := MyM.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def rOf (m : MyM.{v}) : ℝ := m.val.1.1
private lemma hrOf (m : MyM.{v}) : 0 < rOf m := m.val.1.2
private def θOf (m : MyM.{v}) : ℝ := m.val.2

private noncomputable def cover (m : MyM.{v}) : Plane :=
  mkPlane (rOf m * Real.cos (θOf m)) (rOf m * Real.sin (θOf m))

private lemma continuous_cover [TopologicalSpace MyM.{v}]
    (hval : Continuous (MyM.val : MyM.{v} → Set.Ioi (0 : ℝ) × ℝ)) :
    Continuous (cover : MyM.{v} → Plane) := by
  have hr : Continuous (rOf : MyM.{v} → ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp hval)
  have hθ : Continuous (θOf : MyM.{v} → ℝ) :=
    continuous_snd.comp hval
  exact continuous_mkPlane (hr.mul (Real.continuous_cos.comp hθ))
    (hr.mul (Real.continuous_sin.comp hθ))

private noncomputable def invFunChart (θ₀ : ℝ) (z : Plane) : MyM.{v} :=
  let x := z 0
  let y := z 1
  let u := x * Real.cos θ₀ + y * Real.sin θ₀
  let v := -x * Real.sin θ₀ + y * Real.cos θ₀
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  if h : 0 < r then ⟨(⟨r, h⟩, θ₀ + Real.arctan (v / u))⟩
  else ⟨(⟨1, mem_Ioi.mpr one_pos⟩, θ₀)⟩

private lemma invFunChart_pos (θ₀ : ℝ) (z : Plane) (h : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) :
    invFunChart θ₀ z =
      ⟨(⟨Real.sqrt (z 0 ^ 2 + z 1 ^ 2), h⟩,
        θ₀ + Real.arctan ((-z 0 * Real.sin θ₀ + z 1 * Real.cos θ₀) /
          (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀)))⟩ := by
  dsimp only [invFunChart]
  exact dif_pos h

private lemma halfPlane_norm_sq (θ₀ x y : ℝ) :
    (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 + (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 =
      x ^ 2 + y ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ₀
  linear_combination (x ^ 2 + y ^ 2) * h

private lemma halfPlane_trig_cos (θ₀ x y : ℝ) :
    Real.cos θ₀ * (x * Real.cos θ₀ + y * Real.sin θ₀) -
      Real.sin θ₀ * (-x * Real.sin θ₀ + y * Real.cos θ₀) = x := by
  have h := Real.sin_sq_add_cos_sq θ₀
  linear_combination x * h

private lemma halfPlane_trig_sin (θ₀ x y : ℝ) :
    Real.sin θ₀ * (x * Real.cos θ₀ + y * Real.sin θ₀) +
      Real.cos θ₀ * (-x * Real.sin θ₀ + y * Real.cos θ₀) = y := by
  have h := Real.sin_sq_add_cos_sq θ₀
  linear_combination y * h

private noncomputable def halfPlaneChart [TopologicalSpace MyM.{v}]
    (hval : Continuous (MyM.val : MyM.{v} → Set.Ioi (0 : ℝ) × ℝ))
    (hmk : Continuous (MyM.mk : Set.Ioi (0 : ℝ) × ℝ → MyM.{v})) (θ₀ : ℝ) :
    OpenPartialHomeomorph MyM.{v} Plane where
  toFun := cover
  invFun := invFunChart θ₀
  source := { m : MyM.{v} | θ₀ - Real.pi / 2 < θOf m ∧ θOf m < θ₀ + Real.pi / 2 }
  target := { z : Plane | 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ }
  map_source' m hm := by
    simp only [mem_ofPred_eq, cover, mkPlane_zero, mkPlane_one] at hm ⊢
    have hcos : 0 < Real.cos (θOf m - θ₀) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith
    have htrig : rOf m * Real.cos (θOf m) * Real.cos θ₀ + rOf m * Real.sin (θOf m) * Real.sin θ₀ =
        rOf m * Real.cos (θOf m - θ₀) := by
      rw [Real.cos_sub]; ring
    rw [htrig]
    exact mul_pos (hrOf m) hcos
  map_target' z hz := by
    simp only [mem_ofPred_eq] at hz
    have hrpos : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have hsq := halfPlane_norm_sq θ₀ (z 0) (z 1)
      nlinarith
    rw [invFunChart_pos θ₀ z hrpos]
    dsimp only [mem_ofPred_eq, θOf]
    have ha := Real.neg_pi_div_two_lt_arctan ((-z 0 * Real.sin θ₀ + z 1 * Real.cos θ₀) /
      (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀))
    have hb := Real.arctan_lt_pi_div_two ((-z 0 * Real.sin θ₀ + z 1 * Real.cos θ₀) /
      (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀))
    constructor <;> linarith
  left_inv' m hm := by
    simp only [mem_ofPred_eq] at hm
    have hsq : (rOf m * Real.cos (θOf m)) ^ 2 + (rOf m * Real.sin (θOf m)) ^ 2 = (rOf m) ^ 2 := by
      have h := Real.sin_sq_add_cos_sq (θOf m)
      linear_combination (rOf m) ^ 2 * h
    have hr_eq : Real.sqrt ((cover m) 0 ^ 2 + (cover m) 1 ^ 2) = rOf m := by
      change Real.sqrt ((rOf m * Real.cos (θOf m)) ^ 2 + (rOf m * Real.sin (θOf m)) ^ 2) = rOf m
      rw [hsq, Real.sqrt_sq (hrOf m).le]
    have hrpos : 0 < Real.sqrt ((cover m) 0 ^ 2 + (cover m) 1 ^ 2) := by
      rw [hr_eq]; exact hrOf m
    rw [invFunChart_pos θ₀ (cover m) hrpos]
    cases m with | mk val =>
    cases val with | mk r_sub θ =>
    cases r_sub with | mk r hr =>
    dsimp only [θOf] at hm
    congr 1
    simp only [Prod.mk.injEq]
    refine ⟨Subtype.ext hr_eq, ?_⟩
    have hu : r * Real.cos θ * Real.cos θ₀ + r * Real.sin θ * Real.sin θ₀ =
        r * Real.cos (θ - θ₀) := by rw [Real.cos_sub]; ring
    have hv : -(r * Real.cos θ) * Real.sin θ₀ + r * Real.sin θ * Real.cos θ₀ =
        r * Real.sin (θ - θ₀) := by rw [Real.sin_sub]; ring
    change θ₀ + Real.arctan ((-(r * Real.cos θ) * Real.sin θ₀ + r * Real.sin θ * Real.cos θ₀) /
        (r * Real.cos θ * Real.cos θ₀ + r * Real.sin θ * Real.sin θ₀)) = θ
    rw [hu, hv, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (by linarith [hm.1]) (by linarith [hm.2])]
    ring
  right_inv' z hz := by
    simp only [mem_ofPred_eq] at hz
    set x := z 0
    set y := z 1
    set u := x * Real.cos θ₀ + y * Real.sin θ₀
    set v := -x * Real.sin θ₀ + y * Real.cos θ₀
    set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hu : 0 < u := hz
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [halfPlane_norm_sq θ₀ x y])
    have hr_eq : r = u * Real.sqrt (1 + (v / u) ^ 2) := by
      have h1 : 1 + (v / u) ^ 2 = (x ^ 2 + y ^ 2) / u ^ 2 := by
        rw [← halfPlane_norm_sq θ₀ x y]
        field_simp [hu.ne']
        dsimp only [u, v]
        ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
      field_simp [hu.ne']
      rfl
    have hcos_arc : r * Real.cos (Real.arctan (v / u)) = u := by
      rw [Real.cos_arctan, hr_eq]
      have hpos : 0 < Real.sqrt (1 + (v / u) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
    have hsin_arc : r * Real.sin (Real.arctan (v / u)) = v := by
      rw [Real.sin_arctan, hr_eq]
      have hpos : 0 < Real.sqrt (1 + (v / u) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne', hu.ne']
    rw [invFunChart_pos θ₀ z hrpos]
    dsimp only [cover, rOf, θOf]
    refine plane_ext ?_ ?_
    · rw [mkPlane_zero, Real.cos_add]
      calc r * (Real.cos θ₀ * Real.cos (Real.arctan (v / u)) -
            Real.sin θ₀ * Real.sin (Real.arctan (v / u)))
          = Real.cos θ₀ * (r * Real.cos (Real.arctan (v / u))) -
            Real.sin θ₀ * (r * Real.sin (Real.arctan (v / u))) := by ring
        _ = Real.cos θ₀ * u - Real.sin θ₀ * v := by rw [hcos_arc, hsin_arc]
        _ = x := halfPlane_trig_cos θ₀ x y
    · rw [mkPlane_one, Real.sin_add]
      calc r * (Real.sin θ₀ * Real.cos (Real.arctan (v / u)) +
            Real.cos θ₀ * Real.sin (Real.arctan (v / u)))
          = Real.sin θ₀ * (r * Real.cos (Real.arctan (v / u))) +
            Real.cos θ₀ * (r * Real.sin (Real.arctan (v / u))) := by ring
        _ = Real.sin θ₀ * u + Real.cos θ₀ * v := by rw [hcos_arc, hsin_arc]
        _ = y := halfPlane_trig_sin θ₀ x y
  open_source := by
    have hθ : Continuous (θOf : MyM.{v} → ℝ) := continuous_snd.comp hval
    exact isOpen_Ioo.preimage hθ
  open_target := by
    have hx : Continuous (fun z : Plane => z 0) :=
      (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    have hy : Continuous (fun z : Plane => z 1) :=
      (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    exact isOpen_lt continuous_const ((hx.mul continuous_const).add (hy.mul continuous_const))
  continuousOn_toFun := (continuous_cover hval).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hmk.comp ?_
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      have hx : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          z.1 0) :=
        (continuous_apply (0 : Fin 2)).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)
      have hy : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          z.1 1) :=
        (continuous_apply (1 : Fin 2)).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)
      have hcont_r : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2)) :=
        ((hx.pow 2).add (hy.pow 2)).sqrt
      refine hcont_r.congr fun z => ?_
      have hrpos : 0 < Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        have hz := z.2
        nlinarith [halfPlane_norm_sq θ₀ (z.1 0) (z.1 1)]
      change Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) = (myMEquiv (invFunChart θ₀ z.1)).1.1
      rw [invFunChart_pos θ₀ z.1 hrpos]
      rfl
    · have hx : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          z.1 0) :=
        (continuous_apply (0 : Fin 2)).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)
      have hy : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          z.1 1) :=
        (continuous_apply (1 : Fin 2)).comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)
      have hu : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          z.1 0 * Real.cos θ₀ + z.1 1 * Real.sin θ₀) :=
        (hx.mul continuous_const).add (hy.mul continuous_const)
      have hv : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          -z.1 0 * Real.sin θ₀ + z.1 1 * Real.cos θ₀) :=
        ((hx.neg.mul continuous_const).add (hy.mul continuous_const))
      have hcont_θ : Continuous (fun z : { z : Plane // 0 < z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ } =>
          θ₀ + Real.arctan ((-z.1 0 * Real.sin θ₀ + z.1 1 * Real.cos θ₀) /
            (z.1 0 * Real.cos θ₀ + z.1 1 * Real.sin θ₀))) :=
        continuous_const.add (Real.continuous_arctan.comp (hv.div hu fun z => ne_of_gt z.2))
      refine hcont_θ.congr fun z => ?_
      have hrpos : 0 < Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        have hz := z.2
        nlinarith [halfPlane_norm_sq θ₀ (z.1 0) (z.1 1)]
      change θ₀ + Real.arctan ((-z.1 0 * Real.sin θ₀ + z.1 1 * Real.cos θ₀) /
          (z.1 0 * Real.cos θ₀ + z.1 1 * Real.sin θ₀)) = (myMEquiv (invFunChart θ₀ z.1)).2
      rw [invFunChart_pos θ₀ z.1 hrpos]
      rfl

private noncomputable def vecV (z : Plane) : Plane :=
  let u := z 0 - 2
  let v := z 1
  let r2 := u ^ 2 + v ^ 2
  mkPlane (-v + u * (1 / 4 - r2)) (u + v * (1 / 4 - r2))

private lemma periodic_orbit_circle_exists_extremum (R : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic R T) (hcont : Continuous R) :
    (∃ t : ℝ, IsLocalMax R t) ∧ (∃ t : ℝ, IsLocalMin R t) ∧
      (∀ t : ℝ, ∃ tMax, IsLocalMax R tMax ∧ R t ≤ R tMax) ∧
      (∀ t : ℝ, ∃ tMin, IsLocalMin R tMin ∧ R tMin ≤ R t) := by
  have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  obtain ⟨tMax, _, htMax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨tMin, _, htMin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hglobMax : IsMaxOn R univ tMax := by
    intro x _
    let k : ℤ := Int.floor (x / T)
    have hk1 : (k : ℝ) ≤ x / T := Int.floor_le (x / T)
    have hk2 : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x / T)
    have hmem : x - (k : ℝ) * T ∈ Icc (0 : ℝ) T := by
      constructor
      · have := mul_le_mul_of_nonneg_right hk1 hT.le
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right hk2 hT
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
    have heq : R (x - (k : ℝ) * T) = R x := by
      have hp := (hper.zsmul (-k)) x
      simpa [sub_eq_add_neg, zsmul_eq_mul, mul_comm] using hp
    change R x ≤ R tMax
    rw [← heq]
    exact htMax hmem
  have hglobMin : IsMinOn R univ tMin := by
    intro x _
    let k : ℤ := Int.floor (x / T)
    have hk1 : (k : ℝ) ≤ x / T := Int.floor_le (x / T)
    have hk2 : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x / T)
    have hmem : x - (k : ℝ) * T ∈ Icc (0 : ℝ) T := by
      constructor
      · have := mul_le_mul_of_nonneg_right hk1 hT.le
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right hk2 hT
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
    have heq : R (x - (k : ℝ) * T) = R x := by
      have hp := (hper.zsmul (-k)) x
      simpa [sub_eq_add_neg, zsmul_eq_mul, mul_comm] using hp
    change R tMin ≤ R x
    rw [← heq]
    exact htMin hmem
  refine ⟨⟨tMax, hglobMax.isLocalMax Filter.univ_mem⟩,
    ⟨tMin, hglobMin.isLocalMin Filter.univ_mem⟩,
    fun t => ⟨tMax, hglobMax.isLocalMax Filter.univ_mem, hglobMax (mem_univ t)⟩,
    fun t => ⟨tMin, hglobMin.isLocalMin Filter.univ_mem, hglobMin (mem_univ t)⟩⟩

private lemma exists_angle_of_sq_sum {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1 / 4) :
    ∃ φ : ℝ, a = (1 / 2) * Real.cos φ ∧ b = (1 / 2) * Real.sin φ := by
  have ha_le : |2 * a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b]
  let θ := Real.arccos (2 * a)
  have hcos : Real.cos θ = 2 * a := Real.cos_arccos (abs_le.mp ha_le).1 (abs_le.mp ha_le).2
  have hsin_sq : Real.sin θ ^ 2 = (2 * b) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases hb : 0 ≤ b
  · refine ⟨θ, by linarith, ?_⟩
    have hsin : Real.sin θ = 2 * b := by
      have hsq : Real.sin θ ^ 2 = (2 * b) ^ 2 := hsin_sq
      nlinarith
    linarith
  · refine ⟨-θ, by rw [Real.cos_neg]; linarith, ?_⟩
    have hsin : Real.sin θ = -(2 * b) := by
      have hsq : Real.sin θ ^ 2 = (2 * b) ^ 2 := hsin_sq
      nlinarith
    rw [Real.sin_neg]
    linarith

private lemma disproof_of_univ :
    ¬ (∀ (M : Type v) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace Plane M],
      (HasAffineTransitions M →
        ∀ X : (x : M) → TangentSpace 𝓘(ℝ, Plane) x,
          (IsPolynomialVectorField X → Set.Finite {C : Set M | IsLimitCycle X C}))) := by
  intro hmain
  let : TopologicalSpace MyM.{v} := TopologicalSpace.induced MyM.val inferInstance
  have hval : Continuous (MyM.val : MyM.{v} → Set.Ioi (0 : ℝ) × ℝ) := continuous_induced_dom
  have hmk : Continuous (MyM.mk : Set.Ioi (0 : ℝ) × ℝ → MyM.{v}) :=
    continuous_induced_rng.mpr continuous_id
  have hhomeo : MyM.{v} ≃ₜ (Set.Ioi (0 : ℝ) × ℝ) := ⟨myMEquiv, hval, hmk⟩
  have : T2Space MyM.{v} := hhomeo.isEmbedding.t2Space
  have : SecondCountableTopology MyM.{v} := hhomeo.isEmbedding.secondCountableTopology
  have : ConnectedSpace MyM.{v} := by
    have : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
    exact hhomeo.symm.surjective.connectedSpace hhomeo.symm.continuous
  let : ChartedSpace Plane MyM.{v} :=
    { atlas := Set.range (halfPlaneChart hval hmk)
      chartAt := fun m => halfPlaneChart hval hmk (θOf m)
      mem_chart_source := fun m => by
        simp only [halfPlaneChart, mem_ofPred_eq]
        constructor <;> linarith [Real.pi_pos]
      chart_mem_atlas := fun m => ⟨θOf m, rfl⟩ }
  have haffine : HasAffineTransitions MyM.{v} := by
    rintro e ⟨θ₁, rfl⟩ e' ⟨θ₂, rfl⟩
    refine ⟨ContinuousAffineEquiv.refl ℝ Plane, fun z hz => ?_⟩
    have hz1 : z ∈ (halfPlaneChart hval hmk θ₁).target := hz.1
    have h1 : (halfPlaneChart hval hmk θ₁) ((halfPlaneChart hval hmk θ₁).symm z) = z :=
      (halfPlaneChart hval hmk θ₁).right_inv hz1
    change (halfPlaneChart hval hmk θ₂) ((halfPlaneChart hval hmk θ₁).symm z) = z
    exact h1
  let X : (x : MyM.{v}) → TangentSpace 𝓘(ℝ, Plane) x := fun x => vecV (cover x)
  have hchart_deriv : ∀ (e : OpenPartialHomeomorph MyM.{v} Plane),
      e ∈ atlas Plane MyM.{v} → ∀ y ∈ e.source,
      HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) e y (ContinuousLinearMap.id ℝ Plane) := by
    rintro e ⟨θ₀, rfl⟩ y hy
    refine ⟨(halfPlaneChart hval hmk θ₀).continuousAt hy, ?_⟩
    have hnhds : (chartAt Plane y).target ∈ 𝓝 ((chartAt Plane y) y) :=
      (chartAt Plane y).open_target.mem_nhds
        ((chartAt Plane y).map_source (mem_chart_source Plane y))
    have heq : writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) y (halfPlaneChart hval hmk θ₀) =ᶠ[𝓝 ((chartAt Plane y) y)] id := by
      filter_upwards [hnhds] with z hz
      change (chartAt Plane ((halfPlaneChart hval hmk θ₀) y))
        ((halfPlaneChart hval hmk θ₀) ((chartAt Plane y).symm z)) = z
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
      exact (chartAt Plane y).right_inv hz
    refine (hasFDerivWithinAt_id ((chartAt Plane y) y) (range 𝓘(ℝ, Plane))).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds
  have hpoly : IsPolynomialVectorField X := by
    intro x
    refine ⟨(chartAt Plane x).source, (chartAt Plane x).open_source, mem_chart_source Plane x,
      Subset.rfl, ?_⟩
    let p : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
      if i = 0 then
        -MvPolynomial.X 1 + (MvPolynomial.X 0 - MvPolynomial.C 2) *
          (MvPolynomial.C (1 / 4) - (MvPolynomial.X 0 - MvPolynomial.C 2) ^ 2 - MvPolynomial.X 1 ^ 2)
      else
        (MvPolynomial.X 0 - MvPolynomial.C 2) + MvPolynomial.X 1 *
          (MvPolynomial.C (1 / 4) - (MvPolynomial.X 0 - MvPolynomial.C 2) ^ 2 - MvPolynomial.X 1 ^ 2)
    refine ⟨p, fun y hy => ⟨ContinuousLinearMap.id ℝ Plane,
      hchart_deriv (chartAt Plane x) (chart_mem_atlas Plane x) y hy, fun i => ?_⟩⟩
    change (vecV (cover y)) i = MvPolynomial.eval (cover y) (p i)
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [vecV, p, mkPlane_zero, Fin.isValue, ↓reduceIte, map_add, map_sub, map_mul,
        map_pow, map_neg, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring
    · simp only [vecV, p, mkPlane_one, Fin.isValue, one_ne_zero, ↓reduceIte, map_add, map_sub,
        map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring
  let η : ℝ → Plane := fun t => mkPlane (2 + (1 / 2) * Real.cos t) ((1 / 2) * Real.sin t)
  have hη_cont : Continuous η :=
    continuous_mkPlane (continuous_const.add (continuous_const.mul Real.continuous_cos))
      (continuous_const.mul Real.continuous_sin)
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (vecV (η t)) t := by
    intro t
    have h0 : HasDerivAt (fun s => 2 + (1 / 2) * Real.cos s) (-(1 / 2) * Real.sin t) t := by
      have h := (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
      exact ((hasDerivAt_const t (2 : ℝ)).add h).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s => (1 / 2) * Real.sin s) ((1 / 2) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    refine (hasDerivAt_mkPlane h0 h1).congr_deriv ?_
    have hsq : ((1 / 2 : ℝ) * Real.cos t) ^ 2 + ((1 / 2 : ℝ) * Real.sin t) ^ 2 = 1 / 4 := by
      have h := Real.cos_sq_add_sin_sq t
      linear_combination (1 / 4 : ℝ) * h
    refine plane_ext ?_ ?_ <;>
      · simp only [vecV, η, mkPlane_zero, mkPlane_one]
        rw [show (2 + 1 / 2 * Real.cos t - 2) ^ 2 + (1 / 2 * Real.sin t) ^ 2 = 1 / 4 by
          linear_combination hsq]
        ring
  let e_n : ℤ → OpenPartialHomeomorph MyM.{v} Plane := fun n =>
    halfPlaneChart hval hmk (2 * Real.pi * (n : ℝ))
  have hη_target : ∀ (n : ℤ) (t : ℝ), η t ∈ (e_n n).target := by
    intro n t
    simp only [e_n, halfPlaneChart, mem_ofPred_eq, η, mkPlane_zero, mkPlane_one]
    have hcos : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
      have h := Real.cos_int_mul_two_pi n
      simpa [mul_comm, mul_assoc] using h
    have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
      have h := Real.sin_add_int_mul_two_pi 0 n
      simpa [mul_comm, mul_assoc] using h
    rw [hcos, hsin]
    linarith [Real.neg_one_le_cos t]
  let γ : ℤ → ℝ → MyM.{v} := fun n t => (e_n n).symm (η t)
  let C : ℤ → Set MyM.{v} := fun n => Set.range (γ n)
  have hC_lim : ∀ n : ℤ, IsLimitCycle X (C n) := by
    intro n
    have hper_γ : Function.Periodic (γ n) (2 * Real.pi) := by
      intro t
      dsimp [γ]
      congr 1
      refine plane_ext ?_ ?_
      · simp [η, Real.cos_add_two_pi]
      · simp [η, Real.sin_add_two_pi]
    have hnc_γ : ∃ s t : ℝ, γ n s ≠ γ n t := by
      refine ⟨0, Real.pi, fun h => ?_⟩
      have he := congrArg (e_n n) h
      rw [(e_n n).right_inv (hη_target n 0), (e_n n).right_inv (hη_target n Real.pi)] at he
      have h0 := congrArg (fun p : Plane => p 0) he
      simp [η, mkPlane_zero] at h0
      linarith
    have hic_γ : IsMIntegralCurve (γ n) X := by
      intro t
      have hcont_γ : ContinuousAt (γ n) t :=
        ((e_n n).continuousOn_invFun.continuousAt
          ((e_n n).open_target.mem_nhds (hη_target n t))).comp hη_cont.continuousAt
      refine ⟨hcont_γ, ?_⟩
      have heq_f : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) t (γ n) = η := by
        funext s
        change (chartAt Plane (γ n t)) ((γ n) ((chartAt ℝ t).symm s)) = η s
        simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
          OpenPartialHomeomorph.refl_apply, id_eq]
        change (e_n n) ((e_n n).symm (η s)) = η s
        exact (e_n n).right_inv (hη_target n s)
      rw [heq_f]
      have hX : X (γ n t) = vecV (η t) := by
        change vecV ((e_n n) ((e_n n).symm (η t))) = vecV (η t)
        rw [(e_n n).right_inv (hη_target n t)]
      rw [hX]
      exact (hη_deriv t).hasFDerivAt.hasFDerivWithinAt
    have hper_C : IsPeriodicOrbit X (C n) :=
      ⟨γ n, 2 * Real.pi, Real.two_pi_pos, hper_γ, hic_γ, hnc_γ, rfl⟩
    refine ⟨hper_C, (e_n n).source, (e_n n).open_source, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact (e_n n).map_target (hη_target n t)
    · intro C' hC' hC'U
      obtain ⟨γ', T, hT, hper', hic', hnc', hrange'⟩ := hC'
      have hγ'_in : ∀ t : ℝ, γ' t ∈ (e_n n).source := fun t => hC'U (hrange' ▸ ⟨t, rfl⟩)
      let ξ : ℝ → Plane := fun t => cover (γ' t)
      have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ (vecV (ξ t)) t := by
        intro t
        have he := hchart_deriv (e_n n) ⟨2 * Real.pi * (n : ℝ), rfl⟩ (γ' t) (hγ'_in t)
        have hγd := (hic'.isMIntegralCurveAt t).hasMFDerivAt
        have hcomp0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (e_n n ∘ γ') t
            ((ContinuousLinearMap.id ℝ Plane).comp
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (γ' t)))) :=
          he.comp t hγd
        have hfd : HasFDerivAt (e_n n ∘ γ')
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (γ' t))) t := by
          have h := hcomp0.2
          simp [writtenInExtChartAt, extChartAt, chartAt_self_eq] at h
          exact hasFDerivWithinAt_univ.mp h
        have hcomp : HasDerivAt (e_n n ∘ γ')
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (γ' t))) 1) t :=
          hfd.hasDerivAt
        have heq_f : (e_n n ∘ γ') = ξ := rfl
        rw [heq_f] at hcomp
        exact hcomp.congr_deriv (by
          change (1 : ℝ) • vecV (cover (γ' t)) = vecV (ξ t)
          simp [ξ])
      let R : ℝ → ℝ := fun t => (ξ t 0 - 2) ^ 2 + (ξ t 1) ^ 2
      have hR_deriv : ∀ t : ℝ, HasDerivAt R (2 * R t * (1 / 4 - R t)) t := by
        intro t
        have h0 := (hasDerivAt_plane_coord (hξ_deriv t) 0).sub_const 2
        have h1 := hasDerivAt_plane_coord (hξ_deriv t) 1
        refine ((h0.pow 2).add (h1.pow 2)).congr_deriv ?_
        simp only [vecV, R, mkPlane_zero, mkPlane_one]
        ring
      have hR_pos : ∀ t : ℝ, 0 < R t := by
        intro t₀
        by_contra hle
        have hR0 : R t₀ = 0 := le_antisymm (not_lt.mp hle) (by dsimp [R]; positivity)
        let H : ℝ → ℝ := fun t => Real.exp (-(1 / 2) * t) * R t
        have hH_deriv : ∀ t : ℝ, HasDerivAt H (-2 * Real.exp (-(1 / 2) * t) * R t ^ 2) t := by
          intro t
          have hexp : HasDerivAt (fun s => Real.exp (-(1 / 2) * s))
              (-(1 / 2) * Real.exp (-(1 / 2) * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).exp
          refine (hexp.mul (hR_deriv t)).congr_deriv ?_
          ring
        have hH_anti : Antitone H := antitone_of_hasDerivAt_nonpos hH_deriv fun t =>
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
        have hR_zero_ge : ∀ t : ℝ, t₀ ≤ t → R t = 0 := by
          intro t ht
          have h1 : H t ≤ H t₀ := hH_anti ht
          have hHt0 : H t₀ = 0 := by simp [H, hR0]
          have hHt_nonneg : 0 ≤ H t := mul_nonneg (Real.exp_pos _).le (by dsimp [R]; positivity)
          have hHt0' : H t = 0 := le_antisymm (hHt0 ▸ h1) hHt_nonneg
          exact (mul_eq_zero.mp hHt0').resolve_left (Real.exp_pos _).ne'
        have hR_per : Function.Periodic R T := fun t => by simp [R, ξ, hper' t]
        have hR_all_zero : ∀ t : ℝ, R t = 0 := by
          intro t
          obtain ⟨k, hk⟩ := exists_nat_gt ((t₀ - t) / T)
          have htk : t₀ ≤ t + (k : ℝ) * T := by
            have := mul_lt_mul_of_pos_right hk hT
            rw [div_mul_cancel₀ _ hT.ne'] at this
            linarith
          have hper_k := (hR_per.nsmul k) t
          rw [nsmul_eq_mul] at hper_k
          exact hper_k.symm.trans (hR_zero_ge (t + (k : ℝ) * T) htk)
        obtain ⟨s₁, s₂, hne⟩ := hnc'
        apply hne
        apply (e_n n).injOn (hγ'_in s₁) (hγ'_in s₂)
        change ξ s₁ = ξ s₂
        have hs1 := hR_all_zero s₁
        have hs2 := hR_all_zero s₂
        dsimp [R] at hs1 hs2
        have ha1 : ξ s₁ 0 - 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (ξ s₁ 0 - 2), sq_nonneg (ξ s₁ 1)])
        have hb1 : ξ s₁ 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (ξ s₁ 0 - 2), sq_nonneg (ξ s₁ 1)])
        have ha2 : ξ s₂ 0 - 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (ξ s₂ 0 - 2), sq_nonneg (ξ s₂ 1)])
        have hb2 : ξ s₂ 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (ξ s₂ 0 - 2), sq_nonneg (ξ s₂ 1)])
        refine plane_ext (by linarith) (by linarith)
      have hR_cont : Continuous R :=
        continuous_iff_continuousAt.mpr fun t => (hR_deriv t).continuousAt
      have hR_per : Function.Periodic R T := fun t => by simp [R, ξ, hper' t]
      obtain ⟨_, _, hmax_of, hmin_of⟩ := periodic_orbit_circle_exists_extremum R hT hR_per hR_cont
      have hR_eq : ∀ t : ℝ, R t = 1 / 4 := by
        intro t
        obtain ⟨tMax, hMax, hle⟩ := hmax_of t
        obtain ⟨tMin, hMin, hge⟩ := hmin_of t
        have hdMax : 2 * R tMax * (1 / 4 - R tMax) = 0 :=
          (hMax.hasDerivAt_eq_zero (hR_deriv tMax))
        have hdMin : 2 * R tMin * (1 / 4 - R tMin) = 0 :=
          (hMin.hasDerivAt_eq_zero (hR_deriv tMin))
        have htMax_eq : R tMax = 1 / 4 := by
          rcases mul_eq_zero.mp hdMax with h | h
          · exact absurd (by linarith) (hR_pos tMax).ne'
          · linarith
        have htMin_eq : R tMin = 1 / 4 := by
          rcases mul_eq_zero.mp hdMin with h | h
          · exact absurd (by linarith) (hR_pos tMin).ne'
          · linarith
        linarith
      let a : ℝ → ℝ := fun t => (ξ t 0 - 2) * Real.cos t + ξ t 1 * Real.sin t
      let b : ℝ → ℝ := fun t => -(ξ t 0 - 2) * Real.sin t + ξ t 1 * Real.cos t
      have ha_deriv : ∀ t : ℝ, HasDerivAt a 0 t := by
        intro t
        have h0 := (hasDerivAt_plane_coord (hξ_deriv t) 0).sub_const 2
        have h1 := hasDerivAt_plane_coord (hξ_deriv t) 1
        refine ((h0.mul (Real.hasDerivAt_cos t)).add (h1.mul (Real.hasDerivAt_sin t))).congr_deriv ?_
        have hRt := hR_eq t
        simp only [vecV, R, mkPlane_zero, mkPlane_one] at hRt ⊢
        rw [hRt]
        ring
      have hb_deriv : ∀ t : ℝ, HasDerivAt b 0 t := by
        intro t
        have h0 : HasDerivAt (fun s => -(ξ s 0 - 2)) (-vecV (ξ t) 0) t :=
          ((hasDerivAt_plane_coord (hξ_deriv t) 0).sub_const 2).neg
        have h1 : HasDerivAt (fun s => ξ s 1) (vecV (ξ t) 1) t :=
          hasDerivAt_plane_coord (hξ_deriv t) 1
        have hp1 : HasDerivAt (fun s => -(ξ s 0 - 2) * Real.sin s)
            (-vecV (ξ t) 0 * Real.sin t + -(ξ t 0 - 2) * Real.cos t) t :=
          h0.mul (Real.hasDerivAt_sin t)
        have hp2 : HasDerivAt (fun s => ξ s 1 * Real.cos s)
            (vecV (ξ t) 1 * Real.cos t + ξ t 1 * -Real.sin t) t :=
          h1.mul (Real.hasDerivAt_cos t)
        refine (hp1.add hp2).congr_deriv ?_
        have hRt : (ξ t 0 - 2) ^ 2 + (ξ t 1) ^ 2 = 1 / 4 := hR_eq t
        simp only [vecV, mkPlane_zero, mkPlane_one]
        rw [hRt]
        ring
      have ha_const : ∀ t : ℝ, a t = a 0 := fun t => is_const_of_deriv_eq_zero (fun x => (ha_deriv x).differentiableAt)
        (fun x => (ha_deriv x).deriv) t 0
      have hb_const : ∀ t : ℝ, b t = b 0 := fun t => is_const_of_deriv_eq_zero (fun x => (hb_deriv x).differentiableAt)
        (fun x => (hb_deriv x).deriv) t 0
      have hab0 : a 0 ^ 2 + b 0 ^ 2 = 1 / 4 := by
        have := hR_eq 0
        simp [a, b, R] at this ⊢
        exact this
      obtain ⟨φ, ha0, hb0⟩ := exists_angle_of_sq_sum hab0
      have hξ_eq : ∀ t : ℝ, ξ t = η (t + φ) := by
        intro t
        have ha_t := ha_const t
        have hb_t := hb_const t
        have hc := Real.sin_sq_add_cos_sq t
        refine plane_ext ?_ ?_
        · simp only [η, mkPlane_zero]
          rw [Real.cos_add]
          have h1 : ξ t 0 - 2 = a 0 * Real.cos t - b 0 * Real.sin t := by
            linear_combination Real.cos t * ha_t - Real.sin t * hb_t - (ξ t 0 - 2) * hc
          rw [ha0, hb0] at h1
          linarith
        · simp only [η, mkPlane_one]
          rw [Real.sin_add]
          have h1 : ξ t 1 = a 0 * Real.sin t + b 0 * Real.cos t := by
            linear_combination Real.sin t * ha_t + Real.cos t * hb_t - ξ t 1 * hc
          rw [ha0, hb0] at h1
          linarith
      have hrange_ξ : Set.range ξ = Set.range η := by
        ext p
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t + φ, (hξ_eq t).symm⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t - φ, ?_⟩
          rw [hξ_eq (t - φ), sub_add_cancel]
      have hC'_eq : C' = (e_n n).symm '' Set.range ξ := by
        rw [← hrange']
        ext m
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨ξ t, ⟨t, rfl⟩, ?_⟩
          exact (e_n n).left_inv (hγ'_in t)
        · rintro ⟨p, ⟨t, rfl⟩, rfl⟩
          refine ⟨t, ?_⟩
          exact ((e_n n).left_inv (hγ'_in t)).symm
      rw [hC'_eq, hrange_ξ]
      ext m
      simp [C, γ, Set.mem_image]
  have hC_inj : Function.Injective C := by
    intro n m hnm
    have hmem : γ n 0 ∈ C m := hnm ▸ ⟨0, rfl⟩
    have hn_src : γ n 0 ∈ (e_n n).source := (e_n n).map_target (hη_target n 0)
    have hm_src : γ n 0 ∈ (e_n m).source := by
      rcases hmem with ⟨t, ht⟩
      rw [← ht]
      exact (e_n m).map_target (hη_target m t)
    simp only [e_n, halfPlaneChart, mem_ofPred_eq] at hn_src hm_src
    have hdist : |2 * Real.pi * (n : ℝ) - 2 * Real.pi * (m : ℝ)| < Real.pi := by
      rw [abs_lt]
      constructor <;> linarith
    have hnm_real : |(n : ℝ) - (m : ℝ)| < 1 / 2 := by
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have heq : 2 * Real.pi * ((n : ℝ) - (m : ℝ)) = 2 * Real.pi * (n : ℝ) - 2 * Real.pi * (m : ℝ) := by
        ring
      rw [← heq, abs_mul, abs_of_pos (by positivity)] at hdist
      nlinarith
    have hnm_int : |n - m| < 1 := by
      have : ((|n - m| : ℤ) : ℝ) < (1 : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    rw [abs_lt] at hnm_int
    omega
  have hinf : ({c : Set MyM.{v} | IsLimitCycle X c}).Infinite :=
    Set.infinite_of_injective_forall_mem hC_inj hC_lim
  exact hinf (hmain MyM.{v} haffine X hpoly)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500613.main) := disproof_of_univ
