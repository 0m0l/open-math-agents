import OMAStatements.S_mo_435410
import Mathlib
-- Credit: @pankajarm
-- Witness idea (Moebius band as a Lie monoid, non-orientable hence not parallelizable) follows the
-- self-answer on MathOverflow question 435410. Lean formalization written here.

open scoped Manifold ContDiff
open Set Topology

noncomputable section
namespace MobX331

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def mk2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

@[simp] lemma mk2_0 (a b : ℝ) : mk2 a b 0 = a := rfl
@[simp] lemma mk2_1 (a b : ℝ) : mk2 a b 1 = b := rfl

lemma ext2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

def sgn (k : ℤ) : ℝ := (-1 : ℝ) ^ k

lemma sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := zpow_add₀ (by norm_num) a b
lemma sgn_mul_self (a : ℤ) : sgn a * sgn a = 1 := by
  rw [← sgn_add, sgn, ← two_mul, zpow_mul]; norm_num
lemma sgn_one : sgn 1 = -1 := by simp [sgn]
lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
lemma sgn_ne (a : ℤ) : sgn a ≠ 0 := zpow_ne_zero _ (by norm_num)

def actE (k : ℤ) (x : E2) : E2 := mk2 (x 0 + k) (sgn k * x 1)

lemma actE_actE (j k : ℤ) (x : E2) : actE j (actE k x) = actE (j + k) x := by
  apply ext2 <;> simp [actE, sgn_add] <;> ring

lemma actE_zero (x : E2) : actE 0 x = x := by
  apply ext2 <;> simp [actE, sgn_zero]

instance : AddAction ℤ E2 where
  vadd := actE
  zero_vadd := actE_zero
  add_vadd a b x := (actE_actE a b x).symm

lemma vadd_eq (k : ℤ) (x : E2) : k +ᵥ x = actE k x := rfl

lemma contDiff_actE (k : ℤ) : ContDiff ℝ ∞ (actE k) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · simp [actE]; exact (contDiff_piLp_apply (p := 2)).add contDiff_const
  · simp [actE]; exact contDiff_const.mul (contDiff_piLp_apply (p := 2))

lemma continuous_actE (k : ℤ) : Continuous (actE k) := (contDiff_actE k).continuous

instance : ContinuousConstVAdd ℤ E2 := ⟨fun k => continuous_actE k⟩

lemma abs_coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using (PiLp.norm_apply_le (p := 2) x i)

instance : ProperlyDiscontinuousVAdd ℤ E2 where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨D, hD⟩ := hL.isBounded.exists_norm_le
    apply (Set.finite_Icc (-(⌈C + D⌉)) ⌈C + D⌉).subset
    intro γ hγ
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hγ
    have h1 := (abs_coord_le x 0).trans (hC x hx)
    have h2 := (abs_coord_le (γ +ᵥ x) 0).trans (hD _ hy)
    simp only [vadd_eq, actE, mk2_0] at h2
    have h3 : |(γ : ℝ)| ≤ C + D := by
      have : (γ : ℝ) = (x 0 + γ) - x 0 := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    have h4 : |(γ : ℝ)| ≤ (⌈C + D⌉ : ℝ) := h3.trans (Int.le_ceil _)
    rw [abs_le] at h4
    constructor
    · exact_mod_cast (by linarith [h4.1] : (-(⌈C + D⌉ : ℝ)) ≤ γ)
    · exact_mod_cast h4.2

abbrev MobM := Quotient (AddAction.orbitRel ℤ E2)

instance : SecondCountableTopology MobM := ContinuousConstVAdd.secondCountableTopology

def proj (x : E2) : MobM := Quotient.mk _ x

lemma proj_actE (k : ℤ) (x : E2) : proj (actE k x) = proj x :=
  Quotient.sound ⟨k, rfl⟩

lemma proj_eq_iff {x y : E2} : proj x = proj y → ∃ k : ℤ, x = actE k y := by
  intro h
  obtain ⟨k, hk⟩ := Quotient.exact h
  exact ⟨k, hk.symm⟩

lemma continuous_proj : Continuous proj := continuous_quot_mk

lemma isOpenMap_proj : IsOpenMap proj := isOpenMap_quotient_mk'_add

lemma continuous_c0 : Continuous fun x : E2 => x 0 :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2)) (n := 0)).continuous

def strip (a : ℝ) : Set E2 := {x | a < x 0 ∧ x 0 < a + 1}

lemma isOpen_strip (a : ℝ) : IsOpen (strip a) := by
  have hc := continuous_c0
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

def reprA (a : ℝ) (x : E2) : E2 := actE (⌊a - x 0⌋ + 1) x

lemma reprA_actE (a : ℝ) (j : ℤ) (x : E2) : reprA a (actE j x) = reprA a x := by
  unfold reprA
  rw [actE_actE]
  have : a - (actE j x) 0 = (a - x 0) - j := by simp [actE]; ring
  rw [this, Int.floor_sub_intCast]
  congr 1; ring

lemma reprA_of_mem {a : ℝ} {x : E2} (hx : x ∈ strip a) : reprA a x = x := by
  have : ⌊a - x 0⌋ = -1 := by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
  unfold reprA; rw [this]; simpa using actE_zero x

lemma reprA_eventually {a : ℝ} {x : E2} (hx : reprA a x ∈ strip a) :
    reprA a =ᶠ[𝓝 x] actE (⌊a - x 0⌋ + 1) := by
  set k := ⌊a - x 0⌋ + 1 with hk
  have hc : Continuous fun y : E2 => y 0 + (k : ℝ) :=
    continuous_c0.add continuous_const
  have hU : IsOpen {y : E2 | a < y 0 + k ∧ y 0 + k < a + 1} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hxU : x ∈ {y : E2 | a < y 0 + k ∧ y 0 + k < a + 1} := by
    simpa [strip, reprA, actE, hk] using hx
  filter_upwards [hU.mem_nhds hxU] with y hy
  have : ⌊a - y 0⌋ = k - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hy.1, hy.2]
  simp only [reprA, this, sub_add_cancel]

lemma contDiffAt_reprA {a : ℝ} {x : E2} (hx : reprA a x ∈ strip a) :
    ContDiffAt ℝ ∞ (reprA a) x :=
  ((contDiff_actE _).contDiffAt).congr_of_eventuallyEq (reprA_eventually hx)

def chartFun (a : ℝ) : MobM → E2 :=
  Quotient.lift (reprA a) (by
    rintro x y ⟨k, rfl⟩
    exact reprA_actE a k y)

@[simp] lemma chartFun_proj (a : ℝ) (x : E2) : chartFun a (proj x) = reprA a x := rfl

lemma mem_strip_of_proj {b : ℝ} {x : E2} (h : proj x ∈ proj '' strip b) :
    reprA b x ∈ strip b := by
  obtain ⟨y, hy, hxy⟩ := h
  have : reprA b x = reprA b y := by
    rw [← chartFun_proj, ← chartFun_proj, hxy]
  rw [this, reprA_of_mem hy]; exact hy

def chartM (a : ℝ) : OpenPartialHomeomorph MobM E2 where
  toFun := chartFun a
  invFun := proj
  source := proj '' strip a
  target := strip a
  map_source' := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [reprA_of_mem hy] using hy
  map_target' := fun y hy => ⟨y, hy, rfl⟩
  left_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    simp [reprA_of_mem hy]
  right_inv' := fun y hy => by simp [reprA_of_mem hy]
  open_source := isOpenMap_proj _ (isOpen_strip a)
  open_target := isOpen_strip a
  continuousOn_toFun := by
    rintro _ ⟨y, hy, rfl⟩
    apply ContinuousAt.continuousWithinAt
    intro V hV
    rw [chartFun_proj, reprA_of_mem hy] at hV
    have : proj '' (strip a ∩ V) ∈ 𝓝 (proj y) :=
      isOpenMap_proj.image_mem_nhds (Filter.inter_mem ((isOpen_strip a).mem_nhds hy) hV)
    refine Filter.mem_map.mpr (Filter.mem_of_superset this ?_)
    rintro _ ⟨z, hz, rfl⟩
    show chartFun a (proj z) ∈ V
    rw [chartFun_proj, reprA_of_mem hz.1]; exact hz.2
  continuousOn_invFun := continuous_proj.continuousOn

lemma proj_out (p : MobM) : proj p.out = p := Quotient.out_eq p

instance : ChartedSpace E2 MobM where
  atlas := range chartM
  chartAt p := chartM (p.out 0 - 1/2)
  mem_chart_source p := ⟨p.out, ⟨by linarith, by linarith⟩, proj_out p⟩
  chart_mem_atlas p := mem_range_self _

instance : IsManifold (𝓡 2) ∞ MobM := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
  intro x hx
  have hx' : proj x ∈ proj '' strip b := hx.2
  have : ((chartM a).symm ≫ₕ chartM b : E2 → E2) = reprA b := by
    funext y; rfl
  rw [this]
  exact (contDiffAt_reprA (mem_strip_of_proj hx')).contDiffWithinAt

def mulE (x y : E2) : E2 := mk2 (x 0 + y 0) (x 1 * y 1)

lemma mulE_actE_left (j : ℤ) (x y : E2) : mulE (actE j x) y = actE j (mulE x y) := by
  apply ext2 <;> simp [mulE, actE] <;> ring

lemma mulE_actE_right (j : ℤ) (x y : E2) : mulE x (actE j y) = actE j (mulE x y) := by
  apply ext2 <;> simp [mulE, actE] <;> ring

lemma contDiff_c (i : Fin 2) : ContDiff ℝ ∞ fun x : E2 => x i :=
  contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)

lemma contDiff_mulE : ContDiff ℝ ∞ fun w : E2 × E2 => mulE w.1 w.2 := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · simp only [mulE]
    exact ((contDiff_c 0).comp contDiff_fst).add ((contDiff_c 0).comp contDiff_snd)
  · simp only [mulE]
    exact ((contDiff_c 1).comp contDiff_fst).mul ((contDiff_c 1).comp contDiff_snd)

def mulM : MobM → MobM → MobM :=
  Quotient.lift₂ (fun x y => proj (mulE x y)) (by
    rintro _ _ x y ⟨j, rfl⟩ ⟨k, rfl⟩
    show proj (mulE (actE j x) (actE k y)) = proj (mulE x y)
    rw [mulE_actE_left, mulE_actE_right, proj_actE, proj_actE])

instance : Monoid MobM where
  mul := mulM
  one := proj (mk2 0 1)
  mul_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    show proj (mulE (mulE x y) z) = proj (mulE x (mulE y z))
    congr 1; apply ext2 <;> simp [mulE] <;> ring
  one_mul := by
    rintro ⟨x⟩
    show proj (mulE (mk2 0 1) x) = proj x
    congr 1; apply ext2 <;> simp [mulE]
  mul_one := by
    rintro ⟨x⟩
    show proj (mulE x (mk2 0 1)) = proj x
    congr 1; apply ext2 <;> simp [mulE]

lemma mul_proj (x y : E2) : proj x * proj y = proj (mulE x y) := rfl

lemma contMDiff_mul :
    ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun p : MobM × MobM => p.1 * p.2) := by
  rw [contMDiff_iff]
  constructor
  · have hq : IsOpenQuotientMap (Prod.map proj proj) :=
      (AddAction.isOpenQuotientMap_quotientMk).prodMap (AddAction.isOpenQuotientMap_quotientMk)
    rw [hq.isQuotientMap.continuous_iff]
    exact continuous_proj.comp contDiff_mulE.continuous
  · intro x y
    have key : (extChartAt (𝓡 2) y ∘ (fun p : MobM × MobM => p.1 * p.2) ∘
        (extChartAt ((𝓡 2).prod (𝓡 2)) x).symm) =
        fun w : E2 × E2 => reprA (y.out 0 - 1/2) (mulE w.1 w.2) := by
      funext w; rfl
    rw [key]
    intro w hw
    have h2 := hw.2
    simp only [mem_preimage, extChartAt_source] at h2
    change proj (mulE w.1 w.2) ∈ proj '' strip (y.out 0 - 1/2) at h2
    exact ((contDiffAt_reprA (mem_strip_of_proj h2)).comp w
      contDiff_mulE.contDiffAt).contDiffWithinAt

def det2 (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

def linE (m : ℤ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mk2 (v 0) (sgn m * v 1)
      map_add' := by intro u v; apply ext2 <;> simp <;> ring
      map_smul' := by intro c u; apply ext2 <;> simp <;> ring }

lemma linE_apply (m : ℤ) (v : E2) : linE m v = mk2 (v 0) (sgn m * v 1) := rfl

lemma actE_eq_linE (m : ℤ) : actE m = fun y => linE m y + mk2 m 0 := by
  funext y; apply ext2 <;> simp [actE, linE_apply]

lemma fderiv_actE (m : ℤ) (y : E2) : fderiv ℝ (actE m) y = linE m := by
  rw [actE_eq_linE]
  exact ((linE m).hasFDerivAt.add_const _).fderiv

lemma det2_linE (m : ℤ) (u v : E2) : det2 (linE m u) (linE m v) = sgn m * det2 u v := by
  simp [det2, linE_apply]; ring

lemma det2_ne_of_li {u v : E2} (h : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    det2 u v ≠ 0 := by
  intro hd
  have e1 := h (v 1) (-(u 1)) (by
    apply ext2 <;> simp [det2] at hd ⊢ <;> linarith)
  have e2 := h (v 0) (-(u 0)) (by
    apply ext2 <;> simp [det2] at hd ⊢ <;> nlinarith [e1.1, e1.2])
  have hu : u = 0 := by
    apply ext2
    · simpa using neg_eq_zero.mp e2.2
    · simpa using neg_eq_zero.mp e1.2
  have := h 1 0 (by simp [hu])
  norm_num at this

lemma sgn_neg_one : sgn (-1) = -1 := by simp [sgn]

lemma sgn_sub (a b : ℤ) : sgn (a - b) = sgn a * sgn b := by
  have h1 : sgn (a - b) * sgn b = sgn a := by rw [← sgn_add]; congr 1; ring
  calc sgn (a - b) = sgn (a - b) * (sgn b * sgn b) := by rw [sgn_mul_self, mul_one]
    _ = sgn a * sgn b := by rw [← mul_assoc, h1]

lemma actE_inj {j k : ℤ} {z : E2} (h : actE j z = actE k z) : j = k := by
  have := congrArg (fun w : E2 => w 0) h
  simp [actE] at this
  exact_mod_cast this

def aOf (p : MobM) : ℝ := p.out 0 - 1/2

lemma chartAt_eq (p : MobM) : chartAt E2 p = chartM (aOf p) := rfl

def kOf (z : E2) : ℤ := ⌊aOf (proj z) - z 0⌋ + 1

theorem not_parallelizable_mob : ¬ OMA.S_mo_435410.Parallelizable 2 (𝓡 2) (M := MobM) := by
  rintro ⟨frame, hframe⟩
  -- nondegeneracy
  have hnd : ∀ p : MobM, det2 (frame 0 p) (frame 1 p) ≠ 0 := by
    intro p
    obtain ⟨b, hb⟩ := hframe p
    apply det2_ne_of_li
    intro s t hst
    have hli := b.linearIndependent
    have hb' : (b : Fin 2 → TangentSpace (𝓡 2) p) = ![b 0, b 1] := by
      funext i; fin_cases i <;> rfl
    rw [hb', LinearIndependent.pair_iff] at hli
    apply hli s t
    rw [← hb 0, ← hb 1]; exact hst
  let G : E2 → ℝ := fun z => sgn (kOf z) * det2 (frame 0 (proj z)) (frame 1 (proj z))
  have hG0 : ∀ z, G z ≠ 0 := fun z => mul_ne_zero (sgn_ne _) (hnd _)
  have hG1 : ∀ z, G (actE 1 z) = - G z := by
    intro z
    have hk : kOf (actE 1 z) = kOf z - 1 := by
      simp only [kOf, proj_actE]
      have : aOf (proj z) - (actE 1 z) 0 = (aOf (proj z) - z 0) - (1 : ℤ) := by
        simp [actE]; ring
      rw [this, Int.floor_sub_intCast]; ring
    have hp : proj (actE 1 z) = proj z := proj_actE 1 z
    simp only [G]
    rw [hp, hk, sgn_sub, sgn_one]; ring
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z0
    set p0 := proj z0
    set a0 := aOf p0
    set K0 := ⌊a0 - z0 0⌋ + 1
    -- continuity of the trivialized sections
    have hw : ∀ i : Fin 2, ContinuousAt (fun z : E2 =>
        (trivializationAt E2 (TangentSpace (𝓡 2)) p0 ⟨proj z, frame i (proj z)⟩).2) z0 := by
      intro i
      have h1 := ((Bundle.contMDiffAt_section p0).mp ((frame i).contMDiff p0)).continuousAt
      exact h1.comp continuous_proj.continuousAt
    have hmem0 : reprA a0 z0 ∈ strip a0 := by
      apply mem_strip_of_proj
      have := mem_chart_source E2 p0
      rw [chartAt_eq] at this
      exact this
    have hev : ∀ᶠ z in 𝓝 z0, reprA a0 z = actE K0 z ∧ actE K0 z ∈ strip a0 := by
      have h1 := reprA_eventually hmem0
      have h2 : actE K0 ⁻¹' strip a0 ∈ 𝓝 z0 := by
        apply (continuous_actE K0).continuousAt.preimage_mem_nhds
        apply (isOpen_strip a0).mem_nhds
        rw [← h1.self_of_nhds]; exact hmem0
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hcont : ContinuousAt (fun z : E2 => sgn K0 * det2
        (trivializationAt E2 (TangentSpace (𝓡 2)) p0 ⟨proj z, frame 0 (proj z)⟩).2
        (trivializationAt E2 (TangentSpace (𝓡 2)) p0 ⟨proj z, frame 1 (proj z)⟩).2) z0 := by
      unfold det2
      exact continuousAt_const.mul
        ((((contDiff_c 0).continuous.continuousAt.comp (hw 0)).mul
          ((contDiff_c 1).continuous.continuousAt.comp (hw 1))).sub
         (((contDiff_c 1).continuous.continuousAt.comp (hw 0)).mul
          ((contDiff_c 0).continuous.continuousAt.comp (hw 1))))
    refine hcont.congr ?_
    filter_upwards [hev] with z hz
    set z' := actE (kOf z) z with hz'
    set m := ⌊a0 - z' 0⌋ + 1 with hm
    have hrz : reprA a0 z' = reprA a0 z := reprA_actE a0 _ z
    have hmem' : reprA a0 z' ∈ strip a0 := by rw [hrz, hz.1]; exact hz.2
    have hm2 : m = K0 - kOf z := by
      have e1 : reprA a0 z' = actE m z' := rfl
      rw [hrz, hz.1, hz', actE_actE] at e1
      have := actE_inj e1
      omega
    have hfd : fderiv ℝ (reprA a0) z' = linE m := by
      rw [(reprA_eventually hmem').fderiv_eq, fderiv_actE]
    have htriv : ∀ v : TangentSpace (𝓡 2) (proj z),
        (trivializationAt E2 (TangentSpace (𝓡 2)) p0 ⟨proj z, v⟩).2 =
        linE m (show E2 from v) := by
      intro v
      rw [TangentBundle.trivializationAt_apply]
      show fderivWithin ℝ (reprA a0) (range (𝓡 2)) z' v = _
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hfd]
    simp only [G]
    rw [htriv, htriv, det2_linE, hm2, sgn_sub]
    calc sgn K0 * (sgn K0 * sgn (kOf z) * det2 (frame 0 (proj z)) (frame 1 (proj z)))
        = (sgn K0 * sgn K0) * (sgn (kOf z) * det2 (frame 0 (proj z)) (frame 1 (proj z))) := by
          ring
      _ = _ := by rw [sgn_mul_self, one_mul]
  -- connectedness argument
  have hpc : IsPreconnected (range G) := isPreconnected_range hGc
  obtain ⟨z⟩ : Nonempty E2 := inferInstance
  have hz1 : G z ∈ range G := mem_range_self _
  have hz2 : -G z ∈ range G := ⟨actE 1 z, hG1 z⟩
  rcases lt_or_gt_of_ne (hG0 z) with h | h
  · obtain ⟨w, hw⟩ := hpc.Icc_subset hz1 hz2 ⟨h.le, by linarith⟩
    exact hG0 w hw
  · obtain ⟨w, hw⟩ := hpc.Icc_subset hz2 hz1 ⟨by linarith, h.le⟩
    exact hG0 w hw

end MobX331
end

theorem OMA.solution : type_of% @OMA.S_mo_435410.main := by
  left
  exact ⟨2, MobX331.MobM, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, MobX331.contMDiff_mul, MobX331.not_parallelizable_mob⟩
