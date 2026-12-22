import OMAStatements.S_mo_404113

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {a b : ℝ}

theorem wp (ha : 0 < a) (hb : 0 < b) (t : ℝ) : 0 < spectralWeight a b t := by
  unfold spectralWeight
  dsimp
  positivity

theorem wc (ha : 0 < a) (hb : 0 < b) : Continuous (spectralWeight a b) := by
  unfold spectralWeight
  dsimp
  exact Continuous.rpow (by fun_prop) continuous_const (fun x => Or.inl (by positivity))

theorem wle (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    spectralWeight a b t ≤ t ^ (-(2 * a + 1)) := by
  rw [show -(2 * a + 1) = 2 * (-(a + 1 / 2)) by ring, Real.rpow_mul ht.le,
    Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    (by linarith)

theorem wi (ha : 0 < a) (hb : 0 < b) : Integrable (spectralWeight a b) := by
  have hr : IntegrableOn (spectralWeight a b) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt
      (show -(2 * a + 1) < -1 by linarith) zero_lt_one) (wc ha hb).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (wp ha hb t).le]
    exact wle ha b (zero_lt_one.trans ht)
  have hl := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (f := spectralWeight a b) (s := Ioi 1) measurableEmbedding_neg).mpr hr
  have he : (fun x : ℝ => -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
    ext x
    simp [lt_neg]
  change IntegrableOn (fun t : ℝ => spectralWeight a b (-t)) ((fun x : ℝ => -x) ⁻¹' Ioi 1) at hl
  rw [he] at hl
  simp only [spectralWeight, neg_sq] at hl
  apply integrableOn_univ.mp
  rw [show (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, true_iff]
    grind]
  exact (hl.union (wc ha hb).integrableOn_Icc).union hr

theorem wz (ha : 0 < a) (hb : 0 < b) : 0 < ∫ t, spectralWeight a b t :=
  integral_pos_of_integrable_nonneg_nonzero (wc ha hb) (wi ha hb)
    (fun t => (wp ha hb t).le) (wp ha hb 0).ne'

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

abbrev U := Icc (0 : ℝ) 1
abbrev B := C(↥U, ℝ)
abbrev μ : Measure ℝ := volume.restrict U
abbrev H := Lp ℝ 2 μ

def extI (f : B) (x : ℝ) := f (projIcc 0 1 zero_le_one x)

theorem ext_cont (f : B) : Continuous (extI f) :=
  f.continuous.comp continuous_projIcc

theorem ext_val (f : B) (x : U) : extI f x = f x := by
  simp [extI, projIcc_of_mem _ x.property]

theorem ext_mem (f : B) : MemLp (extI f) 2 μ :=
  MemLp.of_bound (ext_cont f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

def J₀ : B →ₗ[ℝ] H where
  toFun f := (ext_mem f).toLp _
  map_add' f g := (ext_mem f).toLp_add (ext_mem g)
  map_smul' c f := (ext_mem f).toLp_const_smul c

theorem Jbound (f : B) : ‖J₀ f‖ ≤ ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖J₀ f x‖ ≤ ‖f‖ := by
    filter_upwards [(ext_mem f).coeFn_toLp] with x hx
    change ‖(ext_mem f).toLp _ x‖ ≤ _
    rw [hx]
    exact f.norm_coe_le_norm _
  simpa [measureUnivNNReal, μ, U] using Lp.norm_le_of_ae_bound (norm_nonneg f) h

def J : B →L[ℝ] H := J₀.mkContinuous 1 (fun f => by simpa using Jbound f)

theorem Jae (f : B) : ⇑(J f) =ᵐ[μ] extI f := (ext_mem f).coeFn_toLp

theorem Jinner (f g : B) : ⟪J f, J g⟫ = ∫ x in interval, extI f x * extI g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Jae f, Jae g] with x hx hy
  simp [hx, hy, mul_comm]

def co (t : ℝ) : B := ⟨fun x => Real.cos (t * x), by fun_prop⟩
def si (t : ℝ) : B := ⟨fun x => Real.sin (t * x), by fun_prop⟩

theorem cc : Continuous co := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [co, ContinuousMap.coe_mk]
  fun_prop

theorem sc : Continuous si := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [si, ContinuousMap.coe_mk]
  fun_prop

theorem cn (t : ℝ) : ‖co t‖ ≤ 1 :=
  ((co t).norm_le zero_le_one).mpr fun _ => Real.abs_cos_le_one _

theorem sn (t : ℝ) : ‖si t‖ ≤ 1 :=
  ((si t).norm_le zero_le_one).mpr fun _ => Real.abs_sin_le_one _

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

-- Integrate the rank-one maps with values in continuous functions. Composing with J gives the
-- operator on the Hilbert space.
structure Density where
  w : ℝ → ℝ
  pos : ∀ t, 0 < w t
  cont : Continuous w
  int : Integrable w

def rank (v : B) : H →L[ℝ] B := (innerSL ℝ (J v)).smulRight v

theorem rank_cont : Continuous rank := by
  change Continuous fun v => ContinuousLinearMap.smulRightL ℝ H B (innerSL ℝ (J v)) v
  fun_prop

theorem rank_bound {v : B} (hv : ‖v‖ ≤ 1) : ‖rank v‖ ≤ 1 := by
  unfold rank
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h : ‖J v‖ ≤ 1 := (Jbound v).trans hv
  exact mul_le_one₀ ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_one₀ (norm_innerSL_le ℝ) (norm_nonneg _) h)) (norm_nonneg _) hv

theorem rank_compact (v : B) : IsCompactOperator (rank v) :=
  (isCompactOperator_id.comp_clm (innerSL ℝ (J v))).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

theorem int_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ → E →L[ℝ] F} (hi : Integrable g) (hc : ∀ t, IsCompactOperator (g t)) :
    IsCompactOperator (show E →L[ℝ] F from ∫ t, g t) := by
  let S := compactOperator (RingHom.id ℝ) E F
  have : IsClosed (S : Set (E →L[ℝ] F)) := isClosed_setOfPred_isCompactOperator
  change (∫ t, g t) ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL (∫ t, g t) = 0
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := (E →L[ℝ] F) ⧸ S) S.mkQL hi).symm.trans ?_
  have hz (t : ℝ) : S.mkQL (g t) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hc t)
  simp [hz]

theorem int_ops {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : ℝ → E →L[ℝ] F) (d : Density) (h : Continuous g)
    (hn : ∀ t, ‖g t‖ ≤ d.w t * 2) (hc : ∀ t, IsCompactOperator (g t)) :
    IsCompactOperator (show E →L[ℝ] F from ∫ t, g t) ∧
    (∀ f, Integrable fun t => g t f) ∧
    (∀ f, (∫ t, g t) f = ∫ t, g t f) := by
  have hi : Integrable g :=
    (d.int.mul_const 2).mono' h.aestronglyMeasurable (Eventually.of_forall hn)
  exact ⟨int_compact hi hc, fun f => (ContinuousLinearMap.apply ℝ F f).integrable_comp hi,
    ContinuousLinearMap.integral_apply hi⟩

namespace Density
variable (d : Density)

def piece (t : ℝ) : H →L[ℝ] B := d.w t • (rank (co t) + rank (si t))

def A : H →L[ℝ] B := ∫ t, d.piece t
def T : H →L[ℝ] H := J.comp d.A

set_option maxHeartbeats 1200000 in
theorem ops : IsCompactOperator d.A ∧ (∀ f, Integrable fun t => d.piece t f) ∧
    (∀ f, d.A f = ∫ t, d.piece t f) := by
  refine int_ops d.piece d (d.cont.smul
    ((rank_cont.comp cc).add (rank_cont.comp sc))) ?_ (fun t =>
    ((rank_compact (co t)).add (rank_compact (si t))).smul (d.w t))
  intro t
  rw [piece, norm_smul, Real.norm_of_nonneg (d.pos t).le]
  apply mul_le_mul_of_nonneg_left _ (d.pos t).le
  exact (norm_add_le _ _).trans (by linarith [rank_bound (cn t), rank_bound (sn t)])

theorem compact : IsCompactOperator d.T := d.ops.1.clm_comp J

theorem app_int (f : H) : Integrable fun t => d.piece t f := d.ops.2.1 f

theorem app (f : H) : d.A f = ∫ t, d.piece t f := d.ops.2.2 f

theorem tform (f g : H) : ⟪g, d.T f⟫ = ∫ t, ⟪g, J (d.piece t f)⟫ := by
  change ⟪g, J (d.A f)⟫ = _
  rw [d.app, ← J.integral_comp_comm (d.app_int f),
    integral_inner (J.integrable_comp (d.app_int f))]

theorem expand (t : ℝ) (f g : H) :
    ⟪g, J (d.piece t f)⟫ =
      d.w t * (⟪J (co t), f⟫ * ⟪J (co t), g⟫ + ⟪J (si t), f⟫ * ⟪J (si t), g⟫) := by
  change ⟪g, J (d.w t • (⟪J (co t), f⟫ • co t + ⟪J (si t), f⟫ • si t))⟫ = _
  simp only [map_smul, map_add, real_inner_smul_right, inner_add_right]
  rw [real_inner_comm g, real_inner_comm g]

theorem symm : d.T.IsSymmetric := by
  intro f g
  change ⟪d.T f, g⟫ = ⟪f, d.T g⟫
  rw [real_inner_comm g, d.tform, d.tform]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only; rw [d.expand, d.expand]; ring

def power (f : H) (t : ℝ) := d.w t * (⟪J (co t), f⟫ ^ 2 + ⟪J (si t), f⟫ ^ 2)

theorem power_eq (f : H) (t : ℝ) : d.power f t = ⟪f, J (d.piece t f)⟫ := by
  simp only [power, d.expand, sq]

theorem power_int (f : H) : Integrable (d.power f) := by
  simp_rw [show d.power f = fun t => ⟪f, J (d.piece t f)⟫ from funext (d.power_eq f)]
  exact (innerSL ℝ f).integrable_comp (J.integrable_comp (d.app_int f))

theorem form (f : H) : ⟪f, d.T f⟫ = ∫ t, d.power f t := by
  rw [d.tform]
  simp_rw [d.power_eq]

end Density
end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

theorem denseJ : DenseRange J := by
  refine (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ
    (p := 2) (by norm_num)).mono ?_
  rintro _ ⟨f, rfl⟩
  let g : B := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  refine ⟨g, Lp.ext ?_⟩
  filter_upwards [Jae g, BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with x hx hy hz
  rw [hx, hy, extI, projIcc_of_mem _ hz]
  rfl

theorem co_mul (t s : ℝ) :
    co t * co s = (2⁻¹ : ℝ) • (co (t + s) + co (t - s)) := by
  ext x
  simp only [co, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

-- Cosine products reduce to sums of cosines. Their multipliers form a point-separating algebra
-- on the interval.
theorem denseCos (f : H) (h : ∀ t, ⟪J (co t), f⟫ = 0) : f = 0 := by
  let P (g : B) := ∀ s, ⟪J (g * co s), f⟫ = 0
  let S : Subalgebra ℝ B :=
    { carrier := {g | ∀ v, P v → P (g * v)}
      mul_mem' := by
        intro g b hg hb v hv
        rw [mul_assoc]
        exact hg _ (hb _ hv)
      add_mem' := by
        intro g b hg hb v hv s
        rw [add_mul, add_mul, map_add, inner_add_left, hg v hv s, hb v hv s, add_zero]
      algebraMap_mem' := by
        intro r v hv s
        rw [← Algebra.smul_def, smul_mul_assoc, map_smul, real_inner_smul_left, hv s, mul_zero]
      zero_mem' := by
        intro v _ s
        simp
      one_mem' := by
        intro v hv
        rwa [one_mul] }
  have sep : S.SeparatesPoints := by
    intro x y hxy
    refine ⟨⇑(co 1), ⟨co 1, ?_, rfl⟩, ?_⟩
    · intro v hv s
      rw [mul_comm (co 1), mul_assoc, co_mul, mul_smul_comm, mul_add,
        map_smul, map_add, real_inner_smul_left, inner_add_left, hv, hv]
      simp
    · simp only [co, ContinuousMap.coe_mk, one_mul]
      have hu (z : U) : (z : ℝ) ∈ Icc 0 Real.pi :=
        ⟨z.property.1, z.property.2.trans (by linarith [Real.two_le_pi])⟩
      exact fun e => hxy (Subtype.ext (Real.strictAntiOn_cos.injOn (hu x) (hu y) e))
  have hone : P 1 := fun s => by rw [one_mul, h]
  have hzero (g : B) : ⟪J g, f⟫ = 0 := by
    have hm : g ∈ closure (S : Set B) :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S sep g
    refine closure_minimal (t := {v : B | ⟪J v, f⟫ = 0}) ?_
      (isClosed_eq (J.continuous.inner continuous_const) continuous_const) hm
    intro v hv
    have ht := hv 1 hone 0
    have hz : co 0 = 1 := by ext; simp [co]
    simpa [hz] using ht
  exact inner_self_eq_zero.mp (denseJ.induction_on (p := fun g => ⟪g, f⟫ = 0) f
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hzero)

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : E →L[ℝ] E}

theorem peak (hc : IsCompactOperator L) (hs : L.IsSymmetric)
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪x, L x⟫) (hne : ∃ x : E, x ≠ 0) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ L u = r • u ∧
      ∀ x : E, ⟪x, L x⟫ ≤ r * ‖x‖ ^ 2 := by
  have hn : L ≠ 0 := by
    obtain ⟨x,hx⟩ := hne
    intro h
    simpa [h] using hp x hx
  have h := mt (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hc hs).mp hn
  push Not at h
  obtain ⟨k,hk,hk0⟩ := h
  obtain ⟨r,hr,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (show (spectrum ℝ L).Nonempty from ⟨k,(hc.hasEigenvalue_iff_mem_spectrum hk0).mp hk⟩)
  rw [L.spectralRadius_eq_nnnorm hs.isSelfAdjoint, ENNReal.coe_inj] at he
  have hn' : ‖r‖ = ‖L‖ := congrArg (fun a : NNReal => (a : ℝ)) he
  have hr0 : r ≠ 0 := norm_pos_iff.mp (hn'.symm ▸ norm_pos_iff.mpr hn)
  obtain ⟨v,hv⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hr0).mpr hr).exists_hasEigenvector
  have hv' : L v = r • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hrp : 0 < r := by
    have hpos := hp v hv.2
    rw [hv', real_inner_smul_right, real_inner_self_eq_norm_sq] at hpos
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  rw [Real.norm_of_nonneg hrp.le] at hn'
  refine ⟨‖v‖⁻¹ • v, ?_, r, hrp, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv.2)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.2)]
  · rw [map_smul, hv', smul_comm]
  · intro x
    calc
      _ ≤ ‖x‖ * ‖L x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _)
      _ = _ := by rw [hn']; ring

omit [CompleteSpace E] in
theorem peakOn (hc : IsCompactOperator L) (hs : L.IsSymmetric)
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪x, L x⟫)
    (V : Submodule ℝ E) [CompleteSpace V] (hi : ∀ v ∈ V, L v ∈ V)
    (hne : ∃ x ∈ V, x ≠ (0 : E)) :
    ∃ u ∈ V, ‖u‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ L u = r • u ∧
      ∀ x ∈ V, ⟪x, L x⟫ ≤ r * ‖x‖ ^ 2 := by
  obtain ⟨z,hz,hz'⟩ := hne
  obtain ⟨u,hu,r,hr,he,hm⟩ := peak (L := L.restrict hi)
    (IsCompactOperator.restrict' (f := L.toLinearMap) hc hi) (hs.restrict_invariant hi)
    (fun x hx => hp x (fun h => hx (Subtype.ext h)))
    ⟨⟨z,hz⟩, fun h => hz' (congrArg Subtype.val h)⟩
  exact ⟨u,u.property,hu,r,hr,congrArg Subtype.val he,fun x hx => hm ⟨x,hx⟩⟩

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

structure System (L : E →L[ℝ] E) where
  e : ℕ → E
  r : ℕ → ℝ
  onb : Orthonormal ℝ e
  pos : ∀ i, 0 < r i
  eigen : ∀ i, L (e i) = r i • e i
  anti : Antitone r
  max : ∀ n x, (∀ i < n, ⟪e i, x⟫ = 0) → ⟪x, L x⟫ ≤ r n * ‖x‖ ^ 2

-- At each step take a top eigenvector on the orthogonal complement of the previous choices.
theorem greedy [CompleteSpace E] {L : E →L[ℝ] E}
    (hc : IsCompactOperator L) (hs : L.IsSymmetric)
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪x, L x⟫)
    (many : ∀ (u : ℕ → E) (n : ℕ), ∃ x : E, x ≠ 0 ∧ ∀ i < n, ⟪u i, x⟫ = 0) :
    Nonempty (System L) := by
  let P (V : Submodule ℝ E) (u : E) :=
    u ∈ V ∧ ‖u‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ L u = r • u ∧
      ∀ x ∈ V, ⟪x, L x⟫ ≤ r * ‖x‖ ^ 2
  let pick (V : Submodule ℝ E) := Classical.epsilon (P V)
  let V : ℕ → Submodule ℝ E := Nat.rec ⊤ fun _ W => W ⊓ (ℝ ∙ pick W)ᗮ
  let u (n : ℕ) := pick (V n)
  have mem (n : ℕ) (x : E) : x ∈ V n ↔ ∀ i < n, ⟪u i, x⟫ = 0 := by
    induction n with
    | zero => simp [show V 0 = ⊤ from rfl]
    | succ n ih =>
      change x ∈ V n ⊓ (ℝ ∙ u n)ᗮ ↔ _
      rw [Submodule.mem_inf, ih, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact ⟨fun h i hi => if he : i = n then he.symm ▸ h.2 else h.1 i (by omega),
        fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩
  have cl (n : ℕ) : IsClosed {x : E | x ∈ V n} := by
    induction n with
    | zero => exact isClosed_univ
    | succ n ih => exact ih.inter (Submodule.isClosed_orthogonal (ℝ ∙ u n))
  have spec (n : ℕ) : P (V n) (u n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have aux (W : Submodule ℝ E) (hw : IsClosed {x : E | x ∈ W})
          (hi : ∀ x ∈ W, L x ∈ W) (hn : ∃ x ∈ W, x ≠ (0 : E)) : ∃ x, P W x := by
        have : CompleteSpace W := hw.completeSpace_coe
        exact peakOn hc hs hp W hi hn
      apply Classical.epsilon_spec
      apply aux (V n) (cl n)
      · intro x hx
        apply (mem n _).mpr
        intro i hi
        obtain ⟨r,_,he,_⟩ := (ih i hi).2.2
        have hy : ⟪L (u i), x⟫ = ⟪u i, L x⟫ := hs _ _
        rw [← hy, he, real_inner_smul_left, (mem n x).mp hx i hi, mul_zero]
      · obtain ⟨x,hx,ho⟩ := many u n
        exact ⟨x,(mem n x).mpr ho,hx⟩
  choose r hr he hm using fun n => (spec n).2.2
  have horth (i j : ℕ) (h : i < j) : ⟪u i, u j⟫ = 0 := (mem j _).mp (spec j).1 i h
  refine ⟨⟨u,r,⟨fun n => (spec n).2.1, ?_⟩,hr,he,?_,fun n x h =>
    hm n x ((mem n _).mpr h)⟩⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with hij|hij
    · exact horth i j hij
    · exact (real_inner_comm _ _).trans (horth j i hij)
  · intro i j hij
    have h := hm i (u j) ((mem i _).mpr fun k hk => horth k j (hk.trans_le hij))
    simpa [he, real_inner_smul_right, real_inner_self_eq_norm_sq, (spec j).2.1] using h

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

namespace Density
variable (d : Density)

theorem strict {f : H} (hf : f ≠ 0) : 0 < ⟪f, d.T f⟫ := by
  rw [d.form]
  obtain ⟨t, ht⟩ := not_forall.mp (mt (denseCos f) hf)
  have hc : Continuous (d.power f) := d.cont.mul
    ((((J.continuous.comp cc).inner continuous_const).pow 2).add
      (((J.continuous.comp sc).inner continuous_const).pow 2))
  refine integral_pos_of_integrable_nonneg_nonzero (x := t) hc (d.power_int f)
    (fun s => mul_nonneg (d.pos s).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
  exact (mul_pos (d.pos t) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht)
    (sq_nonneg _))).ne'

def wave (x : U) (t : ℝ) : B := d.w t • (co t x • co t + si t x • si t)
def K (x : U) : B := ∫ t, d.wave x t

theorem wave_int (x : U) : Integrable (d.wave x) := by
  have hc : Continuous (d.wave x) :=
    d.cont.smul (((cc.eval continuous_const).smul cc).add ((sc.eval continuous_const).smul sc))
  refine (d.int.mul_const 2).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [wave, norm_smul, Real.norm_of_nonneg (d.pos t).le]
  apply mul_le_mul_of_nonneg_left _ (d.pos t).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add (mul_le_one₀ (((co t).norm_coe_le_norm x).trans (cn t))
    (norm_nonneg _) (cn t)) (mul_le_one₀ (((si t).norm_coe_le_norm x).trans (sn t))
    (norm_nonneg _) (sn t))

theorem kval (x y : U) : d.K x y =
    ∫ t, d.w t * Real.cos (t * ((x : ℝ) - (y : ℝ))) := by
  rw [K, ContinuousMap.integral_apply (d.wave_int x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp [wave, co, si, mul_sub, Real.cos_sub, mul_add]

theorem eval (x : U) (f : H) : d.A f x = ⟪f, J (d.K x)⟫ := by
  rw [K, d.app, ContinuousMap.integral_apply (d.app_int f),
    ← J.integral_comp_comm (d.wave_int x), ← integral_inner (J.integrable_comp (d.wave_int x))]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change (d.w t • (⟪J (co t), f⟫ • co t + ⟪J (si t), f⟫ • si t) : B) x = _
  simp only [wave, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    map_smul, map_add, real_inner_smul_right, inner_add_right]
  rw [real_inner_comm f, real_inner_comm f]
  ring
end Density

def md {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) : Density where
  w t := v / (∫ s, spectralWeight a b s) * spectralWeight a b t
  pos t := mul_pos (div_pos hv (wz ha hb)) (wp ha hb t)
  cont := continuous_const.mul (wc ha hb)
  int := (wi ha hb).const_mul _

theorem mdK {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (x y : U) :
    (md ha hb hv).K x y = matern a b v x y := by
  rw [Density.kval, matern]
  simp only [md, mul_assoc, integral_const_mul]
  rw [div_mul_eq_mul_div]
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_comm _ _

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

namespace Density
variable (d : Density)

def mass := ∫ t, d.w t

theorem masspos : 0 < d.mass := integral_pos_of_integrable_nonneg_nonzero
  d.cont d.int (fun t => (d.pos t).le) (d.pos 0).ne'

-- Complete the two squares in the frequency variable to bound evaluation of the integral
-- operator.
theorem young (f : H) (x : U) : 2 * d.A f x ≤ ⟪f, d.T f⟫ + d.mass := by
  have hi : Integrable fun t => d.piece t f x :=
    (ContinuousMap.evalCLM ℝ x).integrable_comp (d.app_int f)
  rw [d.app, ContinuousMap.integral_apply (d.app_int f), ← integral_const_mul,
    d.form, mass, ← integral_add (d.power_int f) d.int]
  refine integral_mono (hi.const_mul 2) ((d.power_int f).add d.int) fun t => ?_
  change 2 * (d.w t • (⟪J (co t), f⟫ • co t + ⟪J (si t), f⟫ • si t) : B) x ≤
    d.power f t + d.w t
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, power]
  have h : (si t x) ^ 2 + (co t x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [mul_left_comm]
  nlinarith [mul_nonneg (d.pos t).le (sq_nonneg (⟪J (co t), f⟫ - co t x)),
    mul_nonneg (d.pos t).le (sq_nonneg (⟪J (si t), f⟫ - si t x)),
    congrArg (fun z => d.w t * z) h]

theorem bessel {ι : Type} {u : ι → H} (hu : Orthonormal ℝ u) (v : B)
    (hv : ‖v‖ ≤ 1) (s : Finset ι) : ∑ i ∈ s, ⟪J v, u i⟫ ^ 2 ≤ 1 := by
  have hb : ‖J v‖ ≤ 1 := (Jbound v).trans hv
  have h := hu.sum_inner_products_le (s := s) (J v)
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp_rw [real_inner_comm (J v)] at h
  exact h.trans (by nlinarith [norm_nonneg (J v)])

theorem traceBound {ι : Type} {u : ι → H} (hu : Orthonormal ℝ u) (s : Finset ι) :
    ∑ i ∈ s, ⟪u i, d.T (u i)⟫ ≤ d.mass * 2 := by
  simp_rw [d.form]
  have hi (i : ι) (_ : i ∈ s) := d.power_int (u i)
  rw [← integral_finsetSum s hi, mass, ← integral_mul_const]
  refine integral_mono (integrable_finsetSum s hi) (d.int.mul_const 2) fun t => ?_
  simp only [power, ← Finset.mul_sum, Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (d.pos t).le
  linarith [bessel hu (co t) (cn t) s, bessel hu (si t) (sn t) s]

end Density
namespace System
variable {d : Density} (S : System d.T)

theorem value (i : ℕ) : ⟪S.e i, d.T (S.e i)⟫ = S.r i := by
  rw [S.eigen, real_inner_smul_right, real_inner_self_eq_norm_sq, S.onb.1, one_pow, mul_one]

theorem complete (hp : ∀ x : H, x ≠ 0 → 0 < ⟪x, d.T x⟫)
    (f : H) (h : ∀ i, ⟪S.e i, f⟫ = 0) : f = 0 := by
  have hm : Summable S.r := by
    apply summable_of_sum_le (c := d.mass * 2) (fun i => (S.pos i).le)
    intro s
    simpa only [S.value] using d.traceBound S.onb s
  have ht := hm.tendsto_atTop_zero.mul_const (‖f‖ ^ 2)
  rw [zero_mul] at ht
  by_contra hf
  exact (hp f hf).not_ge (ge_of_tendsto ht (Eventually.of_forall fun n =>
    S.max n f fun i _ => h i))

end System
end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

theorem injJ : Function.Injective J := by
  intro f g he
  have ha : extI f =ᵐ[μ] extI g := (Jae f).symm.trans (he.symm ▸ Jae g)
  have h := Measure.eqOn_of_ae_eq ha (ext_cont f).continuousOn (ext_cont g).continuousOn
    (by rw [closure_interior_Icc zero_ne_one])
  ext x
  simpa only [ext_val] using h x.property

namespace System
variable {d : Density} (S : System d.T)

def v (i : ℕ) : B := (S.r i)⁻¹ • d.A (S.e i)

theorem jv (i : ℕ) : J (S.v i) = S.e i := by
  rw [v, map_smul]
  change (S.r i)⁻¹ • d.T (S.e i) = _
  rw [S.eigen, inv_smul_smul₀ (S.pos i).ne']

theorem av (i : ℕ) : d.A (S.e i) = S.r i • S.v i := by
  rw [v, smul_inv_smul₀ (S.pos i).ne']

theorem diag (x : U) (s : Finset ℕ) :
    ∑ i ∈ s, S.r i * S.v i x ^ 2 ≤ d.mass := by
  let f := ∑ i ∈ s, S.v i x • S.e i
  have hv : d.A f x = ∑ i ∈ s, S.r i * S.v i x ^ 2 := by
    simp only [f, map_sum, map_smul, S.av, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw : ⟪f, d.T f⟫ = ∑ i ∈ s, S.r i * S.v i x ^ 2 := by
    have h (i : ℕ) (hi : i ∈ s) : ⟪f, S.e i⟫ = S.v i x := by
      simp [f, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp S.onb, hi]
    conv_lhs =>
      rhs
      unfold f
      rw [map_sum]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [map_smul, S.eigen, real_inner_smul_right, real_inner_smul_right, h i hi]
      ring
  linarith [d.young f x]

def term (x : U) (i : ℕ) : B := (S.r i * S.v i x) • S.v i

-- For each fixed x the diagonal bound gives uniform control of tails in the other variable by
-- Cauchy-Schwarz.
theorem series (x : U) : Summable (S.term x) := by
  have hn (y : U) (i : ℕ) : 0 ≤ S.r i * S.v i y ^ 2 :=
    mul_nonneg (S.pos i).le (sq_nonneg _)
  have hs := summable_of_sum_le (f := fun i => S.r i * S.v i x ^ 2)
    (hn x) (S.diag x)
  apply summable_iff_vanishing.mpr
  intro e he
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨s,h⟩ := summable_iff_vanishing.mp hs (Iio (ε ^ 2 / d.mass))
    (Iio_mem_nhds (div_pos (sq_pos_of_pos hε) d.masspos))
  refine ⟨s, fun t ht => he' ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hl := (lt_div_iff₀ d.masspos).mp (show ∑ i ∈ t, S.r i * S.v i x ^ 2 <
    ε ^ 2 / d.mass from h t ht)
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr ?_)
    ((Real.sqrt_lt (mul_nonneg (Finset.sum_nonneg fun i _ => hn x i) d.masspos.le) hε.le).mpr hl)
  intro y
  rw [Real.norm_eq_abs, ContinuousMap.sum_apply]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (r := fun i => S.term x i y) (f := fun i =>
    S.r i * S.v i x ^ 2) (g := fun i => S.r i * S.v i y ^ 2)
    (fun i _ => hn x i) (fun i _ => hn y i) ?_) ?_
  · intro i _
    simp only [term, ContinuousMap.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (S.diag y t) (Finset.sum_nonneg fun i _ => hn x i)

set_option maxHeartbeats 900000 in
theorem mercer (x y : U) :
    HasSum (fun i => S.r i * S.v i x * S.v i y) (d.K x y) := by
  obtain ⟨g,hg⟩ := S.series x
  have he : g = d.K x := by
    apply injJ
    apply sub_eq_zero.mp
    apply S.complete (fun _ h => d.strict h)
    intro j
    rw [inner_sub_right, sub_eq_zero, ← d.eval, S.av, ContinuousMap.smul_apply, smul_eq_mul]
    have h := (hg.map J J.continuous).map (innerSL ℝ (S.e j)) (innerSL ℝ (S.e j)).continuous
    change HasSum (fun i => ⟪S.e j, J (S.term x i)⟫) ⟪S.e j, J g⟫ at h
    apply h.unique
    convert! hasSum_ite_eq j (S.r j * S.v j x) using 1
    funext i
    by_cases hij : i = j
    · subst i
      simp [term, S.jv, real_inner_smul_right, S.onb.1]
    · simp [term, S.jv, real_inner_smul_right, orthonormal_iff_ite.mp S.onb, hij, Ne.symm hij]
  subst g
  exact hg.map (ContinuousMap.evalCLM ℝ y) (ContinuousMap.evalCLM ℝ y).continuous

end System
end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

open Real

theorem meanCo (t : ℝ) (h : sin t = 0) :
    ⟪J (co t), J 1⟫ = if t = 0 then 1 else 0 := by
  rw [Jinner]
  have eq : (∫ x in interval, extI (co t) x * extI 1 x) =
      ∫ x in Icc (0 : ℝ) 1, cos (t * x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc
      (a := (0 : ℝ)) (b := 1))] with x hx
    simp [extI, projIcc_of_mem _ hx, co]
  rw [eq]
  split_ifs with ht
  · simp [ht, Measure.real]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left cos ht, integral_cos]
    simp [h]

def freq (n : ℕ) := ((n : ℝ) + 1) * π
def testVec (n : ℕ) := Real.sqrt 2 • J (co (freq n))

theorem cosON : Orthonormal ℝ testVec := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have hp (k : ℕ) : 0 < freq k := by unfold freq; positivity
  have hz (k : ℕ) : sin (freq k) = 0 := by
    simpa [freq] using sin_nat_mul_pi (k + 1)
  have hinj : freq i = freq j ↔ i = j := by
    simp [freq, mul_left_inj' pi_ne_zero]
  have he : ⟪J (co (freq i)), J (co (freq j))⟫ =
      ⟪J (co (freq i) * co (freq j)), J 1⟫ := by
    rw [Jinner, Jinner]
    simp [extI]
  rw [testVec, testVec, real_inner_smul_left, real_inner_smul_right, he, co_mul,
    map_smul, map_add, real_inner_smul_left, inner_add_left,
    meanCo _ (by rw [sin_add, hz, hz]; ring), meanCo _ (by rw [sin_sub, hz, hz]; ring),
    if_neg (add_pos (hp i) (hp j)).ne', ← mul_assoc, ← sq,
    Real.sq_sqrt (by norm_num)]
  simp only [sub_eq_zero, hinj]
  ring

theorem many (u : ℕ → H) (n : ℕ) : ∃ x : H, x ≠ 0 ∧ ∀ i < n, ⟪u i, x⟫ = 0 := by
  let F : H →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  by_contra! he
  have hf : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    obtain ⟨i,hi,hi'⟩ := he x h
    exact hi' (congrFun hx ⟨i,hi⟩)
  have : Finite ℕ := (cosON.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hf)).finite
  exact not_finite ℕ

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {ι : Type} {u : ι → H}

def loss (u : ι → H) (s : Finset ι) (x : H) := ∑ i ∈ s, ⟪u i, x⟫ ^ 2
def rest (u : ι → H) (s : Finset ι) (x : H) := x - ∑ i ∈ s, ⟪u i, x⟫ • u i

theorem rest_perp (hu : Orthonormal ℝ u) {s : Finset ι} {i : ι} (hi : i ∈ s) (x : H) :
    ⟪u i, rest u s x⟫ = 0 := by
  classical
  simp [rest, inner_sub_right, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp hu, hi]

theorem rest_inner (u : ι → H) (s : Finset ι) (x y : H) :
    ⟪x, rest u s y⟫ = ⟪rest u s x, y⟫ := by
  simp only [rest, inner_sub_right, inner_sub_left, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x, mul_comm]

theorem rest_dot (u : ι → H) (s : Finset ι) (x : H) :
    ⟪x, rest u s x⟫ = ‖x‖ ^ 2 - loss u s x := by
  rw [rest_inner, rest, inner_sub_left, real_inner_self_eq_norm_sq, sum_inner]
  simp only [loss, real_inner_smul_left, sq]

theorem rest_id (hu : Orthonormal ℝ u) (s : Finset ι) (x : H) :
    ‖rest u s x‖ ^ 2 = ‖x‖ ^ 2 - loss u s x := by
  rw [← rest_dot, ← real_inner_self_eq_norm_sq]
  conv_lhs =>
    lhs
    unfold rest
  rw [inner_sub_left, sum_inner, Finset.sum_eq_zero, sub_zero]
  intro i hi
  rw [real_inner_smul_left, rest_perp hu hi, mul_zero]

theorem loss_sum {κ : Type} {v : κ → H} (hv : Orthonormal ℝ v)
    (hu : Orthonormal ℝ u) (s : Finset ι) (t : Finset κ) :
    ∑ j ∈ t, loss u s (v j) ≤ (s.card : ℝ) := by
  unfold loss
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
  have h := hv.sum_inner_products_le (s := t) (u i)
  simp only [Real.norm_eq_abs, sq_abs, hu.1, one_pow] at h
  simp_rw [real_inner_comm (u i)] at h
  exact h

-- Bessel bounds the total squared projection of the test cosines onto the first n eigenvectors.
-- One cosine therefore retains a large orthogonal component.
theorem witness {d : Density} (S : System d.T) (n : ℕ) :
    ∃ k < 2 * (n + 1), ∃ f : H, ‖f‖ ≤ 1 ∧ 1/4 ≤ ⟪J (co (freq k)), f⟫ ∧
      ∀ i < n, ⟪S.e i, f⟫ = 0 := by
  let s := Finset.range n
  obtain ⟨k,hk,h⟩ : ∃ k < 2 * (n + 1), loss S.e s (testVec k) ≤ 1/2 := by
    by_contra! h
    let t := Finset.range (2 * (n + 1))
    have h1 := loss_sum cosON S.onb s t
    have h2 : ∑ _k ∈ t, (1/2 : ℝ) ≤ ∑ k ∈ t, loss S.e s (testVec k) :=
      Finset.sum_le_sum fun i hi => (h i (Finset.mem_range.mp hi)).le
    have := h2.trans h1
    simp [t,s] at this
    linarith
  refine ⟨k,hk,rest S.e s (testVec k),?_,?_,fun i hi => rest_perp S.onb
    (Finset.mem_range.mpr hi) _⟩
  · have hn := rest_id S.onb s (testVec k)
    rw [cosON.1] at hn
    have hh : 0 ≤ loss S.e s (testVec k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · have hn := rest_dot S.e s (testVec k)
    rw [cosON.1] at hn
    conv_lhs at hn =>
      lhs
      unfold testVec
    rw [real_inner_smul_left] at hn
    have ht : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    by_contra! he
    nlinarith [mul_lt_mul_of_pos_left he (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

open Real

theorem near_cos {f : H} (hf : ‖f‖ ≤ 1) {t s : ℝ} (h : 1/4 ≤ ⟪J (co s), f⟫)
    (ht : t ∈ Icc s (s + 1/8)) : 1/8 ≤ ⟪J (co t), f⟫ := by
  have hn : ‖co s - co t‖ ≤ 1/8 := by
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1/8)).mpr
    intro x
    refine (abs_cos_sub_cos_le (s * x) (t * x)).trans ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg x.property.1, abs_of_nonpos (sub_nonpos.mpr ht.1)]
    nlinarith [ht.2, ht.1, x.property.2]
  have hm : ‖J (co s) - J (co t)‖ ≤ 1/8 := by rw [← map_sub]; exact (Jbound _).trans hn
  have hu := (real_inner_le_norm (J (co s) - J (co t)) f).trans
    (mul_le_mul hm hf (norm_nonneg _) (by norm_num))
  rw [inner_sub_left] at hu
  linarith

theorem weightLower {a b t N : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ N)
    (ht : 0 ≤ t) (ht' : t ≤ (2 * π + 1) * N) :
    spectralWeight a b (2 * π + 1) ≤ spectralWeight a b t * N ^ (2 * a + 1) := by
  have hn' : 0 < N := by linarith
  let k := sqrt (2 * a) / b
  have h1 : k ^ 2 + t ^ 2 ≤ (k ^ 2 + (2 * π + 1) ^ 2) * N ^ 2 := by
    have h := pow_le_pow_left₀ ht ht' 2
    rw [mul_pow] at h
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ N ^ 2 by nlinarith) (sq_nonneg k)]
  have hk : 0 < k := by unfold k; positivity
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1
    (show -(a + 1/2) ≤ 0 by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two N,
    ← Real.rpow_mul hn'.le, show (2 : ℝ) * -(a + 1/2) = -(2*a+1) by ring,
    Real.rpow_neg hn'.le, ← div_eq_mul_inv] at h2
  exact (div_le_iff₀ (by positivity)).mp h2

theorem lower {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (S : System (md ha hb hv).T) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ S.r n * ((n : ℝ) + 1) ^ (2*a+1) := by
  let d := md ha hb hv
  refine ⟨d.w (2*π+1) * (1/8)^2 * (1/8), by have := d.pos (2*π+1); positivity, ?_⟩
  intro n
  obtain ⟨k,hk,f,hf,hh,ho⟩ := witness S n
  let P := ((n : ℝ) + 1) ^ (2*a+1)
  have hp : 0 < P := by unfold P; positivity
  have hq : ⟪f, d.T f⟫ ≤ S.r n :=
    (S.max n f ho).trans (mul_le_of_le_one_right (S.pos n).le
      (by nlinarith [norm_nonneg f]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hp.le)
  rw [d.form, ← integral_mul_const]
  have hi := (d.power_int f).mul_const P
  let I := Icc (freq k) (freq k + 1/8)
  have hi' : volume.real I = 1/8 := by
    simp [I, Real.volume_real_Icc]
  refine le_trans ?_ (setIntegral_le_integral (s := I) hi
    (Eventually.of_forall fun t => mul_nonneg (mul_nonneg (d.pos t).le
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) hp.le))
  rw [← hi']
  refine setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne ?_ hi.integrableOn
  intro t ht
  have hm := near_cos hf hh ht
  have hk' : (k:ℝ) + 1 ≤ 2 * (n + 1 : ℝ) := by exact_mod_cast (show k+1 ≤ 2*(n+1) from hk)
  have hl : 0 < freq k := by unfold freq; positivity
  have hu : t ≤ (2*π+1) * ((n:ℝ)+1) := by
    have h := ht.2
    unfold freq at h
    nlinarith [mul_le_mul_of_nonneg_right hk' pi_pos.le, Nat.cast_nonneg (α := ℝ) n]
  have hd : d.w (2*π+1) ≤ d.w t * P := by
    simp only [d, md, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weightLower ha hb (by simp) (hl.le.trans ht.1) hu)
      (div_pos hv (wz ha hb)).le
  change _ ≤ (d.w t * (_ + _)) * P
  rw [hi', mul_right_comm (d.w t)]
  exact mul_le_mul hd (by nlinarith [sq_nonneg ⟪J (si t), f⟫]) (sq_nonneg _)
    (mul_nonneg (d.pos t).le hp.le)

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

open Real

def mon (k : ℕ) : B := ⟨fun x => (x : ℝ) ^ k, by fun_prop⟩

def poly (n : ℕ) (a : ℕ → ℝ) : B := ∑ i ∈ Finset.range n, a i • mon i

def err (n : ℕ) := 2 / exp n

-- Use a single Taylor polynomial on the entire interval for frequencies up to n/16.
theorem expApprox (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (n : ℝ) / 16) :
    ‖Complex.exp z - ∑ i ∈ Finset.range n, z ^ i / i.factorial‖ ≤ err n := by
  refine (Complex.exp_bound' (n := n) ?_).trans ?_
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  · have he : exp n * exp n ≤ (16:ℝ) ^ n := by
      have h : exp 1 * exp 1 ≤ 16 := by nlinarith [exp_one_lt_d9, exp_pos 1]
      simpa [mul_pow, ← exp_nat_mul] using pow_le_pow_left₀ (by positivity) h n
    have h1 : ‖z‖ ^ n / n.factorial ≤ exp n / 16 ^ n := by
      calc
        _ ≤ ((n:ℝ) / 16) ^ n / n.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
        _ = ((n:ℝ) ^ n / n.factorial) / 16 ^ n := by rw [div_pow, div_right_comm]
        _ ≤ _ := div_le_div_of_nonneg_right
          (pow_div_factorial_le_exp _ (by positivity) n) (by positivity)
    refine (mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [err, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem approx (n : ℕ) (t : ℝ) (ht : |t| ≤ (n:ℝ)/16) :
    (∃ a, ‖co t - poly n a‖ ≤ err n) ∧ (∃ a, ‖si t - poly n a‖ ≤ err n) := by
  let c (i : ℕ) := ((t:ℂ) * Complex.I) ^ i / i.factorial
  have he (x : U) : ‖Complex.exp (↑(t * (x:ℝ)) * Complex.I) -
      ∑ i ∈ Finset.range n, (↑((x:ℝ)^i) : ℂ) * c i‖ ≤ err n := by
    have h := expApprox n (↑(t * (x:ℝ)) * Complex.I) (by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg x.property.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) x.property.2).trans ht)
    convert! h using 3
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
    ring
  have hp : 0 ≤ err n := by unfold err; positivity
  constructor
  · refine ⟨fun i => (c i).re, (ContinuousMap.norm_le _ hp).mpr fun x => ?_⟩
    have h := (Complex.abs_re_le_norm _).trans (he x)
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.re_sum,
      Complex.re_ofReal_mul] at h
    simpa [co, poly, mon, Real.norm_eq_abs, mul_comm] using h
  · refine ⟨fun i => (c i).im, (ContinuousMap.norm_le _ hp).mpr fun x => ?_⟩
    have h := (Complex.abs_im_le_norm _).trans (he x)
    simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.im_sum,
      Complex.im_ofReal_mul] at h
    simpa [si, poly, mon, Real.norm_eq_abs, mul_comm] using h

theorem errBound (p : ℝ) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
    err n ^ 2 * (n:ℝ)^p ≤ D := by
  obtain ⟨m,hm⟩ := exists_nat_gt p
  refine ⟨4 * m.factorial, by positivity, fun n hn => ?_⟩
  have h : (n:ℝ)^p ≤ exp n * m.factorial := by
    calc
      _ ≤ (n:ℝ)^(m:ℝ) := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hm.le
      _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact
          (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) m)
  rw [err, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have he : exp n ≤ exp n ^ 2 := by nlinarith [Real.add_one_le_exp (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m.factorial)]

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

open Real
variable {a b v : ℝ}

theorem highW (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N → ∀ t : ℝ, N / 16 < |t| →
      (md ha hb hv).w t * N ^ (2*a+1) ≤ D * (md ha hb hv).w (t/N) := by
  let k := sqrt (2*a) / b
  let p := a + 1/2
  let B0 := 256 * k ^ 2 + 1
  have hk : 0 < k := by unfold k; positivity
  have hB : 0 < B0 := by unfold B0; positivity
  refine ⟨B0 ^ p, by positivity, ?_⟩
  intro N hN t ht
  have hn : 0 < N := by linarith
  have h1 : N ^ 2 * (k ^ 2 + (t/N) ^ 2) ≤ B0 * (k ^ 2 + t ^ 2) := by
    have ht' : N ^ 2 ≤ 256 * t ^ 2 := by
      nlinarith [sq_abs t, mul_nonneg hn.le (abs_nonneg t)]
    rw [mul_add, div_pow t N, mul_div_cancel₀ _ (pow_ne_zero 2 hn.ne')]
    unfold B0
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg k), sq_nonneg (k^2)]
  have h2 := rpow_le_rpow (by positivity) h1 (show 0 ≤ p by unfold p; positivity)
  rw [mul_rpow (by positivity) (by positivity), mul_rpow hB.le (by positivity),
    ← rpow_two N, ← rpow_mul hn.le, show 2*p = 2*a+1 by unfold p; ring] at h2
  let A := v / ∫ s, spectralWeight a b s
  change A * (k ^ 2 + t ^ 2) ^ (-p) * _ ≤ _ * (A * (k ^ 2 + (t/N) ^ 2) ^ (-p))
  rw [rpow_neg (by positivity), rpow_neg (by positivity), mul_assoc, mul_left_comm (B0 ^ p)]
  apply mul_le_mul_of_nonneg_left _ (div_pos hv (wz ha hb)).le
  rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact h2

theorem lowW (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) {N : ℝ} (hn : 1 ≤ N) (t : ℝ) :
    (md ha hb hv).w t ≤ (md ha hb hv).w (t/N) := by
  apply mul_le_mul_of_nonneg_left _ (div_pos hv (wz ha hb)).le
  apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  apply add_le_add_right
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (by nlinarith)

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

open Submodule

theorem project (n : ℕ) : ∃ m ≤ n, ∃ u : Fin m → H, Orthonormal ℝ u ∧
    ∀ a, rest u Finset.univ (J (poly n a)) = 0 := by
  classical
  let b (i : Fin n) := J (mon i)
  let V := Submodule.span ℝ (Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let m := Module.finrank ℝ V
  have hm : m ≤ n := by simpa [m,V,Set.finrank] using (finrank_range_le_card (R := ℝ) b)
  let e := stdOrthonormalBasis ℝ V
  let u (i : Fin m) : H := e i
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp e.orthonormal
  refine ⟨m,hm,u,hu,fun a => ?_⟩
  have hp : J (poly n a) ∈ V := by
    rw [poly, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_smul]
    exact V.smul_mem _ (Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩, rfl⟩)
  let y : V := ⟨_,hp⟩
  have h := congrArg (V.subtype : V →ₗ[ℝ] H) (e.sum_repr y)
  rw [map_sum] at h
  simp only [map_smul, OrthonormalBasis.repr_apply_apply] at h
  exact sub_eq_zero.mpr h.symm

variable {m : ℕ} {u : Fin m → H}

theorem rest_contract (hu : Orthonormal ℝ u) (x : H) :
    ‖rest u Finset.univ x‖ ≤ ‖x‖ := by
  have h := rest_id hu Finset.univ x
  have hl : 0 ≤ loss u Finset.univ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg x]

theorem rest_close (hu : Orthonormal ℝ u) {x y : H} (hy : rest u Finset.univ y = 0) :
    ‖rest u Finset.univ x‖ ≤ ‖x-y‖ := by
  have h : rest u Finset.univ (x-y) = rest u Finset.univ x - rest u Finset.univ y := by
    simp only [rest, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
    abel
  have hh := rest_contract hu (x-y)
  rwa [h,hy,sub_zero] at hh

theorem rest_bessel {d : Density} (S : System d.T) (s : Finset ℕ) (g : B)
    (u : Fin m → H) : ∑ i ∈ s, ⟪J g, rest u Finset.univ (S.e i)⟫ ^ 2 ≤
      ‖rest u Finset.univ (J g)‖ ^ 2 := by
  simp_rw [rest_inner]
  have h := S.onb.sum_inner_products_le (s := s) (rest u Finset.univ (J g))
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp_rw [real_inner_comm (rest u Finset.univ (J g))] at h
  exact h

theorem rest_poly (hu : Orthonormal ℝ u) {n : ℕ}
    (hp : ∀ a, rest u Finset.univ (J (poly n a)) = 0)
    {g : B} (hg : ∃ a, ‖g - poly n a‖ ≤ err n) :
    ‖rest u Finset.univ (J g)‖ ≤ err n := by
  obtain ⟨a,ha⟩ := hg
  refine (rest_close hu (hp a)).trans ?_
  rw [← map_sub]
  exact (Jbound _).trans ha

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

namespace System
variable {d : Density} (S : System d.T)

theorem minOne (i : ℕ) (f : H) :
    S.r i * ⟪S.e i, f⟫ ^ 2 ≤ ⟪f, d.T f⟫ := by
  have hq (g : H) : 0 ≤ ⟪g, d.T g⟫ := by
    by_cases h : g = 0
    · simp [h]
    · exact (d.strict h).le
  have h := hq (f - ⟪S.e i, f⟫ • S.e i)
  have he : ⟪S.e i, d.T f⟫ = ⟪d.T (S.e i), f⟫ := (d.symm _ _).symm
  simp only [map_sub, map_smul, S.eigen, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, he, real_inner_self_eq_norm_sq, S.onb.1] at h
  rw [real_inner_comm f] at h ⊢
  linarith

-- Removing an m-dimensional space costs at most 2m in the sum of the squared diagonal
-- coefficients. Use 3n eigenvectors so that at least n remain in the estimate.
theorem minTrace {m n : ℕ} (hm : m ≤ n) {u : Fin m → H} (hu : Orthonormal ℝ u) :
    (n:ℝ) * S.r (3*n) ≤
      ∑ i ∈ Finset.range (3*n), ⟪rest u Finset.univ (S.e i), d.T (rest u Finset.univ (S.e i))⟫ := by
  let s := Finset.range (3*n)
  let b (i : ℕ) := loss u Finset.univ (S.e i)
  have hb : ∑ i ∈ s, b i ≤ (n : ℝ) := by
    have h := loss_sum S.onb hu Finset.univ s
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (by exact_mod_cast hm)
  have hl : (n : ℝ) ≤ ∑ i ∈ s, (1 - 2 * b i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      show s.card = 3*n from Finset.card_range _]
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_right hl (S.pos (3*n)).le).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  refine le_trans ?_ (S.minOne i _)
  rw [rest_dot, S.onb.1, one_pow, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (show 1 - 2 * b i ≤ (1 - b i)^2 by
    nlinarith [sq_nonneg (b i)]) (S.pos _).le)
    (mul_le_mul_of_nonneg_right (S.anti (Finset.mem_range.mp hi).le) (sq_nonneg _))

end System
end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {a b v : ℝ}

-- Apply Bessel to the projected waves before integrating. At low frequencies use the Taylor
-- error. At high frequencies compare the density with its dilation.
theorem pwise (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (S : System (md ha hb hv).T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) (u : Fin m → H),
      Orthonormal ℝ u → (∀ z, rest u Finset.univ (J (poly n z)) = 0) →
      ∀ (s : Finset ℕ) (t : ℝ),
        (∑ i ∈ s, (md ha hb hv).power (rest u Finset.univ (S.e i)) t) * (n:ℝ)^(2*a+1) ≤
          C * (md ha hb hv).w (t/n) := by
  let d := md ha hb hv
  obtain ⟨D,hD,high⟩ := highW ha hb hv
  obtain ⟨L,hL,low⟩ := errBound (2*a+1)
  refine ⟨2*(D+L), by positivity, ?_⟩
  intro n hn m u hu hpoly s t
  let P := (n:ℝ)^(2*a+1)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ P := by unfold P; positivity
  have aux (g : B) (hg : ‖g‖ ≤ 1)
      (hf : |t| ≤ (n:ℝ)/16 → ∃ z, ‖g - poly n z‖ ≤ err n) :
      d.w t * (∑ i ∈ s, ⟪J g, rest u Finset.univ (S.e i)⟫ ^ 2) * P ≤
        (D+L) * d.w (t/n) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rest_bessel S s g u) (d.pos t).le) hp).trans ?_
    rcases le_or_gt |t| ((n:ℝ)/16) with ht|ht
    · have h := pow_le_pow_left₀ (norm_nonneg _) (rest_poly hu hpoly (hf ht)) 2
      rw [mul_assoc, mul_comm (D+L)]
      exact mul_le_mul (lowW ha hb hv hn' t)
        ((mul_le_mul_of_nonneg_right h hp).trans ((low n hn).trans
          (le_add_of_nonneg_left hD.le))) (mul_nonneg (sq_nonneg _) hp) (d.pos _).le
    · have hh : ‖rest u Finset.univ (J g)‖ ≤ 1 :=
        (rest_contract hu _).trans ((Jbound g).trans hg)
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (d.pos t).le
        (pow_le_one₀ (norm_nonneg _) hh)) hp).trans ?_
      exact (high _ hn' t ht).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) (d.pos _).le)
  have h1 := aux (co t) (cn t) (fun h => (approx n t h).1)
  have h2 := aux (si t) (sn t) (fun h => (approx n t h).2)
  simp only [Density.power, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_add (d.w t), add_mul, two_mul (D+L), add_mul]
  exact add_le_add h1 h2

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

variable {a b v : ℝ}

theorem upperStep (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (S : System (md ha hb hv).T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → S.r (3*n) * (n:ℝ)^(2*a+1) ≤ C := by
  let d := md ha hb hv
  obtain ⟨C,hC,h⟩ := pwise ha hb hv S
  refine ⟨C * d.mass, mul_pos hC d.masspos, ?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨m,hm,u,hu,hp⟩ := project n
  let s := Finset.range (3*n)
  let f (i : ℕ) := rest u Finset.univ (S.e i)
  let P := (n:ℝ)^(2*a+1)
  have hi (i : ℕ) (_ : i ∈ s) := d.power_int (f i)
  have hj := (integrable_finsetSum s hi).mul_const P
  have hk := ((integrable_comp_div_iff d.w hn'.ne').mpr d.int).const_mul C
  have hq := integral_mono hj hk (h n hn m u hu hp s)
  rw [integral_mul_const, integral_finsetSum s hi, integral_const_mul,
    Measure.integral_comp_div, abs_of_pos hn', smul_eq_mul] at hq
  have hl : (n:ℝ) * S.r (3*n) ≤ ∑ i ∈ s, ∫ t, d.power (f i) t := by
    simp_rw [← d.form]
    exact S.minTrace hm hu
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc, mul_left_comm (n:ℝ) C]
  exact (mul_le_mul_of_nonneg_right hl (show 0 ≤ P by unfold P; positivity)).trans hq

theorem upper (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (S : System (md ha hb hv).T) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, S.r j * ((j:ℝ)+1)^(2*a+1) ≤ C := by
  obtain ⟨D,hD,h⟩ := upperStep ha hb hv S
  let p := 2*a+1
  have hp : 0 < p := by unfold p; positivity
  have hs := S.pos 0
  refine ⟨(S.r 0+D) * 6^p, by positivity, ?_⟩
  intro j
  by_cases hj : j < 3
  · have hj' : (j:ℝ)+1 ≤ 6 := by exact_mod_cast (show j+1 ≤ 6 by omega)
    exact mul_le_mul ((S.anti (Nat.zero_le j)).trans (le_add_of_nonneg_right hD.le))
      (Real.rpow_le_rpow (by positivity) hj' hp.le) (by positivity) (by positivity)
  · let n := j / 3
    have hn : 1 ≤ n := by unfold n; omega
    have hk : (j:ℝ)+1 ≤ n * (6:ℝ) := by
      exact_mod_cast (show j+1 ≤ n * 6 by unfold n; omega)
    refine (mul_le_mul (S.anti (show 3*n ≤ j by unfold n; omega))
      (Real.rpow_le_rpow (by positivity) hk hp.le) (by positivity) (S.pos _).le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h n hn).trans (le_add_of_nonneg_left hs.le))
      (by positivity)

end MatInt
end

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_404113
noncomputable section
namespace MatInt

theorem equation {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (S : System (md ha hb hv).T) (j : ℕ) (x : ℝ) (hx : x ∈ interval) :
    (∫ y in interval, matern a b v x y * extI (S.v j) y) =
      S.r j * extI (S.v j) x := by
  let d := md ha hb hv
  let z : U := ⟨x,hx⟩
  calc
    _ = ⟪J (d.K z), J (S.v j)⟫ := by
      rw [Jinner]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc
        (a := (0:ℝ)) (b := 1))] with y hy
      have h : extI (d.K z) y = matern a b v x y :=
        (ext_val _ (⟨y,hy⟩ : U)).trans (mdK ha hb hv z ⟨y,hy⟩)
      simp only [h]
    _ = _ := by
      rw [S.jv, real_inner_comm, ← d.eval, S.av, ContinuousMap.smul_apply, smul_eq_mul]
      exact congrArg (S.r j * ·) (ext_val _ z).symm

theorem total {d : Density} (S : System d.T) (f : ℝ → ℝ) (hf : MemLp f 2 μ)
    (h : ∀ j, (∫ x in interval, f x * extI (S.v j) x) = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  have he : hf.toLp f = 0 := by
    apply S.complete (fun _ h0 => d.strict h0)
    intro i
    rw [← S.jv i, L2.inner_def, ← h i]
    apply integral_congr_ae
    filter_upwards [Jae (S.v i), hf.coeFn_toLp] with x hx hy
    simp [hx,hy]
  have h0 := hf.coeFn_toLp.symm
  rw [he] at h0
  exact h0.trans (Lp.coeFn_zero _ _ _)

end MatInt
open MatInt

theorem OMA.solution : type_of% @OMA.S_mo_404113.main := by
  intro a b v ha hb hv
  let d := md ha hb hv
  obtain ⟨S⟩ := greedy d.compact d.symm (fun _ h => d.strict h) many
  obtain ⟨c,hc,hl⟩ := lower ha hb hv S
  obtain ⟨C,hC,hu⟩ := upper ha hb hv S
  refine ⟨S.r,fun j => extI (S.v j),c,C,hc,hC,S.anti,fun j => ⟨hl j,hu j⟩,
    fun j => (ext_cont _).continuousOn,?_,equation ha hb hv S,?_,total S⟩
  · intro j k
    rw [← Jinner, S.jv, S.jv, orthonormal_iff_ite.mp S.onb]
  · intro x hx y hy
    let z : U := ⟨x,hx⟩
    let w : U := ⟨y,hy⟩
    have h := S.mercer z w
    rw [mdK ha hb hv] at h
    change HasSum (fun i => S.r i * extI (S.v i) z * extI (S.v i) w) _
    simp_rw [ext_val]
    exact h
end
