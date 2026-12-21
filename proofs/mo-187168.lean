import OMAStatements.S_mo_187168
import Mathlib

-- Credit: @DanielZagaynov (#117414), original Lean proof. Statement by @huddster2000.
-- Source: https://mathoverflow.net/questions/187168
-- Related construction for a real Arens algebra in K. Schmüdgen,
-- https://arxiv.org/abs/1712.06360, Example 7.

open MeasureTheory

noncomputable section

namespace OMA

abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

-- On a finite measure space the integer exponents suffice for the Arens
-- algebra. Hölder with exponents 2n and 2n gives closure under products.
def Bset : Set (ℝ → ℂ) := {f | ∀ n : ℕ, MemLp f n μ}

lemma Bset_mul {f g : ℝ → ℂ} (hf : f ∈ Bset) (hg : g ∈ Bset) : f * g ∈ Bset := by
  intro n
  have : ENNReal.HolderTriple (↑(2 * n : ℕ)) (↑(2 * n : ℕ)) (↑n) := by
    constructor
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact (hg (2 * n)).mul (hf (2 * n))

def B : StarSubalgebra ℂ (ℝ → ℂ) where
  carrier := Bset
  mul_mem' := Bset_mul
  one_mem' := fun _ => memLp_const 1
  add_mem' := fun hf hg n => (hf n).add (hg n)
  zero_mem' := fun _ => memLp_const 0
  algebraMap_mem' c := fun _ => memLp_const c
  star_mem' := fun hf n => (hf n).star

def I : Ideal B where
  carrier := {f | (f : ℝ → ℂ) =ᵐ[μ] 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha, hb] with ω h1 h2
    simp [h1, h2]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Filter.Eventually.of_forall (fun ω => by simp)
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx] with ω h1
    simp [h1]

abbrev A := B ⧸ I

lemma hIstar : I ≤ I.comap (starRingEnd B) := by
  intro x hx
  simp only [Ideal.mem_comap]
  change ((starRingEnd B x : B) : ℝ → ℂ) =ᵐ[μ] 0
  have hx' : (x : ℝ → ℂ) =ᵐ[μ] 0 := hx
  filter_upwards [hx'] with ω h1
  simp [starRingEnd_apply, h1]

instance : Star A := ⟨Ideal.quotientMap I (starRingEnd B) hIstar⟩

lemma star_mk (b : B) : star (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I (star b) := by
  change Ideal.quotientMap I (starRingEnd B) hIstar (Ideal.Quotient.mk I b) = _
  rw [Ideal.quotientMap_mk]; rfl

instance : StarRing A where
  star_involutive a := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [star_mk, star_mk, star_star]
  star_mul a c := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, star_mk, star_mk, star_mk, star_mul, map_mul]
  star_add a c := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_add, star_mk, star_mk, star_mk, star_add, map_add]

instance : StarModule ℂ A where
  star_smul r a := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, star_mk, star_mk,
      star_smul, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul]


lemma intB (b : B) : Integrable (b : ℝ → ℂ) μ := by
  exact memLp_one_iff_integrable.mp (by simpa using b.2 1)

def τ (a : A) : ℂ :=
  Quotient.liftOn' a (fun b : B => ∫ ω, (b : ℝ → ℂ) ω ∂μ) (by
    intro x y hxy
    have h : x - y ∈ I := (Submodule.quotientRel_def I).mp hxy
    have h' : ((x - y : B) : ℝ → ℂ) =ᵐ[μ] 0 := h
    apply integral_congr_ae
    filter_upwards [h'] with ω h1
    have h2 : (x : ℝ → ℂ) ω - (y : ℝ → ℂ) ω = 0 := h1
    exact sub_eq_zero.mp h2)

lemma τ_mk (b : B) : τ (Ideal.Quotient.mk I b) = ∫ ω, (b : ℝ → ℂ) ω ∂μ := rfl

lemma τ_add (a c : A) : τ (a + c) = τ a + τ c := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_add, τ_mk, τ_mk, τ_mk]
  exact integral_add (intB b) (intB d)

lemma τ_smul (r : ℂ) (a : A) : τ (r • a) = r * τ a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, τ_mk, τ_mk]
  exact integral_const_mul r _

lemma inner_mk (b c : B) : τ (star (Ideal.Quotient.mk I b) * Ideal.Quotient.mk I c)
    = ∫ ω, (starRingEnd ℂ) ((b : ℝ → ℂ) ω) * (c : ℝ → ℂ) ω ∂μ := by
  rw [star_mk, ← map_mul, τ_mk]; rfl

abbrev coreA : InnerProductSpace.Core ℂ A where
  inner x y := τ (star x * y)
  conj_inner_symm x y := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [inner_mk, inner_mk, ← integral_conj]
    congr 1; funext ω
    simp [mul_comm]
  re_inner_nonneg x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [inner_mk]
    have hint : Integrable (fun ω => (starRingEnd ℂ) ((b : ℝ → ℂ) ω) * (b : ℝ → ℂ) ω) μ :=
      intB (star b * b)
    rw [← integral_re hint]
    apply integral_nonneg
    intro ω
    simp only [RCLike.conj_mul]
    norm_cast
    positivity
  add_left x y z := by
    change τ (star (x + y) * z) = τ (star x * z) + τ (star y * z)
    rw [star_add, add_mul, τ_add]
  smul_left x y r := by
    change τ (star (r • x) * y) = (starRingEnd ℂ) r * τ (star x * y)
    rw [star_smul, smul_mul_assoc, τ_smul]; rfl
  definite x hx := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change τ (star (Ideal.Quotient.mk I b) * Ideal.Quotient.mk I b) = 0 at hx
    rw [inner_mk] at hx
    simp only [RCLike.conj_mul, ← RCLike.ofReal_pow] at hx
    rw [integral_ofReal, RCLike.ofReal_eq_zero] at hx
    have hint : Integrable (fun ω => ‖(b : ℝ → ℂ) ω‖ ^ 2) μ := (b.2 2).integrable_norm_pow'
    rw [integral_eq_zero_iff_of_nonneg (fun ω => by positivity) hint] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change (b : ℝ → ℂ) =ᵐ[μ] 0
    filter_upwards [hx] with ω h1
    simpa using h1

lemma one_ne_zero_A : (1 : A) ≠ 0 := by
  intro h
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h
  have h' : ((1 : B) : ℝ → ℂ) =ᵐ[μ] 0 := h
  have h2 : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h'] with ω h1
    simp at h1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  have h3 : μ (Set.Icc 0 1) = 1 := by simp [μ, Real.volume_Icc]
  rw [h2] at h3; simp at h3

-- The only singularity is at zero, where every logarithmic power is
-- dominated by x^(-1/2) on a sufficiently short right-hand interval.
lemma log_power (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |Real.log x| ^ n) volume a b := by
  apply intervalIntegrable_of_even (fun x => by simp [Real.log_neg_eq_log])
  intro x hx
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (by norm_num : (-1 / 2 : ℝ) < 0)).bound zero_lt_one
  obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < δ at hδ
  apply IntervalIntegrable.trans (b := δ)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr
      (by norm_num : (-1 : ℝ) < -1 / 2)
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hb : ‖|Real.log y| ^ (n : ℝ)‖ ≤ 1 * ‖y ^ (-1 / 2 : ℝ)‖ := hbound hy
    rwa [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)] at hb
  · apply ContinuousOn.intervalIntegrable
    have hlog : ContinuousOn Real.log (Set.uIcc δ x) :=
      Real.continuousOn_log.mono (by simpa using Set.notMem_uIcc_of_lt hδ hx)
    exact hlog.abs.pow n

lemma log_mem (t : ℝ) : (fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ)) ∈ Bset := by
  intro n
  have hf : AEStronglyMeasurable (fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ)) μ := by
    exact Measurable.aestronglyMeasurable (by fun_prop)
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    exact hf
  rw [← integrable_norm_rpow_iff hf (by exact_mod_cast hn) (by simp)]
  have hi := (log_power n (0 - t) (1 - t)).comp_sub_right t
  rw [sub_add_cancel, sub_add_cancel, intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hi
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg, Real.log_abs,
    ENNReal.toReal_natCast, Real.rpow_natCast] using! hi

lemma x_mem : (fun ω : ℝ => (ω : ℂ)) ∈ Bset := by
  intro n
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2

-- A measurable reciprocal bounded by one belongs to every finite Lᵖ.
lemma inv_mem (b : B) (hb : ∀ᵐ ω ∂μ, 1 ≤ ‖(b : ℝ → ℂ) ω‖) :
    ∃ c : B, Ideal.Quotient.mk I b * Ideal.Quotient.mk I c = 1 := by
  have hc : (b : ℝ → ℂ)⁻¹ ∈ Bset := by
    intro n
    refine MemLp.of_bound (b.2 1).1.inv₀ 1 ?_
    filter_upwards [hb] with ω hω
    rw [Pi.inv_apply, norm_inv]
    exact inv_le_one_of_one_le₀ hω
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
  change (fun ω => (b : ℝ → ℂ) ω * ((b : ℝ → ℂ) ω)⁻¹ - 1) =ᵐ[μ] 0
  filter_upwards [hb] with ω hω
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hω)
  simp [hn]

theorem noChar (φ : A →⋆ₙₐ[ℂ] ℂ) (hφ : φ ≠ 0) : False := by
  have h1 : φ 1 = 1 := by
    have hidem : φ 1 * φ 1 = φ 1 := by rw [← map_mul, one_mul]
    have h0 : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, hidem, mul_one, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso; apply hφ
      ext a
      rw [← mul_one a, map_mul, h, mul_zero]; rfl
    · exact sub_eq_zero.mp h
  let xB : B := ⟨fun ω : ℝ => (ω : ℂ), x_mem⟩
  have hxstar : star xB = xB := by
    apply Subtype.ext; funext ω
    show (starRingEnd ℂ) (ω : ℂ) = (ω : ℂ)
    simp
  have hxr : (starRingEnd ℂ) (φ (Ideal.Quotient.mk I xB)) = φ (Ideal.Quotient.mk I xB) := by
    show star (φ (Ideal.Quotient.mk I xB)) = _
    rw [← map_star φ, star_mk, hxstar]
  set t := (φ (Ideal.Quotient.mk I xB)).re with ht
  have hxt : φ (Ideal.Quotient.mk I xB) = (t : ℂ) := by
    rw [ht]; exact (Complex.conj_eq_iff_re.mp hxr).symm
  let gB : B := ⟨fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ), log_mem t⟩
  -- Both g - z and x - t vanish under the character. Their combination
  -- below is nevertheless invertible. Indeed, writing u = C |ω - t|,
  -- its real part is 1 + u² - log u, which is at least one off t.
  let z := φ (Ideal.Quotient.mk I gB)
  let C := Real.exp (z.re + 1)
  let FB : B := gB - z • 1 + ((C ^ 2 : ℝ) : ℂ) •
    ((xB - (t : ℂ) • 1) * (xB - (t : ℂ) • 1))
  have hbound : ∀ᵐ ω ∂μ, 1 ≤ ‖(FB : ℝ → ℂ) ω‖ := by
    apply ae_restrict_of_ae
    filter_upwards [(Set.countable_singleton t).ae_notMem (μ := volume)] with ω hω
    have hp : 0 < |ω - t| := abs_pos.mpr (sub_ne_zero.mpr hω)
    have hC : 0 < C := Real.exp_pos _
    have hl := Real.log_le_sub_one_of_pos (mul_pos hC hp)
    rw [Real.log_mul hC.ne' hp.ne', show Real.log C = z.re + 1 from Real.log_exp _] at hl
    refine le_trans ?_ (Complex.re_le_norm _)
    change 1 ≤ (((-Real.log |ω - t| : ℝ) : ℂ) - z * 1 + ((C ^ 2 : ℝ) : ℂ) *
      (((ω : ℂ) - (t : ℂ) * 1) * ((ω : ℂ) - (t : ℂ) * 1))).re
    rw [mul_one, mul_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      ← sq (ω - t), ← sq_abs (ω - t)]
    nlinarith only [hl, sq_nonneg (C * |ω - t| - 1 / 2)]
  have hphi : φ (Ideal.Quotient.mk I FB) = 0 := by
    simp only [FB, map_add, map_sub]
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ]
    simp only [map_smul, map_sub, map_one, map_mul]
    rw [Ideal.Quotient.mkₐ_eq_mk]
    simp only [h1, hxt]
    simp [z]
  obtain ⟨c, hc⟩ := inv_mem FB hbound
  have h := congrArg φ hc
  rw [map_mul, hphi, zero_mul, h1] at h
  exact zero_ne_one h

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187168.main) := by
  intro h
  let i1 : NormedAddCommGroup OMA.A := @InnerProductSpace.Core.toNormedAddCommGroup ℂ OMA.A _ _ _ OMA.coreA
  let i2 : InnerProductSpace ℂ OMA.A := InnerProductSpace.ofCore OMA.coreA.toCore
  have hπ : ((Algebra.lmul ℂ OMA.A).toNonUnitalAlgHom : OMA.A →ₙₐ[ℂ] Module.End ℂ OMA.A) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p 1 1) h0
    change (1 : OMA.A) * 1 = 0 at this
    rw [one_mul] at this
    exact OMA.one_ne_zero_A this
  obtain ⟨φ, hφ⟩ := h OMA.A OMA.A (Algebra.lmul ℂ OMA.A).toNonUnitalAlgHom hπ (by
    intro a v w
    change OMA.τ (star (a * v) * w) = OMA.τ (star v * (star a * w))
    rw [star_mul, mul_assoc])
  exact OMA.noChar φ hφ
