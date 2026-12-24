import OMAStatements.S_mo_37345
import Mathlib

open CategoryTheory Opposite TopologicalSpace Filter Topology

namespace OMA_H_S

noncomputable def iv (z : ℂ) : OnePoint ℂ := if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)

noncomputable def inv' : OnePoint ℂ → OnePoint ℂ
  | OnePoint.some z => iv z
  | OnePoint.infty => ((0:ℂ) : OnePoint ℂ)

lemma coc : Tendsto (fun z : ℂ => (z : OnePoint ℂ)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
  rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty

lemma iv_cont : Continuous iv := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : iv 0 = OnePoint.infty := by simp [iv]
    rw [ContinuousAt, h0, ← nhdsNE_sup_pure, tendsto_sup]
    constructor
    · have : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        refine coc.comp ?_
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      simp [iv, hw']
    · rw [tendsto_pure_left]
      intro s hs
      rw [h0]; exact mem_of_mem_nhds hs
  · have : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
    refine this.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [iv, hw]

lemma inv'_cont : Continuous inv' := by
  rw [continuous_iff_continuousAt]; intro w
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 ((0:ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto _).comp tendsto_inv₀_cobounded
    refine this.congr' ?_
    have : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
      (Bornology.le_cofinite ℂ) (Set.finite_singleton (0:ℂ)).compl_mem_cofinite
    filter_upwards [this] with z hz
    simp [inv', iv, hz]
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact iv_cont.continuousAt

lemma inv'_inv' (w : OnePoint ℂ) : inv' (inv' w) = w := by
  induction w using OnePoint.rec with
  | infty => simp [inv', iv]
  | coe z =>
    by_cases hz : z = 0
    · simp [inv', iv, hz]
    · simp [inv', iv, hz]

noncomputable def invH : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := inv'
  invFun := inv'
  left_inv := inv'_inv'
  right_inv := inv'_inv'
  continuous_toFun := inv'_cont
  continuous_invFun := inv'_cont

lemma argx (x θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ < Real.pi) : (Complex.exp (x + θ * Complex.I)).arg = θ := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2]
  constructor
  · exact h1
  · linarith

noncomputable def slit : ℂ ≃ₜ {w : ℂ // w ∈ Complex.slitPlane} where
  toFun z := ⟨Complex.exp (z.re + (2 * Real.arctan z.im : ℝ) * Complex.I), by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    have h1 := Real.arctan_lt_pi_div_two z.im
    have h2 := Real.neg_pi_div_two_lt_arctan z.im
    rw [argx _ _ (by linarith) (by linarith)]
    exact (by linarith : 2 * Real.arctan z.im < Real.pi).ne⟩
  invFun w := (Real.log ‖w.1‖ : ℂ) + (Real.tan (w.1.arg / 2) : ℝ) * Complex.I
  left_inv z := by
    have h1 := Real.arctan_lt_pi_div_two z.im
    have h2 := Real.neg_pi_div_two_lt_arctan z.im
    have ha : (Complex.exp (z.re + (2 * Real.arctan z.im : ℝ) * Complex.I)).arg = 2 * Real.arctan z.im := by
      exact argx _ _ (by linarith) (by linarith)
    have hn : ‖Complex.exp (z.re + (2 * Real.arctan z.im : ℝ) * Complex.I)‖ = Real.exp z.re := by
      rw [Complex.norm_exp]; simp [-Complex.ofReal_arctan]
    simp only [ha, hn, Real.log_exp]
    rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.tan_arctan, Complex.re_add_im]
  right_inv w := by
    apply Subtype.ext
    have hw := Complex.mem_slitPlane_iff_arg.1 w.2
    have h1 : w.1.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hw.1
    have h2 := Complex.neg_pi_lt_arg w.1
    have hre : ((Real.log ‖w.1‖ : ℂ) + (Real.tan (w.1.arg / 2) : ℝ) * Complex.I).re = Real.log ‖w.1‖ := by
      simp [-Complex.ofReal_tan, -Complex.ofReal_log]
    have him : ((Real.log ‖w.1‖ : ℂ) + (Real.tan (w.1.arg / 2) : ℝ) * Complex.I).im = Real.tan (w.1.arg / 2) := by
      simp [-Complex.ofReal_tan, -Complex.ofReal_log]
    simp only [hre, him]
    rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ (two_ne_zero),
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw.2),
      Complex.norm_mul_exp_arg_mul_I]
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    have ha : Continuous fun w : {w : ℂ // w ∈ Complex.slitPlane} => w.1.arg :=
      continuous_iff_continuousAt.2 fun w =>
        (Complex.continuousAt_arg w.2).comp continuous_subtype_val.continuousAt
    have ht : Continuous fun w : {w : ℂ // w ∈ Complex.slitPlane} => Real.tan (w.1.arg / 2) := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      have hw := Complex.mem_slitPlane_iff_arg.1 w.2
      have h1 : w.1.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hw.1
      have h2 := Complex.neg_pi_lt_arg w.1
      refine ContinuousAt.comp (g := Real.tan) ?_ (ha.continuousAt.div_const 2)
      exact Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hl : Continuous fun w : {w : ℂ // w ∈ Complex.slitPlane} => Real.log ‖w.1‖ :=
      Continuous.log (by fun_prop) fun w => (norm_pos_iff.2 (Complex.slitPlane_ne_zero w.2)).ne'
    exact (Complex.continuous_ofReal.comp hl).add ((Complex.continuous_ofReal.comp ht).mul continuous_const)

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_37345.main := by
  intro X f π ball
  have hsec : ∀ ε : ℝ, 0 < ε → ∃ σ : C(OnePoint ℂ, X), (∀ w, f (σ w) ∈ ball ε) ∧ (∀ w, π (σ w) = w) := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε := ⟨ε/2, by linarith, by linarith⟩
    let a : ℂ → ℂ := fun z => (δ:ℂ) * (starRingEnd ℂ) z / (1 + (‖z‖:ℂ)^2)
    let b : ℂ → ℂ := fun z => (δ:ℂ) * (‖z‖:ℂ)^2 / (1 + (‖z‖:ℂ)^2)
    have hne : ∀ z : ℂ, (1 + (‖z‖:ℂ)^2) ≠ 0 := by
      intro z h
      have : (1 + ‖z‖^2 : ℝ) = 0 := by exact_mod_cast h
      nlinarith [sq_nonneg ‖z‖]
    let g : OnePoint ℂ → ℂ × ℂ := fun w => OnePoint.rec (0, (δ:ℂ)) (fun z => (a z, b z)) w
    have hg : Continuous g := by
      rw [continuous_iff_continuousAt]; intro w
      induction w using OnePoint.rec with
      | coe z =>
        rw [OnePoint.continuousAt_coe]
        have : Continuous fun z => (a z, b z) := by
          refine Continuous.prodMk (Continuous.div ?_ ?_ hne) (Continuous.div ?_ ?_ hne)
          · exact continuous_const.mul Complex.continuous_conj
          all_goals fun_prop
        exact this.continuousAt
      | infty =>
        rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
        change Tendsto (fun z => (a z, b z)) (cocompact ℂ) (𝓝 (0, (δ:ℂ)))
        have hr : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
        have h1 : Tendsto (fun z : ℂ => δ / ‖z‖) (cocompact ℂ) (𝓝 0) := hr.const_div_atTop δ
        have h2 : Tendsto (fun z : ℂ => δ / (1 + ‖z‖^2)) (cocompact ℂ) (𝓝 0) :=
          (tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp hr)).const_div_atTop δ
        refine Tendsto.prodMk_nhds ?_ ?_
        · refine squeeze_zero_norm' ?_ h1
          have : ∀ᶠ z : ℂ in cocompact ℂ, 0 < ‖z‖ := hr.eventually_gt_atTop 0
          filter_upwards [this] with z hz
          have e : ‖a z‖ = δ * ‖z‖ / (1 + ‖z‖^2) := by
            have : (1 + (‖z‖:ℂ)^2) = ((1 + ‖z‖^2 : ℝ) : ℂ) := by push_cast; ring
            simp only [a, this, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
            rw [abs_of_pos hδ, abs_of_pos (by positivity : (0:ℝ) < 1 + ‖z‖^2)]
          rw [e, div_le_div_iff₀ (by positivity) hz]
          nlinarith
        · have : Tendsto (fun z : ℂ => ((δ - δ / (1 + ‖z‖^2) : ℝ) : ℂ)) (cocompact ℂ) (𝓝 (δ:ℂ)) := by
            have := (Complex.continuous_ofReal.tendsto _).comp (h2.const_sub δ)
            simpa [Function.comp_def] using this
          refine this.congr fun z => ?_
          have := hne z
          simp only [b]; push_cast; field_simp; ring
    have hmem : ∀ w : OnePoint ℂ, (match w with | some z => (g w).2 = (g w).1 * z | none => (g w).1 = 0 ∧ (g w).2 ≠ 0) := by
      intro w
      induction w using OnePoint.rec with
      | infty => exact ⟨rfl, show (δ:ℂ) ≠ 0 by exact_mod_cast hδ.ne'⟩
      | coe z =>
        change b z = a z * z
        simp only [a, b]
        rw [div_mul_eq_mul_div, mul_assoc, Complex.conj_mul']
    refine ⟨⟨fun w => ⟨(g w, w), hmem w⟩, (hg.prodMk continuous_id).subtype_mk _⟩, ?_, fun w => rfl⟩
    intro w
    change ‖(g w).1‖^2 + ‖(g w).2‖^2 < ε^2
    have hd : δ^2 < ε^2 := by nlinarith
    induction w using OnePoint.rec with
    | infty =>
      change ‖(0:ℂ)‖^2 + ‖(δ:ℂ)‖^2 < ε^2
      simpa [abs_of_pos hδ] using hd
    | coe z =>
      change ‖a z‖^2 + ‖b z‖^2 < ε^2
      have : (1 + (‖z‖:ℂ)^2) = ((1 + ‖z‖^2 : ℝ) : ℂ) := by push_cast; ring
      have hp : (0:ℝ) < 1 + ‖z‖^2 := by positivity
      simp only [a, b, this, norm_div, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hδ, abs_of_pos hp, abs_norm]
      refine lt_of_le_of_lt ?_ hd
      rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z‖), sq_nonneg δ]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, hsec, ?_⟩
  · intro y
    by_cases h1 : y.1 = 0
    · by_cases h2 : y.2 = 0
      · exact ⟨⟨(y, ((0:ℂ) : OnePoint ℂ)), show y.2 = y.1 * 0 by simp [h2]⟩, rfl⟩
      · exact ⟨⟨(y, OnePoint.infty), ⟨h1, h2⟩⟩, rfl⟩
    · exact ⟨⟨(y, ((y.2 / y.1 : ℂ) : OnePoint ℂ)), show y.2 = y.1 * (y.2 / y.1) by field_simp⟩, rfl⟩
  · let o : X := ⟨((0,0), ((0:ℂ) : OnePoint ℂ)), show (0:ℂ) = 0 * 0 by simp⟩
    have chart : ∀ (x z : ℂ), Joined (⟨((x, x*z), (z : OnePoint ℂ)), rfl⟩ : X) o := by
      intro x z
      have j1 : Joined (⟨((x, x*z), (z : OnePoint ℂ)), rfl⟩ : X) ⟨((0,0), (z:OnePoint ℂ)), show (0:ℂ) = 0 * z by simp⟩ := by
        refine ⟨⟨⟨fun t => ⟨(((1 - (t:ℝ) : ℝ) * x, (1 - (t:ℝ) : ℝ) * x * z), (z:OnePoint ℂ)), rfl⟩, ?_⟩, ?_, ?_⟩⟩
        · apply Continuous.subtype_mk; fun_prop
        · apply Subtype.ext; simp
        · apply Subtype.ext; simp
      have j2 : Joined (⟨((0,0), (z:OnePoint ℂ)), show (0:ℂ) = 0 * z by simp⟩ : X) o := by
        refine ⟨⟨⟨fun t => ⟨((0,0), ((((1 - (t:ℝ) : ℝ) : ℂ) * z : ℂ) : OnePoint ℂ)), show (0:ℂ) = 0 * _ by simp⟩, ?_⟩, ?_, ?_⟩⟩
        · apply Continuous.subtype_mk
          refine continuous_const.prodMk (OnePoint.continuous_coe.comp ?_)
          fun_prop
        · apply Subtype.ext; simp
        · apply Subtype.ext; simp [o]
      exact j1.trans j2
    have all : ∀ p : X, Joined p o := by
      rintro ⟨⟨⟨x, y⟩, w⟩, h⟩
      induction w using OnePoint.rec with
      | coe z =>
        have h' : y = x * z := h
        subst h'
        exact chart x z
      | infty =>
        have h' : x = 0 ∧ y ≠ 0 := h
        obtain ⟨rfl, hy⟩ := h'
        have m : ∀ t : ℂ, (match iv t with | some z => y = t * y * z | none => t * y = 0 ∧ y ≠ 0) := by
          intro t
          by_cases ht : t = 0
          · have : iv t = OnePoint.infty := by simp [iv, ht]
            rw [this]; exact ⟨by simp [ht], hy⟩
          · have : iv t = ((t⁻¹ : ℂ) : OnePoint ℂ) := by simp [iv, ht]
            rw [this]; change y = t * y * t⁻¹
            field_simp
        have j : Joined (⟨((0, y), OnePoint.infty), h⟩ : X) ⟨((1*y, y), iv 1), m 1⟩ := by
          refine ⟨⟨⟨fun t => ⟨((((t:ℝ):ℂ) * y, y), iv ((t:ℝ):ℂ)), m _⟩, ?_⟩, ?_, ?_⟩⟩
          · apply Continuous.subtype_mk
            refine Continuous.prodMk (by fun_prop) (iv_cont.comp (by fun_prop))
          · apply Subtype.ext; simp [iv]
          · apply Subtype.ext; simp
        refine j.trans ?_
        have e : (⟨((1*y, y), iv 1), m 1⟩ : X) = ⟨((y, y*1), ((1:ℂ) : OnePoint ℂ)), rfl⟩ := by
          apply Subtype.ext; simp [iv]
        rw [e]; exact chart y 1
    exact ⟨⟨o⟩, fun p q => (all p).trans (all q).symm⟩
  · intro y
    by_cases hy : y = 0
    · subst hy
      let g : ℂ → f ⁻¹' {(0 : ℂ × ℂ)} := fun z => ⟨⟨((0,0), (z:OnePoint ℂ)), show (0:ℂ) = 0 * z by simp⟩, rfl⟩
      have gc : Continuous g := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.prodMk OnePoint.continuous_coe
      have ge : IsEmbedding g :=
        IsEmbedding.of_comp gc (π.continuous.comp continuous_subtype_val) OnePoint.isOpenEmbedding_coe.isEmbedding
      have gs : Function.Surjective g := by
        rintro ⟨⟨⟨⟨x, y⟩, w⟩, h⟩, hf⟩
        have hf' : (x, y) = (0 : ℂ × ℂ) := hf
        obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 hf'
        induction w using OnePoint.rec with
        | infty => exact absurd rfl h.2
        | coe z => exact ⟨z, rfl⟩
      exact (ge.toHomeomorphOfSurjective gs).symm.contractibleSpace
    · have hs : Subsingleton (f ⁻¹' {y}) := by
        constructor
        rintro ⟨⟨⟨p, w⟩, h⟩, hp⟩ ⟨⟨⟨q, v⟩, h'⟩, hq⟩
        have hp' : p = y := hp
        have hq' : q = y := hq
        subst p q
        have : w = v := by
          induction w using OnePoint.rec with
          | infty =>
            induction v using OnePoint.rec with
            | infty => rfl
            | coe z =>
              have a : y.1 = 0 ∧ y.2 ≠ 0 := h
              have b : y.2 = y.1 * z := h'
              exact absurd (by rw [b, a.1, zero_mul]) a.2
          | coe z =>
            have a : y.2 = y.1 * z := h
            induction v using OnePoint.rec with
            | infty =>
              have b : y.1 = 0 ∧ y.2 ≠ 0 := h'
              exact absurd (by rw [a, b.1, zero_mul]) b.2
            | coe u =>
              have b : y.2 = y.1 * u := h'
              have h1 : y.1 ≠ 0 := by
                intro h1
                exact hy (Prod.ext h1 (by simp [a, h1]))
              rw [mul_left_cancel₀ h1 (a.symm.trans b)]
        subst this; rfl
      have ne : Nonempty (f ⁻¹' {y}) := by
        by_cases h1 : y.1 = 0
        · have h2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext h1 h2)
          exact ⟨⟨⟨(y, OnePoint.infty), ⟨h1, h2⟩⟩, rfl⟩⟩
        · exact ⟨⟨⟨(y, ((y.2 / y.1 : ℂ) : OnePoint ℂ)), show y.2 = y.1 * (y.2 / y.1) by field_simp⟩, rfl⟩⟩
      obtain ⟨p⟩ := ne
      have : Unique (f ⁻¹' {y}) := uniqueOfSubsingleton p
      infer_instance
  · intro hp
    let s : ℕ → ℂ := fun n => 1 / ((n:ℂ) + 1)
    have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs' : Tendsto (fun n => ((0:ℂ), s n)) atTop (𝓝 (0,0)) := tendsto_const_nhds.prodMk_nhds hs
    have hK := hs'.isCompact_insert_range
    have hC := (hp.isCompact_preimage hK).image continuous_subtype_val
    have hmem : ∀ n, (((0:ℂ), s n), (OnePoint.infty : OnePoint ℂ)) ∈ Subtype.val '' (f ⁻¹' insert (0,0) (Set.range fun n => ((0:ℂ), s n))) := by
      intro n
      have : s n ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero n)
      exact ⟨⟨(((0:ℂ), s n), OnePoint.infty), ⟨rfl, this⟩⟩, Or.inr ⟨n, rfl⟩, rfl⟩
    have hl := hC.isClosed.mem_of_tendsto (hs'.prodMk_nhds (tendsto_const_nhds (x := (OnePoint.infty : OnePoint ℂ)))) (Eventually.of_forall hmem)
    obtain ⟨⟨q, hq⟩, _, e⟩ := hl
    subst e
    exact hq.2 rfl
  · intro A _ _ H h0 nat h1 mv
    have Hid : ∀ (n : ℕ) (P Q : TopCat.{0}) (a : P ⟶ Q) (b : Q ⟶ P), a ≫ b = 𝟙 P →
        ∀ x : (H n).obj (op P), (H n).map a.op ((H n).map b.op x) = x := by
      intro n P Q a b hab x
      have : (H n).map b.op ≫ (H n).map a.op = 𝟙 _ := by
        rw [← Functor.map_comp, ← op_comp, hab, op_id]
        exact (H n).map_id _
      exact ConcreteCategory.congr_hom this x
    have key : ∃ y : (H 2).obj (op (TopCat.of (OnePoint ℂ))), y ≠ 0 := by
      let T : TopCat.{0} := TopCat.of {z : ℂ // z ≠ 0}
      let U : Opens T := ⟨{w | w.1 ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage continuous_subtype_val⟩
      let V : Opens T := ⟨{w | -w.1 ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage continuous_subtype_val.neg⟩
      have hUV : U ⊔ V = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨w, hw⟩ -
        change w ∈ Complex.slitPlane ∨ -w ∈ Complex.slitPlane
        simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
        by_cases hi : w.im = 0
        · have : w.re ≠ 0 := fun hr => hw (Complex.ext hr hi)
          rcases lt_or_gt_of_ne this with h | h
          · right; left; linarith
          · left; left; exact h
        · left; right; exact hi
      let eU : (U : Set T) ≃ₜ ℂ :=
        ({ toFun := fun w => ⟨w.1.1, w.2⟩
           invFun := fun w => ⟨⟨w.1, Complex.slitPlane_ne_zero w.2⟩, w.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ } : (U : Set T) ≃ₜ {w : ℂ // w ∈ Complex.slitPlane}).trans slit.symm
      let eV : (V : Set T) ≃ₜ ℂ :=
        ({ toFun := fun w => ⟨-w.1.1, w.2⟩
           invFun := fun w => ⟨⟨-w.1, neg_ne_zero.2 (Complex.slitPlane_ne_zero w.2)⟩, show - -w.1 ∈ Complex.slitPlane by rw [neg_neg]; exact w.2⟩
           left_inv := fun w => by apply Subtype.ext; apply Subtype.ext; exact neg_neg _
           right_inv := fun w => by apply Subtype.ext; exact neg_neg _
           continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _
           continuous_invFun := (continuous_subtype_val.neg.subtype_mk _).subtype_mk _ } : (V : Set T) ≃ₜ {w : ℂ // w ∈ Complex.slitPlane}).trans slit.symm
      obtain ⟨d0, hd0⟩ := mv T U V hUV 0
      obtain ⟨a, ha⟩ := exists_ne (0:A)
      let g : LocallyConstant (TopCat.of (U ⊓ V : Set T)) A :=
        ⟨fun w => if 0 < w.1.1.im then a else 0, by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro w
          have hw : w.1.1.im ≠ 0 := by
            intro hi
            have u : w.1.1 ∈ Complex.slitPlane := w.2.1
            have v : -w.1.1 ∈ Complex.slitPlane := w.2.2
            simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, hi, neg_zero, ne_eq, not_true_eq_false, or_false] at u v
            linarith
          have c : Continuous fun w : (U ⊓ V : Set T) => w.1.1.im :=
            Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
          rcases lt_or_gt_of_ne hw with h | h
          · filter_upwards [(isOpen_Iio.preimage c).mem_nhds (show w.1.1.im < 0 from h)] with v hv
            have hv' : v.1.1.im < 0 := hv
            rw [if_neg (not_lt.2 hv'.le), if_neg (not_lt.2 h.le)]
          · filter_upwards [(isOpen_Ioi.preimage c).mem_nhds (show 0 < w.1.1.im from h)] with v hv
            have hv' : 0 < v.1.1.im := hv
            rw [if_pos hv', if_pos h]⟩
      have hc : d0 ((h0 _).symm g) ≠ 0 := by
        intro hz
        obtain ⟨α, β, hab⟩ := (hd0 _).1 hz
        have := congrArg (h0 _) hab
        rw [map_sub, nat, nat, AddEquiv.apply_symm_apply] at this
        have cU : PreconnectedSpace (TopCat.of (U : Set T)) :=
          (eU.symm.surjective.connectedSpace eU.symm.continuous).toPreconnectedSpace
        have cV : PreconnectedSpace (TopCat.of (V : Set T)) :=
          (eV.symm.surjective.connectedSpace eV.symm.continuous).toPreconnectedSpace
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have m1 : (⟨Complex.I, hI⟩ : T) ∈ (U ⊓ V : Set T) :=
          ⟨show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff],
           show -Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff]⟩
        have m2 : (⟨-Complex.I, neg_ne_zero.2 hI⟩ : T) ∈ (U ⊓ V : Set T) :=
          ⟨show -Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff],
           show - -Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff]⟩
        have e1 := DFunLike.congr_fun this ⟨_, m1⟩
        have e2 := DFunLike.congr_fun this ⟨_, m2⟩
        have k : ∀ x y : (U ⊓ V : Set T),
            (h0 _ α) (Set.inclusion inf_le_left x) - (h0 _ β) (Set.inclusion inf_le_right x)
            = (h0 _ α) (Set.inclusion inf_le_left y) - (h0 _ β) (Set.inclusion inf_le_right y) := by
          intro x y
          congr 1
          · exact (h0 _ α).isLocallyConstant.apply_eq_of_preconnectedSpace _ _
          · exact (h0 _ β).isLocallyConstant.apply_eq_of_preconnectedSpace _ _
        have := e1.symm.trans ((k ⟨_, m1⟩ ⟨_, m2⟩).trans e2)
        change (if 0 < Complex.I.im then a else 0) = (if 0 < (-Complex.I).im then a else 0) at this
        norm_num at this
        exact ha this
      let U' : Opens (TopCat.of (OnePoint ℂ)) := ⟨{OnePoint.infty}ᶜ, isOpen_compl_singleton⟩
      let V' : Opens (TopCat.of (OnePoint ℂ)) := ⟨{((0:ℂ) : OnePoint ℂ)}ᶜ, isOpen_compl_singleton⟩
      have hUV' : U' ⊔ V' = ⊤ := by
        rw [eq_top_iff]
        rintro w -
        change w ≠ OnePoint.infty ∨ w ≠ ((0:ℂ) : OnePoint ℂ)
        by_cases h : w = OnePoint.infty
        · right; rw [h]; exact (OnePoint.coe_ne_infty 0).symm
        · left; exact h
      have rU : Set.range (fun z : ℂ => (z : OnePoint ℂ)) = (U' : Set (OnePoint ℂ)) := OnePoint.compl_infty.symm
      let fU : ℂ ≃ₜ (U' : Set (OnePoint ℂ)) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rU)
      have i0 : invH OnePoint.infty = ((0:ℂ) : OnePoint ℂ) := rfl
      have fV : (U' : Set (OnePoint ℂ)) ≃ₜ (V' : Set (OnePoint ℂ)) :=
        invH.subtype (fun w => by
          change w ≠ OnePoint.infty ↔ invH w ≠ ((0:ℂ) : OnePoint ℂ)
          rw [← i0]; exact invH.injective.ne_iff.symm)
      have sU := h1 (TopCat.of (U' : Set (OnePoint ℂ))) ⟨fU.symm⟩
      have sV := h1 (TopCat.of (V' : Set (OnePoint ℂ))) ⟨(fU.trans fV).symm⟩
      obtain ⟨d1, hd1⟩ := mv (TopCat.of (OnePoint ℂ)) U' V' hUV' 1
      have mz : ∀ z : ℂ, z ≠ 0 → (z : OnePoint ℂ) ∈ (U' ⊓ V' : Set (OnePoint ℂ)) := fun z hz =>
        ⟨OnePoint.coe_ne_infty z, fun h => hz (OnePoint.coe_injective h)⟩
      let j : {z : ℂ // z ≠ 0} → (U' ⊓ V' : Set (OnePoint ℂ)) := fun z => ⟨(z.1 : OnePoint ℂ), mz _ z.2⟩
      have jc : Continuous j := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
      have je : IsEmbedding j :=
        IsEmbedding.of_comp jc continuous_subtype_val (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)
      have js : Function.Surjective j := by
        rintro ⟨w, hw⟩
        induction w using OnePoint.rec with
        | infty => exact absurd rfl hw.1
        | coe z => exact ⟨⟨z, fun h => hw.2 (by rw [h]; rfl)⟩, rfl⟩
      let J := je.toHomeomorphOfSurjective js
      let p : T ⟶ TopCat.of (U' ⊓ V' : Set (OnePoint ℂ)) := TopCat.ofHom ⟨J, J.continuous⟩
      let q : TopCat.of (U' ⊓ V' : Set (OnePoint ℂ)) ⟶ T := TopCat.ofHom ⟨J.symm, J.symm.continuous⟩
      have pq : p ≫ q = 𝟙 _ := by
        ext x
        exact congrArg Subtype.val (J.symm_apply_apply x)
      let c := (H 1).map q.op (d0 ((h0 _).symm g))
      have cne : c ≠ 0 := by
        intro h
        apply hc
        have := Hid 1 _ _ p q pq (d0 ((h0 _).symm g))
        change (H 1).map p.op c = _ at this
        rw [h, map_zero] at this
        exact this.symm
      refine ⟨d1 c, fun h => cne ?_⟩
      obtain ⟨α, β, hab⟩ := (hd1 c).1 h
      rw [Subsingleton.elim α 0, Subsingleton.elim β 0, map_zero, map_zero, sub_zero] at hab
      exact hab.symm
    obtain ⟨y, hy⟩ := key
    refine ⟨y, hy, fun ε hε hz => hy ?_⟩
    obtain ⟨σ, hσ, hπ⟩ := hsec ε hε
    let s : TopCat.of (OnePoint ℂ) ⟶ TopCat.of (f ⁻¹' ball ε) :=
      TopCat.ofHom ⟨fun w => ⟨σ w, hσ w⟩, σ.continuous.subtype_mk _⟩
    let r : TopCat.of (f ⁻¹' ball ε) ⟶ TopCat.of (OnePoint ℂ) :=
      TopCat.ofHom ⟨fun p : f ⁻¹' ball ε => π p.val, π.continuous.comp continuous_subtype_val⟩
    have sr : s ≫ r = 𝟙 _ := by
      ext x
      exact hπ x
    have := Hid 2 _ _ s r sr y
    change (H 2).map r.op y = 0 at hz
    rw [hz, map_zero] at this
    exact this.symm
