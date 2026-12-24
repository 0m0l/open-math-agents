import OMAStatements.S_mo_265239
import Mathlib

open MeasureTheory Filter Set OMA.S_mo_265239
open scoped ENNReal Topology

namespace OMA_H_C
variable {X G E : Type} [MeasurableSpace X] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

lemma powerEnergy (m : Measure G) (f : G → E) :
    eLpNorm f 2 m ^ 2 = ∫⁻ g, ‖f g‖ₑ ^ 2 ∂m := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma induced (k : X → Measure G) (μ : Measure X) (ν : Measure G)
    (hi : ∀ B, MeasurableSet B → AEMeasurable (fun x => k x B) μ ∧
      ν B = ∫⁻ x, k x B ∂μ) (f : G → ℝ≥0∞) (hf : Measurable f) :
    AEMeasurable (fun x => ∫⁻ g, f g ∂k x) μ ∧
      (∫⁻ g, f g ∂ν) = ∫⁻ x, ∫⁻ g, f g ∂k x ∂μ := by
  refine Measurable.ennreal_induction (motive := fun f =>
    AEMeasurable (fun x => ∫⁻ g, f g ∂k x) μ ∧
      (∫⁻ g, f g ∂ν) = ∫⁻ x, ∫⁻ g, f g ∂k x ∂μ) ?_ ?_ ?_ hf
  · intro c B hB
    simp only [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
    refine ⟨aemeasurable_const.mul (hi B hB).1, ?_⟩
    rw [lintegral_const_mul'' _ (hi B hB).1, (hi B hB).2]
  · intro f g _ hf hg ihf ihg
    simp only [Pi.add_apply, lintegral_add_left hf]
    exact ⟨ihf.1.add ihg.1, by rw [lintegral_add_left' ihf.1, ihf.2, ihg.2]⟩
  · intro f hf hm ih
    simp only [lintegral_iSup hf hm]
    refine ⟨AEMeasurable.iSup fun n => (ih n).1, ?_⟩
    rw [lintegral_iSup' (fun n => (ih n).1) (Filter.Eventually.of_forall fun x i j hij => lintegral_mono (hm hij))]
    exact congrArg iSup (funext fun n => (ih n).2)

lemma limitRep {A : Type} [MeasurableSpace A] (a : ℕ → A → E)
    (ha : ∀ n, Measurable (a n)) :
    ∃ F : A → E, Measurable F ∧ ∀ x y, Tendsto (fun n => a n x) atTop (𝓝 y) → F x = y := by
  classical
  let S : Set A := {x | ∃ y, Tendsto (fun n => a n x) atTop (𝓝 y)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto ha
  let f : S → E := fun x => x.property.choose
  have hfm : Measurable f := measurable_of_tendsto_metrizable' atTop
    (fun n => (ha n).comp measurable_subtype_coe)
    (tendsto_pi_nhds.mpr fun x => x.property.choose_spec)
  let F : A → E := fun x => if hx : x ∈ S then f ⟨x,hx⟩ else 0
  refine ⟨F, measurable_of_restrict_of_restrict_compl hS ?_ ?_, ?_⟩
  · simpa [Set.domRestrict, F] using hfm
  · simpa [Set.domRestrict, F] using (measurable_const : Measurable (fun _ : Sᶜ => (0 : E)))
  · intro x y hy
    have hx : x ∈ S := ⟨y, hy⟩
    simpa [F, hx, f] using tendsto_nhds_unique (Exists.choose_spec hx) hy

lemma fibreJoint (H : X → Submodule ℂ E) (k : X → Measure G) (μ : Measure X)
    (s : (x : X) → Lp E 2 (k x)) (hs : FibreSec H k μ s) : JointSec H k μ s := by
  classical
  let δ : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ n
  have hp (n : ℕ) : 0 < δ n := by simp [δ, pos_iff_ne_zero]
  choose b hb using fun n => hs.2.2 (δ n) (hp n)
  let p := fun n i => (hs.2.1 (b n i)).mk _
  have pm (n i : ℕ) : Measurable (p n i) := (hs.2.1 (b n i)).measurable_mk
  have pe : ∀ᵐ x ∂μ, ∀ n i, probe k s (b n i) x = p n i x :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => (hs.2.1 (b n i)).ae_eq_mk
  let good := fun n x => ∃ i, p n i x < δ n
  have gm (n : ℕ) : MeasurableSet {x | good n x} := by
    rw [show {x | good n x} = ⋃ i : ℕ, {x | p n i x < δ n} by ext; simp [good]]
    exact MeasurableSet.iUnion fun i => measurableSet_lt (pm n i) measurable_const
  let P := fun n x i => p n i x < δ n ∨ ¬ good n x
  have ex (n : ℕ) (x : X) : ∃ i, P n x i := by
    by_cases h : good n x
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  let j := fun n x => Nat.find (ex n x)
  have jm (n : ℕ) : Measurable (j n) := measurable_find (ex n) fun i =>
    (measurableSet_lt (pm n i) measurable_const).union (gm n).compl
  let a := fun n (z : X × G) => b n (j n z.1) z.2
  have am (n : ℕ) : Measurable (a n) :=
    (measurable_from_prod_countable_right (f := fun z : ℕ × G => b n z.1 z.2)
      (fun i => (b n i).measurable)).comp (((jm n).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨F, hF, hlim⟩ := limitRep a am
  refine ⟨hs.1, F, hF, ?_⟩
  filter_upwards [pe, ae_all_iff.mpr hb] with x hx hbx
  have bound (n : ℕ) : ∫⁻ g, ‖a n (x,g) - s x g‖ₑ ^ 2 ∂k x ≤ δ n := by
    obtain ⟨i, hi⟩ := hbx n
    have goodx : good n x := ⟨i, hx n i ▸ hi⟩
    have hj : P n x (j n x) := Nat.find_spec (ex n x)
    change probe k s (b n (j n x)) x ≤ δ n
    rw [hx]
    exact (hj.resolve_right (not_not_intro goodx)).le
  have hm (n : ℕ) : AEMeasurable (fun g => ‖a n (x,g) - s x g‖ₑ ^ 2) (k x) := by
    exact (((am n).comp (measurable_const.prodMk measurable_id)).aemeasurable.sub
      (Lp.stronglyMeasurable (s x)).measurable.aemeasurable).enorm.pow_const 2
  have hsum : (∫⁻ g, ∑' n, ‖a n (x,g) - s x g‖ₑ ^ 2 ∂k x) < ∞ := by
    rw [lintegral_tsum hm]
    refine (ENNReal.tsum_le_tsum bound).trans_lt ?_
    simpa only [δ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      (show (2 : ℝ≥0∞) < ∞ by simp)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum.ne] with g hg
  symm
  apply hlim
  have hh := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hg.ne
  have hh' : Tendsto (fun n => ‖a n (x,g) - s x g‖ₑ) atTop (𝓝 0) := by
    convert (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hh using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    · norm_num
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh'.eventually (gt_mem_nhds hε)] with n hn
  simpa [edist_eq_enorm_sub] using hn


end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_265239.main := by
  classical
  intro X G E L R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r k μ ν H hd hr hc hi hH
  let Good := fun (s : (x : X) → Lp E 2 (k x)) =>
    ∃ f, PullSec r H f ∧ ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g = f g
  have jg (s) : JointSec H k μ s → Good s := by
    rintro ⟨hs, F, hF, he⟩
    let f := fun g => F (r g,g)
    have fm : Measurable f := hF.comp (hr.prodMk measurable_id)
    obtain ⟨hclosed, d, dm, dd⟩ := hH
    have hm : MeasurableSet {g | f g ∈ H (r g)} := by
      have eq : {g | f g ∈ H (r g)} =
          ⋂ n : ℕ, ⋃ i : ℕ, {g | dist (f g) (d i (r g)) < 1 / ((n : ℝ) + 1)} := by
        ext g
        simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
        rw [← SetLike.mem_coe, ← dd, Metric.mem_closure_iff]
        constructor
        · intro h n
          obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h _ (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))
          exact ⟨i, hi⟩
        · intro h ε hε
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨i, hi⟩ := h n
          exact ⟨_, ⟨i, rfl⟩, hi.trans hn⟩
      rw [eq]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
        measurableSet_lt (fm.dist ((dm i).comp hr)) measurable_const
    refine ⟨{g | f g ∈ H (r g)}.indicator f, ⟨fm.indicator hm, ?_⟩, ?_⟩
    · intro g
      by_cases h : f g ∈ H (r g) <;> simp [h]
    · filter_upwards [hs, he] with x hx he
      filter_upwards [hx, he, hc x] with g hg hfg hrg
      have e : s x g = f g := by simpa [f, hrg] using hfg
      simpa [show f g ∈ H (r g) by rwa [hrg, ← e]] using e
  have gj (s) : Good s → JointSec H k μ s := by
    rintro ⟨f, hf, he⟩
    refine ⟨?_, f ∘ Prod.snd, hf.1.comp measurable_snd, he⟩
    filter_upwards [he] with x hx
    filter_upwards [hx, hc x] with g hg hrg
    rw [hg, ← hrg]
    exact hf.2 g
  have gf (s) : Good s → FibreSec H k μ s := by
    rintro ⟨f, hf, he⟩
    have eq (b : SimpleFunc G E) : probe k s b =ᵐ[μ]
        fun x => ∫⁻ g, ‖b g - f g‖ₑ ^ 2 ∂k x := by
      filter_upwards [he] with x hx
      apply lintegral_congr_ae
      filter_upwards [hx] with g hg
      rw [hg]
    refine ⟨(gj s ⟨f,hf,he⟩).1, fun b => ?_, ?_⟩
    · exact (OMA_H_C.induced k μ ν hi _ ((b.measurable.sub hf.1).enorm.pow_const 2)).1.congr (eq b).symm
    · intro ε hε
      let b := SimpleFunc.approxOn f hf.1 (range f ∪ {0}) 0 (by simp)
      refine ⟨b, ?_⟩
      filter_upwards [he, ae_all_iff.mpr fun n => eq (b n)] with x hx hbx
      have mf : MemLp f 2 (k x) := (Lp.memLp (s x)).ae_eq hx
      have ht := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm (p := 2) (by simp) hf.1 mf.2
      have ht' : Tendsto (fun n => probe k s (b n) x) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp ht
        convert h using 1
        · funext n
          rw [hbx, ← OMA_H_C.powerEnergy]
          rfl
        · simp
      exact (ht'.eventually (gt_mem_nhds hε)).exists
  have fg (s) : FibreSec H k μ s → Good s := fun hs => jg s (OMA_H_C.fibreJoint H k μ s hs)
  refine ⟨fun s => ⟨fun hs => OMA_H_C.fibreJoint H k μ s hs, fun hs => gf s (jg s hs)⟩,
    fun s => ⟨fg s, gf s⟩, ?_⟩
  intro l q
  have integral (f : G → E) (hf : Measurable f) :=
    (OMA_H_C.induced k μ ν hi (fun g => ‖f g‖ₑ ^ 2) (by fun_prop)).2
  have energy (s : (x : X) → Lp E 2 (k x)) (f : G → E) (hf : Measurable f)
      (he : ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g = f g) :
      (∫⁻ x, ‖s x‖ₑ ^ 2 ∂μ) = ∫⁻ g, ‖f g‖ₑ ^ 2 ∂ν := by
    rw [integral f hf]
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [Lp.enorm_def, OMA_H_C.powerEnergy]
    exact lintegral_congr_ae (Filter.EventuallyEq.fun_comp hx fun y => ‖y‖ₑ ^ 2)
  have restrict (u : L) : ∃ v : R, ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, q.rep v x g = l.rep u g := by
    let f := l.rep u
    have hf := l.valid u
    have hfin : (∫⁻ g, ‖f g‖ₑ ^ 2 ∂ν) < ∞ := by
      rw [← l.energy u]
      simp [ENNReal.pow_lt_top]
    have hk := (OMA_H_C.induced k μ ν hi (fun g => ‖f g‖ₑ ^ 2) (hf.1.enorm.pow_const 2)).1
    have hm : ∀ᵐ x ∂μ, MemLp f 2 (k x) := by
      rw [integral f hf.1] at hfin
      filter_upwards [ae_lt_top' hk hfin.ne] with x hx
      exact ⟨hf.1.aestronglyMeasurable, by
        by_contra hn
        have e : eLpNorm f 2 (k x) = ∞ := top_unique (not_lt.mp hn)
        have he := OMA_H_C.powerEnergy (k x) f
        rw [e] at he
        exact hx.ne (by simpa using he.symm)⟩
    let s := fun x => if h : MemLp f 2 (k x) then h.toLp f else 0
    have he : ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g = f g := by
      filter_upwards [hm] with x hx
      change (s x : G → E) =ᵐ[k x] f
      simpa only [s, dif_pos hx] using hx.coeFn_toLp
    obtain ⟨v, hv⟩ := q.full s (gf s ⟨f,hf,he⟩) ((energy s f hf.1 he).symm ▸ hfin)
    exact ⟨v, by
      filter_upwards [hv, he] with x h₁ h₂
      filter_upwards [h₂] with g hg
      rw [h₁, hg]⟩
  choose T hT using restrict
  have extR (v w : R) (h : ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, q.rep v x g = q.rep w x g) : v = w := by
    apply q.ext
    filter_upwards [h] with x hx
    exact Lp.ext hx
  have transfer {B : Set G} (hB : MeasurableSet B) (h : ν B = 0) :
      ∀ᵐ x ∂μ, k x B = 0 := by
    rw [(hi B hB).2] at h
    exact (lintegral_eq_zero_iff' (hi B hB).1).mp h
  have tr {f g : G → E} (hf : Measurable f) (hg : Measurable g) (h : f =ᵐ[ν] g) :
      ∀ᵐ x ∂μ, f =ᵐ[k x] g := by
    exact (transfer (measurableSet_eq_fun hf hg).compl (ae_iff.mp h)).mono
      fun x hx => ae_iff.mpr hx
  let A : L →ₗᵢ[ℂ] R :=
    { toFun := T
      map_add' := fun u v => extR _ _ (by
        filter_upwards [hT (u+v), hT u, hT v, q.add (T u) (T v),
          tr (l.valid (u+v)).1 ((l.valid u).1.add (l.valid v).1) (l.add u v)] with x h₀ h₁ h₂ h₃ h₄
        filter_upwards [h₀,h₁,h₂,Lp.coeFn_add (q.rep (T u) x) (q.rep (T v) x),h₄] with g a b c d e
        rw [h₃,d,a,e]
        exact congrArg₂ (· + ·) b.symm c.symm)
      map_smul' := by
        intro c u
        apply extR
        filter_upwards [hT (c • u), hT u, q.smul c (T u),
          tr (l.valid (c • u)).1 (by exact measurable_const.smul (l.valid u).1) (l.smul c u)] with x h₀ h₁ h₂ h₃
        filter_upwards [h₀,h₁,Lp.coeFn_smul c (q.rep (T u) x),h₃] with g a b d e
        change q.rep (T (c • u)) x g = q.rep (c • T u) x g
        rw [h₂,d,a,e]
        exact congrArg (c • ·) b.symm
      norm_map' := fun u => enorm_eq_iff_norm_eq.mp (by
        have eq := (q.energy (T u)).trans ((energy _ _ (l.valid u).1 (hT u)).trans (l.energy u).symm)
        exact (ENNReal.pow_right_strictMono (by decide : (2 : ℕ) ≠ 0)).injective eq) }
  refine ⟨LinearIsometryEquiv.ofSurjective A ?_, hT⟩
  intro v
  obtain ⟨f, hf, he⟩ := fg _ (q.valid v)
  have hfin : (∫⁻ g, ‖f g‖ₑ ^ 2 ∂ν) < ∞ := by
    rw [← energy _ _ hf.1 he, ← q.energy v]
    simp [ENNReal.pow_lt_top]
  obtain ⟨u, hu⟩ := l.full f hf hfin
  exact ⟨u, extR _ _ (by
    filter_upwards [hT u, he, tr (l.valid u).1 hf.1 hu] with x h₁ h₂ h₃
    filter_upwards [h₁,h₂,h₃] with g a b c
    exact a.trans (c.trans b.symm))⟩
