import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
abbrev SC_ := SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ
abbrev C3_ := EuclideanSpace ℝ (Fin 3) -> ℂ
lemma oL_ {p q : ℝ} (h : p ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal h
lemma oI_ {p q : ℝ} (hq : 0 ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q ↔ p ≤ q := ENNReal.ofReal_le_ofReal_iff hq
lemma oM_ {p q : ℝ} (hp : 0 ≤ p) : ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q := ENNReal.ofReal_mul hp
lemma oA_ {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal (p + q) = ENNReal.ofReal p + ENNReal.ofReal q := ENNReal.ofReal_add hp hq
lemma oP2_ {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) : ENNReal.ofReal x ^ p = ENNReal.ofReal (x ^ p) := ENNReal.ofReal_rpow_of_nonneg hx hp
lemma oT_ {r : ℝ} : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
lemma eP_ {x y : ENNReal} {z : ℝ} (h : x ≤ y) (hz : 0 ≤ z) : x ^ z ≤ y ^ z := ENNReal.rpow_le_rpow h hz
lemma eM_ (x y : ENNReal) {z : ℝ} (hz : 0 ≤ z) : (x * y) ^ z = x ^ z * y ^ z := ENNReal.mul_rpow_of_nonneg x y hz
lemma eR2_ (x : ENNReal) (y z:ℝ) : x ^ (y * z) = (x ^ y) ^ z := ENNReal.rpow_mul x y z
lemma rN_ (x:ℝ) (n:ℕ) : x ^ (n:ℝ) = x ^ n := Real.rpow_natCast x n
lemma rM_ {x : ℝ} (hx : 0 ≤ x) (y z:ℝ) : x ^ (y * z) = (x ^ y) ^ z := Real.rpow_mul hx y z
lemma r2_ (x:ℝ) : x ^ (2:ℝ) = x^2 := Real.rpow_two x
lemma r1_ (x:ℝ) : x ^ (1:ℝ) = x := Real.rpow_one x
lemma rL_ {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) : x ^ z ≤ y ^ z := Real.rpow_le_rpow hx hxy hz
lemma rU_ {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z:ℝ) : (x * y) ^ z = x ^ z * y ^ z := Real.mul_rpow hx hy
lemma rQ_ {r : ℝ} (h : 0 ≤ r) : ‖r‖ = r := Real.norm_of_nonneg h
lemma rA_ (r:ℝ) : ‖r‖ = |r| := Real.norm_eq_abs r
lemma cR_ (r:ℝ) : ‖(r : ℂ)‖ = ‖r‖ := Complex.norm_real r
lemma cC_ (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := Complex.norm_conj z
lemma cA_ (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
lemma rH_ {p q : ℝ} : p.HolderConjugate q ↔ 1 < p ∧ p⁻¹ + q⁻¹ = 1 := Real.holderConjugate_iff
lemma rP_ {x : ℝ} (hx : 0 ≤ x) (y:ℝ) : 0 ≤ x ^ y := Real.rpow_nonneg hx y
lemma rD_ {x : ℝ} (hx : 0 < x) (y z:ℝ) : x ^ (y + z) = x ^ y * x ^ z := Real.rpow_add hx y z
lemma mO_ {α : Type*} [MeasurableSpace α] {f : α -> ℝ} (hf : Measurable f) : Measurable (ENNReal.ofReal ∘ f) := ENNReal.continuous_ofReal.measurable.comp hf
lemma aF_ {α : Type*} {p : α -> Prop} {l : Filter α} (h : ∀ x, p x) : ∀ᶠ x in l, p x := Filter.Eventually.of_forall h
lemma oE_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f : α -> ℝ} (hf : MeasureTheory.Integrable f μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf hnn
lemma lC_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} (c : ENNReal) (f : α -> ENNReal) (hc : c ≠ ⊤) : ∫⁻ a, c * f a ∂μ = c * ∫⁻ a, f a ∂μ := MeasureTheory.lintegral_const_mul' c f hc
lemma lM_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f g : α -> ENNReal} (h : ∀ a, f a ≤ g a) : ∫⁻ a, f a ∂μ ≤ ∫⁻ a, g a ∂μ := MeasureTheory.lintegral_mono h
lemma lG_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f g : α -> ENNReal} (h : ∀ a, f a = g a) : ∫⁻ a, f a ∂μ = ∫⁻ a, g a ∂μ := MeasureTheory.lintegral_congr h
lemma lH_ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α -> ENNReal} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) : ∫⁻ a, (f * g) a ∂μ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * (∫⁻ a, g a ^ q ∂μ) ^ (1 / q) := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
lemma iN_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f : α -> ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x, f x ∂μ := MeasureTheory.integral_nonneg h
lemma sN_ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {s : Set α} {f : α -> ℝ} (hs : MeasurableSet s) (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∫ x in s, f x ∂μ := MeasureTheory.setIntegral_nonneg hs h
lemma iG_ {α E : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : α -> E} (h : f =ᵐ[μ] g) : ∫ a, f a ∂μ = ∫ a, g a ∂μ := MeasureTheory.integral_congr_ae h
lemma mL_ {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
lemma mR_ {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
lemma dR_ {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := div_le_div_of_nonneg_right h hc
lemma dL_ {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : b ≤ c) : a / c ≤ a / b := div_le_div_of_nonneg_left ha hb h
lemma pL_ {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (n:ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha h n
lemma nN_ {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
lemma qN_ (a:ℝ) : 0 ≤ a^2 := sq_nonneg a
lemma aN_ (a:ℝ) : 0 ≤ |a| := abs_nonneg a
lemma aO_ {a : ℝ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
lemma fS_ {ι : Type*} {s : Finset ι} {f : ι -> ℝ} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg h
lemma fL_ {ι M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M] {s : Finset ι} {f g : ι -> M} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := Finset.sum_le_sum h
lemma fC_ {ι M : Type*} [AddCommMonoid M] {s₁ s₂ : Finset ι} {f g : ι -> M} (h : s₁ = s₂) (h' : ∀ x ∈ s₂, f x = g x) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, g x := Finset.sum_congr h h'
lemma fI_ {n m : ℕ} : m ∈ Finset.range n ↔ m < n := Finset.mem_range
lemma mI_ {a b : ℝ} : MeasurableSet (Set.Icc a b) := measurableSet_Icc
lemma mE_ {a b c d : ENNReal} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := mul_le_mul' h1 h2
lemma mU_ {α : Type*} [Fintype α] (a : α) : a ∈ Finset.univ := Finset.mem_univ a
lemma sP_ {α : Type*} [MeasurableSpace α] {f g : α -> ℝ} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | f a ≤ g a} := measurableSet_le hf hg
lemma mD_ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d := mul_le_mul h1 h2 hc hb
lemma aL_ {α : Type*} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α] {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
lemma sF_ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : SchwartzMap V ℂ) : ⇑(FourierTransform.fourier f) = FourierTransform.fourier (⇑f) := SchwartzMap.fourier_coe f
lemma sI_ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : SchwartzMap V ℂ) : ⇑(FourierTransform.fourierInv f) = FourierTransform.fourierInv (⇑f) := SchwartzMap.fourierInv_coe f
lemma mN_ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
lemma pN_ {a : ℝ} (ha : 0 ≤ a) (n:ℕ) : 0 ≤ a ^ n := pow_nonneg ha n
lemma aM_ (a b:ℝ) : |a * b| = |a| * |b| := abs_mul a b
lemma nM_ {E : Type*} [NormedRing E] [NormMulClass E] (a b : E) : ‖a * b‖ = ‖a‖ * ‖b‖ := norm_mul a b
lemma lML_ (a b:ℝ) : a ≤ max a b := le_max_left a b
namespace OMA.Energy3D
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def e3 (j:Fin 3) : R3 := EuclideanSpace.single j (1:ℝ)
noncomputable def pdc (j:Fin 3) (f : C3_) (x:R3) : ℂ := fderiv ℝ f x (e3 j)
lemma d2_ (j:Fin 3) : ‖e3 j‖ = 1 := by
 simp [e3, PiLp.norm_single]
lemma v0_ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R3 -> F} (hf : ContDiff ℝ ∞ f) (v:R3) :
  ContDiff ℝ ∞ (λ x => fderiv ℝ f x v) :=
 (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma l1_ {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
  {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
 have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ λ x:R3=> (t, x)) univ :=
  s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (λ x _ => ⟨ht, mem_univ x⟩)
 exact contDiffOn_univ.mp hcomp
noncomputable def schwartzPdc (j:Fin 3) (f : SC_) : SC_ :=
 SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
lemma s0_ (f : SC_) (k:ℕ) (hk : 1 ≤ k) :
  Integrable (λ x:R3=> ‖f x‖ ^ k) volume := by
 obtain ⟨C, hC⟩ := f.decay' 0 0
 have h1 : Integrable (λ x:R3=> ‖f x‖) volume := f.integrable.norm
 refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
  (aF_ λ x => ?_)
 have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
 rw [rQ_ (pN_ (nN_ _) k)]
 have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
  cases k with
  | zero => omega
  | succ m => simp [pow_succ]
 rw [hpow]
 exact mR_ (pL_ (nN_ _) hfx (k - 1)) (nN_ _)
noncomputable def r8_ : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
 ((MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (λ _:Fin 3=> ℝ) 0)).trans
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
lemma e4_ :
  MeasurePreserving r8_ (volume : Measure R3)
   ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
 ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
  (volume_preserving_piFinSuccAbove (λ _:Fin 3=> ℝ) 0)).trans
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
noncomputable def mkR3 (a b c:ℝ) : R3 := r8_.symm (a, (b, c))
lemma x8_ (a b c:ℝ) :
   (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
 refine ⟨?_, ?_, ?_⟩
 · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 0 = a; simp
 · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 1 = b; simp
 · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 2 = c; simp
lemma h1_ (a b c s:ℝ) :
   mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
   mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
   mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
 refine ⟨?_, ?_, ?_⟩
 · ext i; fin_cases i <;>
     simp [e3, (x8_ (a + s) b c).1, (x8_ (a + s) b c).2.1,
       (x8_ (a + s) b c).2.2, (x8_ a b c).1, (x8_ a b c).2.1,
       (x8_ a b c).2.2]
 · ext i; fin_cases i <;>
     simp [e3, (x8_ a (b + s) c).1, (x8_ a (b + s) c).2.1,
       (x8_ a (b + s) c).2.2, (x8_ a b c).1, (x8_ a b c).2.1,
       (x8_ a b c).2.2]
 · ext i; fin_cases i <;>
     simp [e3, (x8_ a b (c + s)).1, (x8_ a b (c + s)).2.1,
       (x8_ a b (c + s)).2.2, (x8_ a b c).1, (x8_ a b c).2.1,
       (x8_ a b c).2.2]
lemma u5_ (F : R3 -> ℝ≥0∞) (hF : Measurable F) :
  ∫⁻ x:R3, F x = ∫⁻ a:ℝ, ∫⁻ b:ℝ, ∫⁻ c:ℝ, F (mkR3 a b c) := by
 rw [← e4_.symm.lintegral_comp_emb r8_.symm.measurableEmbedding F]
 have h1 : Measurable (λ p : ℝ × (ℝ × ℝ) => F (r8_.symm p)) :=
  hF.comp r8_.symm.measurable
 rw [lintegral_prod _ h1.aemeasurable]
 refine lG_ λ a => ?_
 have h2 : Measurable (λ q : ℝ × ℝ => F (r8_.symm (a, q))) :=
  h1.comp (measurable_const.prodMk measurable_id)
 rw [lintegral_prod _ h2.aemeasurable]
 rfl
lemma l4_ {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α -> ℝ≥0∞}
  (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
  ∫⁻ x, f x ^ (1/2:ℝ) * g x ^ (1/2:ℝ) ∂μ ≤
   (∫⁻ x, f x ∂μ) ^ (1/2:ℝ) * (∫⁻ x, g x ∂μ) ^ (1/2:ℝ) := by
 have hpq : (2:ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
 have h := lH_ μ hpq
  (hf.pow_const (1/2:ℝ)) (hg.pow_const (1/2:ℝ))
 have h1 : ∀ a : ℝ≥0∞, (a ^ (1/2:ℝ)) ^ (2:ℝ) = a := λ a => by
  rw [← eR2_]; norm_num
 simp_rw [h1] at h
 exact h
lemma l9_ {H0 H1 H2 : ℝ -> ℝ -> ℝ≥0∞}
   (h0 : Measurable (Function.uncurry H0))
   (h1 : Measurable (Function.uncurry H1))
   (h2 : Measurable (Function.uncurry H2)) :
   (∫⁻ a:ℝ, ∫⁻ b:ℝ, ∫⁻ c:ℝ,
     H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ)) ≤
   (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
   (∫⁻ a:ℝ, ∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
   (∫⁻ a:ℝ, ∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) := by
 have hm0_c : ∀ b:ℝ, Measurable (λ c:ℝ=> H0 b c) := λ b =>
   h0.comp (measurable_const.prodMk measurable_id)
 have hm1_c : ∀ a:ℝ, Measurable (λ c:ℝ=> H1 a c) := λ a =>
   h1.comp (measurable_const.prodMk measurable_id)
 have hm0_b : Measurable (λ b:ℝ=> ∫⁻ c:ℝ, H0 b c) :=
   h0.lintegral_prod_right'
 have hm1_a : Measurable (λ a:ℝ=> ∫⁻ c:ℝ, H1 a c) :=
   h1.lintegral_prod_right'
 have hm2_b : ∀ a:ℝ, Measurable (λ b:ℝ=> H2 a b) := λ a =>
   h2.comp (measurable_const.prodMk measurable_id)
 have hm2_a : Measurable (λ a:ℝ=> ∫⁻ b:ℝ, H2 a b) :=
   h2.lintegral_prod_right'
 have hstep1 : ∀ a b:ℝ,
     (∫⁻ c:ℝ, H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ)) ≤
     H2 a b ^ (1/2:ℝ) * (∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
       (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) := λ a b => by
   have hprod_m : Measurable (λ c:ℝ=> H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ)) :=
     ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
   have hrw : (λ c:ℝ=> H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ)) =
       λ c => H2 a b ^ (1/2:ℝ) * (H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ)) := by
     funext c; ring
   rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
   exact mE_ le_rfl (l4_ (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
 have hstep2 : ∀ a:ℝ,
     (∫⁻ b:ℝ, ∫⁻ c:ℝ,
       H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ)) ≤
     (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
       (∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) *
       (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) := λ a => by
   have hprod_m : Measurable (λ b:ℝ=> H2 a b ^ (1/2:ℝ) * (∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ)) :=
     ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
   calc (∫⁻ b:ℝ, ∫⁻ c:ℝ,
           H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ))
       ≤ ∫⁻ b:ℝ, H2 a b ^ (1/2:ℝ) * (∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
           (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) := lM_ (hstep1 a)
     _ = (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
           ∫⁻ b:ℝ, H2 a b ^ (1/2:ℝ) * (∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) := by
         rw [← lintegral_const_mul _ hprod_m]
         refine lG_ λ b => by ring
     _ ≤ (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
           ((∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) *
             (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ)) :=
         mE_ le_rfl (l4_ (hm2_b a).aemeasurable hm0_b.aemeasurable)
     _ = (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
           (∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) *
           (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) := by ring
 have hprod_m3 : Measurable (λ a:ℝ=> (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) * (∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ)) :=
   (hm1_a.pow_const _).mul (hm2_a.pow_const _)
 calc (∫⁻ a:ℝ, ∫⁻ b:ℝ, ∫⁻ c:ℝ,
         H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ))
     ≤ ∫⁻ a:ℝ, (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
         (∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) *
         (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) := lM_ hstep2
   _ = (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
         ∫⁻ a:ℝ, (∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) * (∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) := by
       rw [← lintegral_const_mul _ hprod_m3]
       refine lG_ λ a => by ring
   _ ≤ (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
         ((∫⁻ a:ℝ, ∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
           (∫⁻ a:ℝ, ∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ)) :=
       mE_ le_rfl (l4_ hm1_a.aemeasurable hm2_a.aemeasurable)
   _ = (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
         (∫⁻ a:ℝ, ∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
         (∫⁻ a:ℝ, ∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) := by ring
lemma u7_ (f : SC_) (j:Fin 3) (x:R3) :
   ENNReal.ofReal (‖f x‖^4) ≤
     ∫⁻ s:ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) := by
 have hcd : ContDiff ℝ ∞ (f : C3_) := f.smooth ⊤
 have hline : ∀ s:ℝ, HasDerivAt (λ r:ℝ=> x + r • e3 j) (e3 j) s := λ s => by
   simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
 have hderiv_pow4 : ∀ s:ℝ,
     HasDerivAt (λ r:ℝ=> ‖f (x + r • e3 j)‖^4)
       (4 * ‖f (x + s • e3 j)‖^2 *
         (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := λ s => by
   have hf_d : HasDerivAt (λ r:ℝ=> f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
     (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
   have hre : HasDerivAt (λ r:ℝ=> (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
     Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
   have him : HasDerivAt (λ r:ℝ=> (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
     Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
   have hnsq : HasDerivAt (λ r:ℝ=> ‖f (x + r • e3 j)‖^2)
       (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
     have h1 : HasDerivAt (λ r:ℝ=> (f (x + r • e3 j)).re^2 + (f (x + r • e3 j)).im^2)
         ((2:ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
          (2:ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
       (hre.pow 2).add (him.pow 2)
     have hfun : (λ r:ℝ=> ‖f (x + r • e3 j)‖^2) =
         λ r => (f (x + r • e3 j)).re^2 + (f (x + r • e3 j)).im^2 := by
       ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
     rw [hfun]
     convert h1 using 1
     simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
   have h4 : HasDerivAt (λ r:ℝ=> (‖f (x + r • e3 j)‖^2)^2)
       ((2:ℕ) * (‖f (x + s • e3 j)‖^2) ^ (2 - 1) *
         (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
     hnsq.pow 2
   have hfun4 : (λ r:ℝ=> ‖f (x + r • e3 j)‖^4) =
       λ r => (‖f (x + r • e3 j)‖^2)^2 := by
     ext r; ring
   rw [hfun4]
   convert h4 using 1
   norm_num; ring
 have hbound_R : ∀ R:ℝ, 0 ≤ R →
     ENNReal.ofReal (‖f x‖^4 - ‖f (x + (-R) • e3 j)‖^4) ≤
       ∫⁻ s:ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) := by
   intro R hR
   let g' : ℝ -> ℝ := λ s =>
     4 * ‖f (x + s • e3 j)‖^2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
   have hg'_cont : Continuous g' := by
     have hcl : Continuous (λ s:ℝ=> x + s • e3 j) :=
       continuous_const.add (continuous_id.smul continuous_const)
     have hfc : Continuous (λ s:ℝ=> f (x + s • e3 j)) := f.continuous.comp hcl
     have hdfc : Continuous (λ s:ℝ=> pdc j f (x + s • e3 j)) :=
       ((v0_ hcd (e3 j)).continuous).comp hcl
     exact (continuous_const.mul (hfc.norm.pow 2)).mul
       (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
   have hftc : ∫ s in (-R)..0, g' s = ‖f x‖^4 - ‖f (x + (-R) • e3 j)‖^4 := by
     have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
       (λ s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
     simpa only [zero_smul, add_zero] using h
   have hpw : ∀ s:ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖ := λ s => by
     dsimp only [g']
     have hre : (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re ≤
         ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by
       calc (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
           ≤ ‖starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)‖ :=
             (le_abs_self _).trans (cA_ _)
         _ = ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by rw [nM_, cC_]
     calc 4 * ‖f (x + s • e3 j)‖^2 *
             (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
         ≤ 4 * ‖f (x + s • e3 j)‖^2 * (‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖) :=
           mL_ hre (by positivity)
       _ = 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖ := by ring
   have hmaj_cont : Continuous (λ s:ℝ=> 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) := by
     have hcl : Continuous (λ s:ℝ=> x + s • e3 j) :=
       continuous_const.add (continuous_id.smul continuous_const)
     exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
       (((v0_ hcd (e3 j)).continuous.comp hcl).norm)
   have hle_real : ‖f x‖^4 - ‖f (x + (-R) • e3 j)‖^4 ≤
       ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖ := by
     rw [← hftc]
     exact intervalIntegral.integral_mono_on (by linarith)
       (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
       (λ s _ => hpw s)
   calc ENNReal.ofReal (‖f x‖^4 - ‖f (x + (-R) • e3 j)‖^4)
       ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) :=
         oL_ hle_real
     _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) := by
         rw [intervalIntegral.integral_of_le (by linarith)]
     _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) :=
         oE_
           (hmaj_cont.integrableOn_Ioc)
           (aF_ λ _ => by positivity)
     _ ≤ ∫⁻ s:ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖^3 * ‖pdc j f (x + s • e3 j)‖) :=
         setLIntegral_le_lintegral _ _
 have hlim_zero : Tendsto (λ n:ℕ=> ‖f (x + (-(n:ℝ)) • e3 j)‖) atTop (𝓝 0) := by
   obtain ⟨C, hC⟩ := f.decay' 1 0
   have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n:ℝ) →
       ‖f (x + (-(n:ℝ)) • e3 j)‖ ≤ C / ((n:ℝ) - ‖x‖) := λ n hn => by
     have hdec := hC (x + (-(n:ℝ)) • e3 j)
     have hnorm_ge : (n:ℝ) - ‖x‖ ≤ ‖x + (-(n:ℝ)) • e3 j‖ := by
       have h1 : (n:ℝ) = ‖(-(n:ℝ)) • e3 j‖ := by
         rw [norm_smul, rA_, abs_neg, aO_ (Nat.cast_nonneg n), d2_, mul_one]
       have h2 : ‖(-(n:ℝ)) • e3 j‖ ≤ ‖x + (-(n:ℝ)) • e3 j‖ + ‖x‖ := by
         calc ‖(-(n:ℝ)) • e3 j‖ = ‖(x + (-(n:ℝ)) • e3 j) - x‖ := by congr 1; abel
           _ ≤ ‖x + (-(n:ℝ)) • e3 j‖ + ‖x‖ := norm_sub_le _ _
       linarith
     have hpos : 0 < (n:ℝ) - ‖x‖ := by linarith
     have hmul : ((n:ℝ) - ‖x‖) * ‖f (x + (-(n:ℝ)) • e3 j)‖ ≤ C := by
       have hdec' : ‖x + (-(n:ℝ)) • e3 j‖ * ‖f (x + (-(n:ℝ)) • e3 j)‖ ≤ C := by
         change ‖x + (-(n:ℝ)) • e3 j‖ * ‖f.toFun (x + (-(n:ℝ)) • e3 j)‖ ≤ C
         simpa only [pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
           LinearIsometryEquiv.norm_map] using hdec
       calc ((n:ℝ) - ‖x‖) * ‖f (x + (-(n:ℝ)) • e3 j)‖
           ≤ ‖x + (-(n:ℝ)) • e3 j‖ * ‖f (x + (-(n:ℝ)) • e3 j)‖ :=
             mR_ hnorm_ge (nN_ _)
         _ ≤ C := hdec'
     exact (le_div_iff₀' hpos).mpr hmul
   have hdiv0 : Tendsto (λ n:ℕ=> C / ((n:ℝ) - ‖x‖)) atTop (𝓝 0) :=
     tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
   refine squeeze_zero_norm' ?_ hdiv0
   filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
   rw [rQ_ (nN_ _)]
   exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
 have hsub_lim : Tendsto (λ n:ℕ=> ENNReal.ofReal (‖f x‖^4 - ‖f (x + (-(n:ℝ)) • e3 j)‖^4))
     atTop (𝓝 (ENNReal.ofReal (‖f x‖^4))) := by
   have h4 : Tendsto (λ n:ℕ=> ‖f x‖^4 - ‖f (x + (-(n:ℝ)) • e3 j)‖^4) atTop (𝓝 (‖f x‖^4)) := by
     simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
   exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
 exact le_of_tendsto hsub_lim (aF_ λ (n:ℕ) => hbound_R (n:ℝ) (Nat.cast_nonneg n))
lemma k4_ (f : SC_) :
   (∫⁻ x:R3, ENNReal.ofReal (‖f x‖^6)) ≤
     (∫⁻ x:R3, ENNReal.ofReal (4 * ‖f x‖^3 * ‖pdc 0 f x‖)) ^ (1/2:ℝ) *
     (∫⁻ x:R3, ENNReal.ofReal (4 * ‖f x‖^3 * ‖pdc 1 f x‖)) ^ (1/2:ℝ) *
     (∫⁻ x:R3, ENNReal.ofReal (4 * ‖f x‖^3 * ‖pdc 2 f x‖)) ^ (1/2:ℝ) := by
 have hcd : ContDiff ℝ ∞ (f : C3_) := f.smooth ⊤
 let G : Fin 3 -> R3 -> ℝ≥0∞ := λ j x => ENNReal.ofReal (4 * ‖f x‖^3 * ‖pdc j f x‖)
 have hG_meas : ∀ j:Fin 3, Measurable (G j) := λ j =>
   mO_
     (((continuous_const.mul (f.continuous.norm.pow 3)).mul
       ((v0_ hcd (e3 j)).continuous.norm)).measurable)
 let H0 : ℝ -> ℝ -> ℝ≥0∞ := λ b c => ∫⁻ a:ℝ, G 0 (mkR3 a b c)
 let H1 : ℝ -> ℝ -> ℝ≥0∞ := λ a c => ∫⁻ b:ℝ, G 1 (mkR3 a b c)
 let H2 : ℝ -> ℝ -> ℝ≥0∞ := λ a b => ∫⁻ c:ℝ, G 2 (mkR3 a b c)
 have hmk_meas : Measurable (λ p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
   r8_.symm.measurable
 have hH0_meas : Measurable (Function.uncurry H0) := by
   have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
     (hG_meas 0).comp (hmk_meas.comp
       (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
         (measurable_snd.comp measurable_fst))))
   exact hm.lintegral_prod_right'
 have hH1_meas : Measurable (Function.uncurry H1) := by
   have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
     (hG_meas 1).comp (hmk_meas.comp
       ((measurable_fst.comp measurable_fst).prodMk
         (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
   exact hm.lintegral_prod_right'
 have hH2_meas : Measurable (Function.uncurry H2) := by
   have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
     (hG_meas 2).comp (hmk_meas.comp
       ((measurable_fst.comp measurable_fst).prodMk
         ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
   exact hm.lintegral_prod_right'
 have hpt_bound : ∀ a b c:ℝ,
     ENNReal.ofReal (‖f (mkR3 a b c)‖^6) ≤
       H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ) := λ a b c => by
   have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ≤ H0 b c := by
     have h := u7_ f 0 (mkR3 a b c)
     refine h.trans (le_of_eq ?_)
     dsimp only [H0, G]
     have hrw : ∀ s:ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := λ s =>
       (h1_ a b c s).1.symm
     simp_rw [hrw]
     exact MeasureTheory.lintegral_add_left_eq_self (λ r:ℝ=> ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖^3 * ‖pdc 0 f (mkR3 r b c)‖)) a
   have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ≤ H1 a c := by
     have h := u7_ f 1 (mkR3 a b c)
     refine h.trans (le_of_eq ?_)
     dsimp only [H1, G]
     have hrw : ∀ s:ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := λ s =>
       (h1_ a b c s).2.1.symm
     simp_rw [hrw]
     exact MeasureTheory.lintegral_add_left_eq_self (λ r:ℝ=> ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖^3 * ‖pdc 1 f (mkR3 a r c)‖)) b
   have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ≤ H2 a b := by
     have h := u7_ f 2 (mkR3 a b c)
     refine h.trans (le_of_eq ?_)
     dsimp only [H2, G]
     have hrw : ∀ s:ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := λ s =>
       (h1_ a b c s).2.2.symm
     simp_rw [hrw]
     exact MeasureTheory.lintegral_add_left_eq_self (λ r:ℝ=> ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖^3 * ‖pdc 2 f (mkR3 a b r)‖)) c
   have hpow : ENNReal.ofReal (‖f (mkR3 a b c)‖^6) =
       ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ^ (1/2:ℝ) *
       ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ^ (1/2:ℝ) *
       ENNReal.ofReal (‖f (mkR3 a b c)‖^4) ^ (1/2:ℝ) := by
     rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
       <- ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
       show (1/2:ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num,
       oP2_ (by positivity) (by norm_num),
       <- rN_ ‖f (mkR3 a b c)‖ 4, <- rM_ (nN_ _)]
     congr 1
     rw [← rN_ ‖f (mkR3 a b c)‖ 6]
     congr 1; norm_num
   rw [hpow]
   exact mE_ (mE_ (eP_ h0 (by norm_num))
     (eP_ h1 (by norm_num))) (eP_ h2 (by norm_num))
 have hH0_tot : (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) = ∫⁻ x:R3, G 0 x := by
   rw [u5_ (G 0) (hG_meas 0)]
   have hm0 : Measurable (λ p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
     (hG_meas 0).comp (hmk_meas.comp
       ((measurable_fst.comp measurable_fst).prodMk
         ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
   have hm1 : AEMeasurable (Function.uncurry λ a b:ℝ=> ∫⁻ c:ℝ, G 0 (mkR3 a b c))
       (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
   rw [lintegral_lintegral_swap hm1]
   refine lG_ λ b => ?_
   have hm2 : AEMeasurable (Function.uncurry λ a c:ℝ=> G 0 (mkR3 a b c))
       (volume.prod volume) :=
     ((hG_meas 0).comp (hmk_meas.comp
       (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
   exact (lintegral_lintegral_swap hm2).symm
 have hH1_tot : (∫⁻ a:ℝ, ∫⁻ c:ℝ, H1 a c) = ∫⁻ x:R3, G 1 x := by
   rw [u5_ (G 1) (hG_meas 1)]
   refine lG_ λ a => ?_
   have hm2 : AEMeasurable (Function.uncurry λ b c:ℝ=> G 1 (mkR3 a b c))
       (volume.prod volume) :=
     ((hG_meas 1).comp (hmk_meas.comp
       (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
   exact (lintegral_lintegral_swap hm2).symm
 have hH2_tot : (∫⁻ a:ℝ, ∫⁻ b:ℝ, H2 a b) = ∫⁻ x:R3, G 2 x := by
   rw [u5_ (G 2) (hG_meas 2)]
 have hf6_m : Measurable (λ x:R3=> ENNReal.ofReal (‖f x‖^6)) :=
   mO_ (f.continuous.norm.pow 6).measurable
 rw [u5_ (λ x:R3=> ENNReal.ofReal (‖f x‖^6)) hf6_m]
 calc (∫⁻ a:ℝ, ∫⁻ b:ℝ, ∫⁻ c:ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖^6))
     ≤ ∫⁻ a:ℝ, ∫⁻ b:ℝ, ∫⁻ c:ℝ,
         H0 b c ^ (1/2:ℝ) * H1 a c ^ (1/2:ℝ) * H2 a b ^ (1/2:ℝ) :=
       lM_ λ a => lM_ λ b => lM_ λ c => hpt_bound a b c
   _ ≤ (∫⁻ b:ℝ, ∫⁻ c:ℝ, H0 b c) ^ (1/2:ℝ) *
       (∫⁻ a:ℝ, ∫⁻ c:ℝ, H1 a c) ^ (1/2:ℝ) *
       (∫⁻ a:ℝ, ∫⁻ b:ℝ, H2 a b) ^ (1/2:ℝ) :=
       l9_ hH0_meas hH1_meas hH2_meas
   _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]
lemma j0_ (f : SC_) :
   ∫ x:R3, ‖f x‖^6 ≤ 4096 * (∑ j:Fin 3, ∫ x:R3, ‖pdc j f x‖^2)^3 := by
 have hcd : ContDiff ℝ ∞ (f : C3_) := f.smooth ⊤
 let G : Fin 3 -> R3 -> ℝ≥0∞ := λ j x => ENNReal.ofReal (4 * ‖f x‖^3 * ‖pdc j f x‖)
 have hlw : (∫⁻ x:R3, ENNReal.ofReal (‖f x‖^6)) ≤
     (∫⁻ x:R3, G 0 x) ^ (1/2:ℝ) *
     (∫⁻ x:R3, G 1 x) ^ (1/2:ℝ) *
     (∫⁻ x:R3, G 2 x) ^ (1/2:ℝ) := k4_ f
 have hGj_le : ∀ j:Fin 3,
     (∫⁻ x:R3, G j x) ≤
       ENNReal.ofReal 4 *
         (∫⁻ x:R3, ENNReal.ofReal (‖f x‖^6)) ^ (1/2:ℝ) *
         (∫⁻ x:R3, ENNReal.ofReal (‖pdc j f x‖^2)) ^ (1/2:ℝ) := λ j => by
   have hrw : ∀ x:R3, G j x =
       ENNReal.ofReal 4 *
         (ENNReal.ofReal (‖f x‖^6) ^ (1/2:ℝ) * ENNReal.ofReal (‖pdc j f x‖^2) ^ (1/2:ℝ)) := λ x => by
     dsimp only [G]
     rw [oP2_ (by positivity) (by norm_num),
       oP2_ (by positivity) (by norm_num),
       <- oM_ (by positivity), <- oM_ (by positivity)]
     congr 1
     have h1 : (‖f x‖^6) ^ (1/2:ℝ) = ‖f x‖^3 := by
       rw [← rN_ ‖f x‖ 6, <- rM_ (nN_ _), <- rN_ ‖f x‖ 3]
       congr 1; norm_num
     have h2 : (‖pdc j f x‖^2) ^ (1/2:ℝ) = ‖pdc j f x‖ := by
       rw [← rN_ ‖pdc j f x‖ 2, <- rM_ (nN_ _)]
       norm_num
     rw [h1, h2]; ring
   simp_rw [hrw]
   rw [lC_ _ _ oT_, mul_assoc]
   exact mE_ le_rfl (l4_
     (mO_ (f.continuous.norm.pow 6).measurable).aemeasurable
     (mO_
       ((v0_ hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
 have hf6_int : Integrable (λ x:R3=> ‖f x‖^6) volume := s0_ f 6 (by norm_num)
 have hdu2_int : ∀ j:Fin 3, Integrable (λ x:R3=> ‖pdc j f x‖^2) volume := λ j =>
   s0_ (schwartzPdc j f) 2 (by norm_num)
 set I6 : ℝ := ∫ x:R3, ‖f x‖^6
 set D : Fin 3 -> ℝ := λ j => ∫ x:R3, ‖pdc j f x‖^2
 have hI6_nn : 0 ≤ I6 := iN_ λ _ => by positivity
 have hD_nn : ∀ j:Fin 3, 0 ≤ D j := λ j => iN_ λ _ => by positivity
 have hI6_eq : ∫⁻ x:R3, ENNReal.ofReal (‖f x‖^6) = ENNReal.ofReal I6 :=
   (oE_ hf6_int (aF_ λ _ => by positivity)).symm
 have hD_eq : ∀ j:Fin 3, ∫⁻ x:R3, ENNReal.ofReal (‖pdc j f x‖^2) = ENNReal.ofReal (D j) := λ j =>
   (oE_ (hdu2_int j) (aF_ λ _ => by positivity)).symm
 have hGj_real : ∀ j:Fin 3,
     (∫⁻ x:R3, G j x) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (2 * I6 ^ (1/4:ℝ) * D j ^ (1/4:ℝ)) := λ j => by
   have h := eP_ (hGj_le j) (show (0:ℝ) ≤ 1 / 2 by norm_num)
   rw [hI6_eq, hD_eq j] at h
   refine h.trans (le_of_eq ?_)
   rw [eM_ _ _ (by norm_num),
     eM_ _ _ (by norm_num),
     <- eR2_, <- eR2_,
     show (1/2:ℝ) * (1 / 2) = 1 / 4 by norm_num,
     oP2_ (by norm_num) (by norm_num),
     oP2_ hI6_nn (by norm_num),
     oP2_ (hD_nn j) (by norm_num),
     <- oM_ (by positivity), <- oM_ (by positivity)]
   congr 1
   have h4 : (4:ℝ) ^ (1/2:ℝ) = 2 := by
     rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, <- rM_ (by norm_num)]; norm_num
   rw [h4]
 have hcomb_enn : ENNReal.ofReal I6 ≤
     ENNReal.ofReal (8 * I6 ^ (3 / 4:ℝ) * (D 0 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ))) := by
   rw [← hI6_eq]
   calc (∫⁻ x:R3, ENNReal.ofReal (‖f x‖^6))
       ≤ (∫⁻ x:R3, G 0 x) ^ (1/2:ℝ) *
         (∫⁻ x:R3, G 1 x) ^ (1/2:ℝ) *
         (∫⁻ x:R3, G 2 x) ^ (1/2:ℝ) := hlw
     _ ≤ ENNReal.ofReal (2 * I6 ^ (1/4:ℝ) * D 0 ^ (1/4:ℝ)) *
         ENNReal.ofReal (2 * I6 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ)) *
         ENNReal.ofReal (2 * I6 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ)) :=
         mE_ (mE_ (hGj_real 0) (hGj_real 1)) (hGj_real 2)
     _ = _ := by
         rw [← oM_ (by positivity), <- oM_ (by positivity)]
         congr 1
         have hp3 : I6 ^ (1/4:ℝ) * I6 ^ (1/4:ℝ) * I6 ^ (1/4:ℝ) = I6 ^ (3 / 4:ℝ) := by
           rcases eq_or_lt_of_le hI6_nn with h0 | hpos
           · rw [← h0]; norm_num
           · rw [← rD_ hpos, <- rD_ hpos]; norm_num
         calc 2 * I6 ^ (1/4:ℝ) * D 0 ^ (1/4:ℝ) *
               (2 * I6 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ)) *
               (2 * I6 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ))
             = 8 * (I6 ^ (1/4:ℝ) * I6 ^ (1/4:ℝ) * I6 ^ (1/4:ℝ)) *
               (D 0 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ)) := by ring
           _ = _ := by rw [hp3]
 have hcomb : I6 ≤ 8 * I6 ^ (3 / 4:ℝ) * (D 0 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ)) := by
   have h := ENNReal.toReal_mono oT_ hcomb_enn
   rwa [ENNReal.toReal_ofReal hI6_nn, ENNReal.toReal_ofReal (by positivity)] at h
 have hI6_le_prod : I6 ≤ 4096 * (D 0 * D 1 * D 2) := by
   rcases eq_or_lt_of_le hI6_nn with h0 | hpos
   · rw [← h0]; positivity
   · have h14 : I6 ^ (1/4:ℝ) ≤ 8 * (D 0 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ)) := by
       have hmul : I6 ^ (1/4:ℝ) * I6 ^ (3 / 4:ℝ) = I6 := by
         rw [← rD_ hpos]; norm_num
       have hpos34 : 0 < I6 ^ (3 / 4:ℝ) := Real.rpow_pos_of_pos hpos _
       nlinarith [hcomb, hmul]
     have hpow4 := pL_ (by positivity) h14 4
     have h4_eq : ∀ y:ℝ, 0 ≤ y -> (y ^ (1/4:ℝ))^4 = y := λ y hy => by
       rw [← rN_ (y ^ (1/4:ℝ)) 4, <- rM_ hy]; norm_num
     calc I6 = (I6 ^ (1/4:ℝ))^4 := (h4_eq I6 hI6_nn).symm
       _ ≤ (8 * (D 0 ^ (1/4:ℝ) * D 1 ^ (1/4:ℝ) * D 2 ^ (1/4:ℝ)))^4 := hpow4
       _ = 4096 * ((D 0 ^ (1/4:ℝ))^4 * (D 1 ^ (1/4:ℝ))^4 * (D 2 ^ (1/4:ℝ))^4) := by ring
       _ = 4096 * (D 0 * D 1 * D 2) := by
           rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
 set S : ℝ := ∑ j:Fin 3, D j
 have hS_ge : ∀ j:Fin 3, D j ≤ S := λ j =>
   Finset.single_le_sum (λ i _ => hD_nn i) (mU_ j)
 have hprod_le : D 0 * D 1 * D 2 ≤ S^3 := by
   have hS_nn : 0 ≤ S := fS_ λ i _ => hD_nn i
   calc D 0 * D 1 * D 2 ≤ S * S * S :=
         mD_ (mD_ (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
     _ = S^3 := by ring
 exact hI6_le_prod.trans (mL_ hprod_le (by norm_num))
lemma j4_ {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
  ∫ x:R3, ‖g x‖^2 = ‖g‖^2 := by
 have hint : Integrable (λ x:R3=> ‖g x‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
 have hlint : ∫⁻ x:R3, ENNReal.ofReal (‖g x‖^2) = ENNReal.ofReal (∫ x:R3, ‖g x‖^2) :=
  (oE_ hint (aF_ λ _ => by positivity)).symm
 have hel : eLpNorm g 2 volume = (∫⁻ x:R3, ENNReal.ofReal (‖g x‖^2)) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  congr 1
  refine lG_ λ x => ?_
  rw [ENNReal.toReal_ofNat, <- ofReal_norm_eq_enorm (g x),
   oP2_ (nN_ _) (by norm_num), r2_]
 have hnorm : ‖g‖ = (∫ x:R3, ‖g x‖^2) ^ (1/2:ℝ) := by
  rw [Lp.norm_def, hel, hlint,
   oP2_ (iN_ λ _ => qN_ _) (by norm_num),
   ENNReal.toReal_ofReal (by positivity)]
 rw [hnorm, <- rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]
 norm_num
lemma e0_ {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
   {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
   (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
   {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j:Fin 3) :
   ∫ x:R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖^2 ≤ ‖v t₁ - v t₂‖^2 := by
 obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
 obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
 have hint_lhs : Integrable (λ x:R3=> ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖^2) volume := by
   have heq : (λ x:R3=> pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
       λ x => (schwartzPdc j (f₁ - f₂)) x := by
     ext x
     have hsub : (λ y:R3=> (f₁ - f₂) y) = λ y => s.u t₁ y - s.u t₂ y := by
       ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
     change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (λ y => (f₁ - f₂) y) x (e3 j)
     rw [hsub]
     have hd1 := (l1_ s ht₁).differentiable (by simp) x
     have hd2 := (l1_ s ht₂).differentiable (by simp) x
     rw [fderiv_fun_sub hd1 hd2]; rfl
   have heq2 : (λ x:R3=> ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖^2) =
       λ x => ‖(schwartzPdc j (f₁ - f₂)) x‖^2 := by
     ext x; rw [congrFun heq x]
   rw [heq2]
   exact s0_ (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
 have hint_rhs : Integrable (λ x:R3=> ‖(v t₁ - v t₂) x‖^2) volume :=
   (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
     (Lp.memLp (v t₁ - v t₂))
 rw [← j4_ (v t₁ - v t₂)]
 refine integral_mono_ae hint_lhs hint_rhs ?_
 filter_upwards [hv t₁ ht₁, hv t₂ ht₂, Lp.coeFn_sub (v t₁) (v t₂)] with x hx1 hx2 hsub
 have hle : ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ≤ ‖(v t₁ - v t₂) x‖ := by
   have heq : pdc j (s.u t₁) x - pdc j (s.u t₂) x = ((v t₁ - v t₂) x) (e3 j) := by
     dsimp only [pdc]
     rw [hx1, hx2, hsub, Pi.sub_apply, ContinuousLinearMap.sub_apply]
   rw [heq]
   calc ‖((v t₁ - v t₂) x) (e3 j)‖ ≤ ‖(v t₁ - v t₂) x‖ * ‖e3 j‖ :=
         ContinuousLinearMap.le_opNorm _ _
     _ = ‖(v t₁ - v t₂) x‖ := by rw [d2_, mul_one]
 exact pL_ (nN_ _) hle 2
end OMA.Energy3D
namespace OMA.LPToolkit
open MeasureTheory Set Filter Topology FourierTransform NLSCritical
open scoped ENNReal NNReal ContDiff
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev e3 (j:Fin 3) : R3 := EuclideanSpace.single j (1:ℝ)
noncomputable def v2_ (ξ:R3) : ℝ := Real.smoothTransition ((4 - ‖ξ‖^2) / 3)
noncomputable def h9_ (ξ:R3) : ℝ := v2_ ξ - v2_ ((2:ℝ) • ξ)
noncomputable def u4_ (ξ:R3) : ℝ := v2_ ((2:ℝ)⁻¹ • ξ) - v2_ ((4:ℝ) • ξ)
lemma t7_ (ξ:R3) : 0 ≤ v2_ ξ := Real.smoothTransition.nonneg _
lemma t8_ (ξ:R3) : v2_ ξ ≤ 1 := Real.smoothTransition.le_one _
lemma s6_ {ξ : R3} (h : ‖ξ‖ ≤ 1) : v2_ ξ = 1 := by
 apply Real.smoothTransition.one_of_one_le
 have hsq : ‖ξ‖^2 ≤ 1 := by nlinarith [nN_ ξ]
 linarith
lemma v8_ {ξ : R3} (h : 2 ≤ ‖ξ‖) : v2_ ξ = 0 := by
 apply Real.smoothTransition.zero_of_nonpos
 have hsq : 4 ≤ ‖ξ‖^2 := by nlinarith [nN_ ξ]
 linarith
lemma n9_ {ξ η : R3} (h : ‖ξ‖ ≤ ‖η‖) : v2_ η ≤ v2_ ξ := by
 apply Real.smoothTransition.monotone
 have hsq : ‖ξ‖^2 ≤ ‖η‖^2 := pL_ (nN_ ξ) h 2
 linarith
lemma n2_ {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (ξ:R3) :
  v2_ (M₁⁻¹ • ξ) ≤ v2_ (M₂⁻¹ • ξ) := by
 apply n9_
 rw [norm_smul, norm_smul, rQ_ (inv_nonneg.mpr (hM₁.trans_le hM₁₂).le),
  rQ_ (inv_nonneg.mpr hM₁.le)]
 exact mR_ (inv_anti₀ hM₁ hM₁₂) (nN_ ξ)
lemma f2_ (ξ:R3) : 0 ≤ h9_ ξ := by
 unfold h9_
 have h : v2_ ((2:ℝ) • ξ) ≤ v2_ ξ := by
  apply n9_
  rw [norm_smul, Real.norm_ofNat]
  linarith [nN_ ξ]
 linarith
lemma e8_ (ξ:R3) : h9_ ξ ≤ 1 := by
 unfold h9_
 linarith [t8_ ξ, t7_ ((2:ℝ) • ξ)]
lemma i7_ {ξ : R3} (h : ‖ξ‖ ≤ 1 / 2) : h9_ ξ = 0 := by
 unfold h9_
 have h1 : v2_ ξ = 1 := s6_ (by linarith)
 have h2 : v2_ ((2:ℝ) • ξ) = 1 := by
  apply s6_
  rw [norm_smul, Real.norm_ofNat]
  linarith
 linarith
lemma i8_ {ξ : R3} (h : 2 ≤ ‖ξ‖) : h9_ ξ = 0 := by
 unfold h9_
 have h1 : v2_ ξ = 0 := v8_ h
 have h2 : v2_ ((2:ℝ) • ξ) = 0 := by
  apply v8_
  rw [norm_smul, Real.norm_ofNat]
  linarith
 linarith
lemma f8_ {ξ : R3} (hlo : 1 / 2 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 2) : u4_ ξ = 1 := by
 unfold u4_
 have h1 : v2_ ((2:ℝ)⁻¹ • ξ) = 1 := by
  apply s6_
  rw [norm_smul, rQ_ (by positivity)]
  linarith
 have h2 : v2_ ((4:ℝ) • ξ) = 0 := by
  apply v8_
  rw [norm_smul, Real.norm_ofNat]
  linarith
 linarith
lemma p4_ {ξ : R3} (h : ‖ξ‖ ≤ 1 / 4) : u4_ ξ = 0 := by
 unfold u4_
 have h1 : v2_ ((2:ℝ)⁻¹ • ξ) = 1 := by
  apply s6_
  rw [norm_smul, rQ_ (by positivity)]
  linarith
 have h2 : v2_ ((4:ℝ) • ξ) = 1 := by
  apply s6_
  rw [norm_smul, Real.norm_ofNat]
  linarith
 linarith
lemma j2_ {ξ : R3} (h : 4 ≤ ‖ξ‖) : u4_ ξ = 0 := by
 unfold u4_
 have h1 : v2_ ((2:ℝ)⁻¹ • ξ) = 0 := by
  apply v8_
  rw [norm_smul, rQ_ (by positivity)]
  linarith
 have h2 : v2_ ((4:ℝ) • ξ) = 0 := by
  apply v8_
  rw [norm_smul, Real.norm_ofNat]
  linarith
 linarith
lemma h8_ (ξ:R3) : u4_ ξ * h9_ ξ = h9_ ξ := by
 by_cases hlo : ‖ξ‖ ≤ 1 / 2
 · rw [i7_ hlo, mul_zero]
 · by_cases hhi : 2 ≤ ‖ξ‖
   · rw [i8_ hhi, mul_zero]
   · rw [f8_ (by linarith) (by linarith), one_mul]
lemma m4_ : ContDiff ℝ ∞ (λ ξ:R3=> ‖ξ‖^2) := by
 have h : (λ ξ:R3=> ‖ξ‖^2) = λ ξ => inner ℝ ξ ξ := by
  ext ξ; exact (real_inner_self_eq_norm_sq ξ).symm
 rw [h]
 exact contDiff_id.inner ℝ contDiff_id
lemma i5_ : ContDiff ℝ ∞ v2_ := by
 unfold v2_
 exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub m4_).div_const 3)
lemma k7_ : HasCompactSupport v2_ := by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) 2) ?_
 intro ξ hξ
 rw [Function.mem_support] at hξ
 rw [Metric.mem_closedBall, dist_zero_right]
 by_contra hlt
 push_neg at hlt
 exact hξ (v8_ hlt.le)
lemma t1_ (c:ℝ) : ContDiff ℝ ∞ (λ ξ:R3=> v2_ (c • ξ)) :=
 i5_.comp (contDiff_const_smul c)
lemma o5_ {c : ℝ} (hc : c ≠ 0) :
  HasCompactSupport (λ ξ:R3=> v2_ (c • ξ)) := by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2 / |c|)) ?_
 intro ξ hξ
 rw [Function.mem_support] at hξ
 rw [Metric.mem_closedBall, dist_zero_right]
 by_contra hlt
 push_neg at hlt
 have h1 : 2 ≤ ‖c • ξ‖ := by
  rw [norm_smul, rA_]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have := (div_lt_iff₀ hcpos).mp hlt
  linarith
 exact hξ (v8_ h1)
noncomputable def r3_ {f : C3_} (hcs : HasCompactSupport f)
  (hcd : ContDiff ℝ ∞ f) : SC_ :=
 hcs.toSchwartzMap hcd
noncomputable def y1_ : SC_ :=
 r3_
  (k7_.comp_left Complex.ofReal_zero)
  (Complex.ofRealCLM.contDiff.comp i5_)
lemma q6_ (ξ:R3) : (y1_ : C3_) ξ = (v2_ ξ : ℂ) := rfl
noncomputable def x1_ (M:ℝ) (hM : 0 < M) : SC_ :=
 r3_
  ((o5_ (inv_ne_zero hM.ne')).comp_left Complex.ofReal_zero)
  (Complex.ofRealCLM.contDiff.comp (t1_ M⁻¹))
lemma w6_ (M:ℝ) (hM : 0 < M) (ξ:R3) :
  (x1_ M hM : C3_) ξ = (v2_ (M⁻¹ • ξ) : ℂ) := rfl
noncomputable def f7_ : SC_ :=
 y1_ - x1_ (1 / 2) (by positivity)
lemma n8_ (ξ:R3) : (f7_ : C3_) ξ = (h9_ ξ : ℂ) := by
 simp only [f7_, SchwartzMap.sub_apply, q6_, w6_,
  one_div, inv_inv, h9_, Complex.ofReal_sub]
noncomputable def w1_ (k:ℤ) : SC_ :=
 x1_ ((2:ℝ) ^ k) (by positivity) - x1_ ((2:ℝ) ^ (k - 1)) (by positivity)
lemma o1_ (k:ℤ) (ξ:R3) :
  (w1_ k : C3_) ξ =
   ((v2_ (((2:ℝ) ^ k)⁻¹ • ξ) - v2_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ):ℝ) : ℂ) := by
 simp only [w1_, SchwartzMap.sub_apply, w6_, Complex.ofReal_sub]
lemma k9_ (k:ℤ) (ξ:R3) :
  (w1_ k : C3_) ξ = (f7_ : C3_) (((2:ℝ) ^ k)⁻¹ • ξ) := by
 rw [o1_, n8_, h9_]
 congr 2
 rw [smul_smul]
 congr 1
 have h1 : (2:ℝ) ^ (k - 1) = (2:ℝ) ^ k / 2 := by
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
 rw [h1]; field_simp
noncomputable def u0_ : SC_ :=
 x1_ 2 (by positivity) - x1_ (1 / 4) (by positivity)
lemma q5_ (ξ:R3) : (u0_ : C3_) ξ = (u4_ ξ : ℂ) := by
 simp only [u0_, SchwartzMap.sub_apply, w6_,
  one_div, inv_inv, u4_, Complex.ofReal_sub]
noncomputable def z8_ (k:ℤ) : SC_ :=
 x1_ ((2:ℝ) ^ (k + 1)) (by positivity) - x1_ ((2:ℝ) ^ (k - 2)) (by positivity)
lemma t9_ (k:ℤ) (ξ:R3) :
   (z8_ k : C3_) ξ = (u0_ : C3_) (((2:ℝ) ^ k)⁻¹ • ξ) := by
 simp only [z8_, SchwartzMap.sub_apply, w6_, q5_, u4_,
   Complex.ofReal_sub]
 congr 2
 · rw [smul_smul]; congr 1
   rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]; field_simp
 · rw [smul_smul]; congr 1
   rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show ((2:ℝ) ^ (2:ℤ)) = 4 by norm_num]; field_simp
lemma q1_ (k:ℤ) (ξ:R3) :
  (z8_ k : C3_) ξ * (w1_ k : C3_) ξ = (w1_ k : C3_) ξ := by
 rw [t9_, k9_, q5_, n8_,
  <- Complex.ofReal_mul, h8_]
noncomputable def w9_ (j:Fin 3) (ξ:R3) : ℂ :=
 if ‖ξ‖ ≤ 1 / 8 then 0
 else (-Complex.I * (ξ j : ℂ) / (2 * Real.pi * ((‖ξ‖^2:ℝ) : ℂ))) * (u4_ ξ : ℂ)
lemma r7_ (j:Fin 3) {ξ : R3} (h : ‖ξ‖ ≤ 1 / 4) :
   w9_ j ξ = 0 := by
 unfold w9_
 split_ifs with h8
 · rfl
 · rw [p4_ h, Complex.ofReal_zero, mul_zero]
lemma l8_ (j:Fin 3) {ξ : R3} (h : 4 ≤ ‖ξ‖) :
   w9_ j ξ = 0 := by
 unfold w9_
 split_ifs with h8
 · rfl
 · rw [j2_ h, Complex.ofReal_zero, mul_zero]
lemma n3_ (j:Fin 3) : ContDiff ℝ ∞ (w9_ j) := by
 rw [contDiff_iff_contDiffAt]
 intro ξ
 by_cases h : ‖ξ‖ < 1 / 4
 · have hopen : IsOpen {η : R3 | ‖η‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const
   have hev : w9_ j =ᶠ[𝓝 ξ] (λ _ => (0 : ℂ)) := by
     filter_upwards [hopen.mem_nhds h] with η hη
     exact r7_ j hη.le
   exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
 · push_neg at h
   have hopen : IsOpen {η : R3 | 1 / 8 < ‖η‖} := isOpen_lt continuous_const continuous_norm
   have hξ8 : (1 / 8:ℝ) < ‖ξ‖ := by linarith
   have hev : w9_ j =ᶠ[𝓝 ξ]
       (λ η:R3=> (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖^2) * u4_ η:ℝ) : ℂ))) := by
     filter_upwards [hopen.mem_nhds hξ8] with η hη
     unfold w9_
     rw [if_neg (not_le.mpr hη)]
     push_cast; ring
   have hden_ne : (2 * Real.pi * ‖ξ‖^2:ℝ) ≠ 0 := by positivity
   have hcoord : ContDiff ℝ ∞ (λ η:R3=> η j) := (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff
   have hden : ContDiff ℝ ∞ (λ η:R3=> 2 * Real.pi * ‖η‖^2) :=
     contDiff_const.mul m4_
   have hfat : ContDiff ℝ ∞ u4_ :=
     (t1_ (2:ℝ)⁻¹).sub (t1_ 4)
   have hreal : ContDiffAt ℝ ∞ (λ η:R3=> η j / (2 * Real.pi * ‖η‖^2) * u4_ η) ξ :=
     (hcoord.contDiffAt.div hden.contDiffAt hden_ne).mul hfat.contDiffAt
   have hcd : ContDiffAt ℝ ∞
       (λ η:R3=> (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖^2) * u4_ η:ℝ) : ℂ))) ξ :=
     contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hreal)
   exact hcd.congr_of_eventuallyEq hev
lemma s3_ (j:Fin 3) : HasCompactSupport (w9_ j) := by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) 4) ?_
 intro ξ hξ
 rw [Function.mem_support] at hξ
 rw [Metric.mem_closedBall, dist_zero_right]
 by_contra hlt; push_neg at hlt
 exact hξ (l8_ j hlt.le)
noncomputable def r6_ (j:Fin 3) : SC_ :=
 r3_ (s3_ j) (n3_ j)
lemma g4_ (ξ:R3) :
   ∑ j:Fin 3, (r6_ j : C3_) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
     (u4_ ξ : ℂ) := by
 by_cases h : ‖ξ‖ ≤ 1 / 4
 · rw [p4_ h, Complex.ofReal_zero]
   exact Finset.sum_eq_zero λ j _ => by
     change w9_ j ξ * _ = 0
     rw [r7_ j h, zero_mul]
 · push_neg at h
   have h8 : ¬ ‖ξ‖ ≤ 1 / 8 := by linarith
   have hnorm_ne : ((‖ξ‖^2:ℝ) : ℂ) ≠ 0 := by
     have : (0:ℝ) < ‖ξ‖^2 := by positivity
     exact_mod_cast this.ne'
   have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
     have : (0:ℝ) < 2 * Real.pi := by positivity
     exact_mod_cast this.ne'
   have hterm : ∀ j:Fin 3,
       (r6_ j : C3_) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
         (((ξ j)^2:ℝ) : ℂ) / ((‖ξ‖^2:ℝ) : ℂ) * (u4_ ξ : ℂ) := λ j => by
     change w9_ j ξ * _ = _
     unfold w9_
     rw [if_neg h8]
     have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
     have hsq : ((‖ξ‖^2:ℝ) : ℂ) = (‖ξ‖ : ℂ)^2 := by push_cast; rfl
     have hsqj : (((ξ j)^2:ℝ) : ℂ) = (ξ j : ℂ)^2 := by push_cast; rfl
     rw [hsqj]
     field_simp [hnorm_ne, hpi_ne]
     linear_combination -(ξ j : ℂ)^2 * (u4_ ξ : ℂ) * hI
   simp_rw [hterm, <- Finset.sum_mul, <- Finset.sum_div]
   have hsum_sq : ∑ j:Fin 3, (((ξ j)^2:ℝ) : ℂ) = ((‖ξ‖^2:ℝ) : ℂ) := by
     rw [← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
     congr 1
     refine fC_ rfl λ j _ => by rw [rA_, sq_abs]
   rw [hsum_sq, div_self hnorm_ne, one_mul]
noncomputable def schwartzPdc (j:Fin 3) (f : SC_) : SC_ :=
 SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
lemma z3_ (j:Fin 3) (f : SC_) (x:R3) :
  (schwartzPdc j f : C3_) x = fderiv ℝ (f : C3_) x (e3 j) := rfl
lemma y9_ (j:Fin 3) (f : SC_) (ξ:R3) :
  fourier ((schwartzPdc j f : SC_) : C3_) ξ =
   (2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (f : C3_) ξ := by
 have hline : LineDeriv.lineDerivOp (e3 j) f = schwartzPdc j f := rfl
 have h := congr_arg (λ g : SC_ => g ξ) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j))
 rw [hline] at h
 have h1 : (fourier (schwartzPdc j f) : SC_) ξ =
   fourier ((schwartzPdc j f : SC_) : C3_) ξ :=
  congrFun (sF_ (schwartzPdc j f)) ξ
 have h2 : (inner ℝ ξ (e3 j):ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
 have htemp : Function.HasTemperateGrowth (λ y:R3=> inner ℝ y (e3 j)) :=
  ((innerSL ℝ).flip (e3 j)).hasTemperateGrowth
 rw [← h1, h]
 simp only [SchwartzMap.smul_apply, smul_eq_mul]
 rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (sF_ f) ξ, Complex.real_smul]
 ring
noncomputable def y6_ (m f : SC_) : SC_ :=
 fourierInv (SchwartzMap.smulLeftCLM ℂ (m : C3_) (fourier f))
lemma u1_ (m f : SC_) (x:R3) :
  (y6_ m f : C3_) x = fourierInv (λ ξ:R3=> m ξ * fourier (f : C3_) ξ) x := by
 unfold y6_
 rw [congrFun (sI_ _) x]
 refine congr_arg (λ h : C3_ => fourierInv h x) (funext λ ξ => ?_)
 rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
  congrFun (sF_ f) ξ]
lemma v5_ (m f : SC_) (ξ:R3) :
  fourier (y6_ m f : C3_) ξ = m ξ * fourier (f : C3_) ξ := by
 unfold y6_
 set g : SC_ := SchwartzMap.smulLeftCLM ℂ (m : C3_) (fourier f)
 have h1 : fourier ((fourierInv g : SC_) : C3_) ξ = g ξ := by
  rw [← congrFun (sF_ (fourierInv g)) ξ]
  exact congr_arg (λ h : SC_ => h ξ) (FourierTransform.fourier_fourierInv_eq g)
 rw [h1]
 change (SchwartzMap.smulLeftCLM ℂ (m : C3_) (fourier f)) ξ = _
 rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
  congrFun (sF_ f) ξ]
lemma l2_ (j:Fin 3) (m f : SC_) :
  schwartzPdc j (y6_ m f) = y6_ m (schwartzPdc j f) := by
 refine SchwartzMap.ext λ x => ?_
 have hF : ∀ ξ:R3, fourier ((schwartzPdc j (y6_ m f) : SC_) : C3_) ξ =
   fourier ((y6_ m (schwartzPdc j f) : SC_) : C3_) ξ := λ ξ => by
  rw [y9_, v5_, v5_, y9_]
  ring
 have hL : (fourierInv (fourier (schwartzPdc j (y6_ m f))) : SC_) x =
   (schwartzPdc j (y6_ m f)) x :=
  congr_arg (λ h : SC_ => h x) (FourierTransform.fourierInv_fourier_eq _)
 have hR : (fourierInv (fourier (y6_ m (schwartzPdc j f))) : SC_) x =
   (y6_ m (schwartzPdc j f)) x :=
  congr_arg (λ h : SC_ => h x) (FourierTransform.fourierInv_fourier_eq _)
 rw [← hL, <- hR, congrFun (sI_ _) x, congrFun (sI_ _) x,
  sF_, sF_]
 exact congr_arg (λ g : C3_ => fourierInv g x) (funext hF)
lemma v3_ (m f : SC_) (x:R3) :
   (y6_ m f : C3_) x = ∫ y:R3, fourierInv (m : C3_) (x - y) * (f : C3_) y := by
 rw [u1_]
 simp only [Real.fourierInv_eq, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
 have h1 : ∀ ξ:R3,
     (Real.fourierChar (inner ℝ ξ x) : ℂ) * (m ξ * ∫ y:R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y) =
     ∫ y:R3, ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y := λ ξ => by
   rw [← integral_const_mul, <- integral_const_mul]
   congr 1; ext y
   have hchar : (Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ) =
       (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) := by
     have hadd : inner ℝ ξ x + -inner ℝ y ξ = inner ℝ ξ (x - y) := by
       rw [inner_sub_right, real_inner_comm y ξ]; ring
     rw [← hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
   calc (Real.fourierChar (inner ℝ ξ x) : ℂ) * (m ξ * ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y))
       = ((Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ)) * m ξ * f y := by ring
     _ = (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ * f y := by rw [hchar]
 simp_rw [h1]
 have hint_prod : Integrable (Function.uncurry λ ξ y:R3=>
     ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y) (volume.prod volume) := by
   have hmaj : Integrable (Function.uncurry λ ξ y:R3=> ‖m ξ‖ * ‖f y‖) (volume.prod volume) :=
     m.integrable.norm.mul_prod f.integrable.norm
   refine hmaj.mono' ?_ (ae_of_all _ λ ⟨ξ, y⟩ => ?_)
   · have hcont : Continuous (λ p : R3 × R3 =>
         ((Real.fourierChar (inner ℝ p.1 (x - p.2)) : ℂ) * m p.1) * f p.2) := by
       fun_prop
     exact hcont.aestronglyMeasurable
   · change ‖((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y‖ ≤ ‖m ξ‖ * ‖f y‖
     rw [nM_, nM_, Circle.norm_coe, one_mul]
 rw [integral_integral_swap hint_prod]
 congr 1; ext y
 rw [integral_mul_const]
lemma v1_ (m : SC_) {M : ℝ} (hM : 0 < M) (z:R3) :
  fourierInv (λ ξ:R3=> (m : C3_) (M⁻¹ • ξ)) z =
   ((M^3:ℝ) : ℂ) * fourierInv (m : C3_) (M • z) := by
 simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
 have hsub : (∫ ξ:R3, (Real.fourierChar (inner ℝ ξ z) : ℂ) * m (M⁻¹ • ξ)) =
   (M^3:ℝ) • ∫ η:R3, (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η := by
  have hch := Measure.integral_comp_smul volume
   (λ η:R3=> (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η) M⁻¹
  have habs : |(M⁻¹ ^ Module.finrank ℝ R3)⁻¹| = M^3 := by
   have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
   rw [hfin, inv_pow, inv_inv, abs_of_pos (by positivity : 0 < M^3)]
  rw [habs] at hch
  rw [← hch]
  congr 1; ext ξ
  have hinner : inner ℝ (M⁻¹ • ξ) (M • z) = inner ℝ ξ z := by
   rw [inner_smul_left, inner_smul_right]; simp [hM.ne']
  rw [hinner]
 rw [hsub, Complex.real_smul]
lemma y4_ {K : C3_} {M p : ℝ} (hM : 0 < M) :
  ∫ z:R3, ‖((M^3:ℝ) : ℂ) * K (M • z)‖ ^ p =
   M ^ (3 * p - 3) * ∫ w:R3, ‖K w‖ ^ p := by
 have hch : ∫ z:R3, ‖K (M • z)‖ ^ p = (M^3)⁻¹ * ∫ w:R3, ‖K w‖ ^ p := by
  have h := Measure.integral_comp_smul volume (λ w:R3=> ‖K w‖ ^ p) M
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have habs : |(M^3)⁻¹| = (M^3)⁻¹ := abs_of_pos (by positivity)
  simpa only [habs] using h
 have hfun : (λ z:R3=> ‖((M^3:ℝ) : ℂ) * K (M • z)‖ ^ p) =
   λ z:R3=> (M^3) ^ p * ‖K (M • z)‖ ^ p := by
  ext z
  rw [nM_, cR_, rQ_ (by positivity),
   rU_ (by positivity) (nN_ _)]
 rw [hfun, integral_const_mul, hch, <- mul_assoc]
 congr 1
 have h1 : (M^3) ^ p = M ^ (3 * p) := by
  rw [← rN_ M 3, <- rM_ hM.le]; simp
 have h2 : (M^3)⁻¹ = M ^ (-3:ℝ) := by
  rw [← rN_ M 3, <- Real.rpow_neg hM.le]; simp
 rw [h1, h2, <- rD_ hM]
 rfl
lemma m0_ {K g : R3 -> ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
   (hK : Measurable K) (hg : Measurable g) :
   ∫⁻ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ p ≤
     (∫⁻ z:R3, K z) ^ p * ∫⁻ y:R3, (g y) ^ p := by
 have hp0 : 0 < p := by linarith
 have hK_shift : ∀ x:R3, ∫⁻ y:R3, K (x - y) = ∫⁻ z:R3, K z := λ x =>
   lintegral_sub_left_eq_self K x
 have hpt : ∀ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ p ≤
     (∫⁻ z:R3, K z) ^ (p - 1) * ∫⁻ y:R3, K (x - y) * (g y) ^ p := λ x => by
   by_cases hp1 : p = 1
   · subst hp1; simp
   · have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
     set q : ℝ := p / (p - 1)
     have hconj : p.HolderConjugate q := by
       rw [rH_]
       refine ⟨hpgt, ?_⟩
       dsimp only [q]
       field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
       ring
     have hKx : AEMeasurable (λ y:R3=> K (x - y)) volume :=
       (hK.comp (measurable_const.sub measurable_id)).aemeasurable
     have h1 : (∫⁻ y:R3, K (x - y) * g y) =
         ∫⁻ y:R3, (K (x - y) ^ (1 / p) * g y) * (K (x - y) ^ (1 / q)) := by
       refine lG_ λ y => ?_
       have hq0 : 0 ≤ 1 / q := by have := hconj.symm.pos; positivity
       rw [mul_right_comm, <- ENNReal.rpow_add_of_nonneg (x := K (x - y)) (1 / p) (1 / q) (by positivity) hq0]
       simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
     rw [h1]
     have hhold := lH_ volume hconj
       ((hKx.pow_const (1 / p)).mul hg.aemeasurable) (hKx.pow_const (1 / q))
     simp only [Pi.mul_apply] at hhold
     have hA : (∫⁻ y:R3, (K (x - y) ^ (1 / p) * g y) ^ p) = ∫⁻ y:R3, K (x - y) * (g y) ^ p := by
       refine lG_ λ y => ?_
       rw [eM_ _ _ hp0.le, <- eR2_, one_div_mul_cancel hp0.ne',
         ENNReal.rpow_one]
     have hB : (∫⁻ y:R3, (K (x - y) ^ (1 / q)) ^ q) = ∫⁻ z:R3, K z := by
       rw [← hK_shift x]
       refine lG_ λ y => ?_
       rw [← eR2_, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
     rw [hA, hB] at hhold
     have hpow := eP_ hhold hp0.le
     rw [eM_ _ _ hp0.le, <- eR2_, <- eR2_] at hpow
     have hp1' : 1 / p * p = 1 := by field_simp [hp0.ne']
     have hqp : 1 / q * p = p - 1 := by dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
     rw [hp1', ENNReal.rpow_one, hqp, mul_comm] at hpow
     exact hpow
 have hmeas_prod : Measurable (λ r : R3 × R3 => K (r.1 - r.2) * (g r.2) ^ p) :=
   (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const p)
 calc ∫⁻ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ p
     ≤ ∫⁻ x:R3, (∫⁻ z:R3, K z) ^ (p - 1) * ∫⁻ y:R3, K (x - y) * (g y) ^ p :=
       lM_ hpt
   _ = (∫⁻ z:R3, K z) ^ (p - 1) * ∫⁻ x:R3, ∫⁻ y:R3, K (x - y) * (g y) ^ p :=
       lintegral_const_mul _ (hmeas_prod.lintegral_prod_right')
   _ = (∫⁻ z:R3, K z) ^ (p - 1) * ∫⁻ y:R3, ∫⁻ x:R3, K (x - y) * (g y) ^ p := by
       congr 1; exact lintegral_lintegral_swap hmeas_prod.aemeasurable
   _ = (∫⁻ z:R3, K z) ^ (p - 1) * ∫⁻ y:R3, (∫⁻ z:R3, K z) * (g y) ^ p := by
       congr 1; refine lG_ λ y => ?_
       have hm : Measurable (λ x:R3=> K (x - y)) := hK.comp (measurable_id.sub_const y)
       rw [lintegral_mul_const (g y ^ p) hm, lintegral_sub_right_eq_self K y]
   _ = (∫⁻ z:R3, K z) ^ (p - 1) * ((∫⁻ z:R3, K z) * ∫⁻ y:R3, (g y) ^ p) := by
       congr 1; exact lintegral_const_mul _ (hg.pow_const p)
   _ = (∫⁻ z:R3, K z) ^ p * ∫⁻ y:R3, (g y) ^ p := by
       rw [← mul_assoc]
       congr 1
       have h1 : (∫⁻ z:R3, K z) ^ (p - 1) * (∫⁻ z:R3, K z) =
           (∫⁻ z:R3, K z) ^ (p - 1) * (∫⁻ z:R3, K z) ^ (1:ℝ) := by rw [ENNReal.rpow_one]
       rw [h1, <- ENNReal.rpow_add_of_nonneg (x := ∫⁻ z:R3, K z) (p - 1) 1 (by linarith) zero_le_one]
       congr 1; ring
lemma d0_ {K g : C3_} {p : ℝ} (hp : 1 ≤ p)
   (hK : Integrable K volume) (hKm : Measurable K)
   (hg : Integrable (λ y => ‖g y‖ ^ p) volume) (hgm : Measurable g)
   (hconv_m : AEStronglyMeasurable (λ x:R3=> ∫ y:R3, K (x - y) * g y) volume) :
   Integrable (λ x:R3=> ‖∫ y:R3, K (x - y) * g y‖ ^ p) volume ∧
   ∫ x:R3, ‖∫ y:R3, K (x - y) * g y‖ ^ p ≤
     (∫ z:R3, ‖K z‖) ^ p * ∫ y:R3, ‖g y‖ ^ p := by
 have hp0 : 0 < p := by linarith
 have h1 := m0_ hp hKm.enorm hgm.enorm
 have hK_eq : ∫⁻ z:R3, ‖K z‖ₑ = ENNReal.ofReal (∫ z:R3, ‖K z‖) := by
   rw [ofReal_integral_norm_eq_lintegral_enorm hK]
 have hg_eq : ∫⁻ y:R3, ‖g y‖ₑ ^ p = ENNReal.ofReal (∫ y:R3, ‖g y‖ ^ p) := by
   rw [oE_ hg (ae_of_all _ λ _ => by positivity)]
   refine lG_ λ y => ?_
   rw [← ofReal_norm_eq_enorm, <- oP2_ (nN_ _) hp0.le]
 have hle_lin : ∫⁻ x:R3, ‖∫ y:R3, K (x - y) * g y‖ₑ ^ p ≤
     ENNReal.ofReal ((∫ z:R3, ‖K z‖) ^ p * ∫ y:R3, ‖g y‖ ^ p) := by
   calc ∫⁻ x:R3, ‖∫ y:R3, K (x - y) * g y‖ₑ ^ p
       ≤ ∫⁻ x:R3, (∫⁻ y:R3, ‖K (x - y)‖ₑ * ‖g y‖ₑ) ^ p := by
         refine lM_ λ x => eP_ ?_ hp0.le
         refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
         refine lG_ λ y => enorm_mul _ _
     _ ≤ (∫⁻ z:R3, ‖K z‖ₑ) ^ p * ∫⁻ y:R3, ‖g y‖ₑ ^ p := h1
     _ = ENNReal.ofReal ((∫ z:R3, ‖K z‖) ^ p * ∫ y:R3, ‖g y‖ ^ p) := by
         rw [hK_eq, hg_eq, oM_ (by positivity),
           oP2_ (iN_ λ _ => nN_ _) hp0.le]
 have hint : Integrable (λ x:R3=> ‖∫ y:R3, K (x - y) * g y‖ ^ p) volume := by
   refine ⟨(hconv_m.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
   rw [HasFiniteIntegral]
   have hEq : (λ x:R3=> ‖‖∫ y:R3, K (x - y) * g y‖ ^ p‖ₑ) =
       λ x:R3=> ‖∫ y:R3, K (x - y) * g y‖ₑ ^ p := by
     ext x
     rw [Real.enorm_eq_ofReal (by positivity), <- ofReal_norm_eq_enorm,
       <- oP2_ (nN_ _) hp0.le]
   rw [hEq]
   exact lt_of_le_of_lt hle_lin ENNReal.ofReal_lt_top
 refine ⟨hint, ?_⟩
 rw [← oI_ (by positivity)]
 rw [oE_ hint (ae_of_all _ λ _ => by positivity)]
 have hEq : (λ x:R3=> ENNReal.ofReal (‖∫ y:R3, K (x - y) * g y‖ ^ p)) =
     λ x:R3=> ‖∫ y:R3, K (x - y) * g y‖ₑ ^ p := by
   ext x
   rw [← ofReal_norm_eq_enorm, <- oP2_ (nN_ _) hp0.le]
 rw [hEq]
 exact hle_lin
lemma x7_ {K g : R3 -> ℝ≥0∞} {p q r : ℝ}
   (hp : 1 ≤ p) (hpq : p ≤ q) (hhr : 1 / r = 1 + 1 / q - 1 / p)
   (hK : Measurable K) (hg : Measurable g) :
   (∫⁻ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ q) ^ (1 / q) ≤
     (∫⁻ z:R3, (K z) ^ r) ^ (1 / r) * (∫⁻ y:R3, (g y) ^ p) ^ (1 / p) := by
 have hp0 : 0 < p := by linarith
 have hq0 : 0 < q := by linarith
 by_cases hpeq : p = q
 · subst hpeq
   have hr1 : r = 1 := by
     have h1 : 1 / r = 1 := by linarith
     rw [one_div] at h1; exact inv_eq_one.mp h1
   subst hr1
   simp only [ENNReal.rpow_one, div_self (by norm_num : (1:ℝ) ≠ 0)]
   have h1 := eP_ (m0_ hp hK hg) (by positivity : 0 ≤ 1 / p)
   rw [eM_ _ _ (by positivity), <- eR2_,
     mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
   exact h1
 · have hpltq : p < q := lt_of_le_of_ne hpq hpeq
   have hr_inv_pos : 0 < 1 / r := by
     have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
     have : 0 < 1 / q := by positivity
     linarith
   have hr0 : 0 < r := by
     have := inv_pos.mpr hr_inv_pos; simpa [one_div] using this
   have hr_le_q : r ≤ q := by
     have : 1 / q ≤ 1 / r := by
       have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
       linarith
     exact (one_div_le_one_div hq0 hr0).mp this
   have hq1 : 1 < q := lt_of_le_of_lt hp hpltq
   set q' : ℝ := q / (q - 1)
   have hconj_q : q.HolderConjugate q' := by
     rw [rH_]
     refine ⟨hq1, ?_⟩
     dsimp only [q']; field_simp [hq0.ne', show q - 1 ≠ 0 by linarith]; ring
   have hq'_pos : 0 < q' := hconj_q.symm.pos
   have h1pq : 0 < 1 / p - 1 / q := sub_pos.mpr ((one_div_lt_one_div hq0 hp0).mpr hpltq)
   have h1p : 0 ≤ 1 - 1 / p := by
     have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
     linarith
   have hqq' : 1 / q + 1 / q' = 1 := by
     simpa [one_div] using hconj_q.inv_add_inv_eq_one
   have hsum_inv : (1 - 1 / p) + (1 / p - 1 / q) = 1 / q' := by linarith
   have hK_shift : ∀ x:R3, ∫⁻ y:R3, (K (x - y)) ^ r = ∫⁻ z:R3, (K z) ^ r := λ x =>
     lintegral_sub_left_eq_self (λ z => (K z) ^ r) x
   have hpt : ∀ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ q ≤
       (∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) *
       (∫⁻ z:R3, (K z) ^ r) ^ (q * (1 - 1 / p)) *
       (∫⁻ y:R3, (g y) ^ p) ^ (q * (1 / p - 1 / q)) := λ x => by
     have hKx : AEMeasurable (λ y:R3=> K (x - y)) volume :=
       (hK.comp (measurable_const.sub measurable_id)).aemeasurable
     have hsplit : ∀ y:R3, K (x - y) * g y =
         (K (x - y) ^ (r / q) * g y ^ (p / q)) *
         (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) := λ y => by
       have hKe : r / q + r * (1 - 1 / p) = 1 := by
         have : r / q + r * (1 - 1 / p) = r * (1 + 1 / q - 1 / p) := by ring
         rw [this, <- hhr]; field_simp [hr0.ne']
       have hge : p / q + p * (1 / p - 1 / q) = 1 := by
         field_simp [hp0.ne', hq0.ne']; ring
       have h1 : K (x - y) = K (x - y) ^ (r / q) * K (x - y) ^ (r * (1 - 1 / p)) := by
         rw [← ENNReal.rpow_add_of_nonneg (x := K (x - y)) (r / q) (r * (1 - 1 / p)) (by positivity) (by positivity),
           hKe, ENNReal.rpow_one]
       have h2 : g y = g y ^ (p / q) * g y ^ (p * (1 / p - 1 / q)) := by
         rw [← ENNReal.rpow_add_of_nonneg (x := g y) (p / q) (p * (1 / p - 1 / q)) (by positivity) (by positivity),
           hge, ENNReal.rpow_one]
       conv_lhs => rw [h1, h2]
       ring
     simp_rw [hsplit]
     have hH1 := lH_ volume hconj_q
       ((hKx.pow_const (r / q)).mul (hg.aemeasurable.pow_const (p / q)))
       ((hKx.pow_const (r * (1 - 1 / p))).mul (hg.aemeasurable.pow_const (p * (1 / p - 1 / q))))
     simp only [Pi.mul_apply] at hH1
     have hA : ∫⁻ y:R3, (K (x - y) ^ (r / q) * g y ^ (p / q)) ^ q =
         ∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p := by
       refine lG_ λ y => ?_
       rw [eM_ _ _ hq0.le, <- eR2_, <- eR2_,
         div_mul_cancel₀ _ hq0.ne', div_mul_cancel₀ _ hq0.ne']
     have hB : (∫⁻ y:R3, (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ^ q') ^ (1 / q') ≤
         (∫⁻ z:R3, (K z) ^ r) ^ (1 - 1 / p) * (∫⁻ y:R3, (g y) ^ p) ^ (1 / p - 1 / q) := by
       by_cases hp1 : p = 1
       · subst hp1
         simp only [div_one, sub_self, mul_zero, ENNReal.rpow_zero, one_mul]
         have h1 : (1 - 1 / q) * q' = 1 := by
           have : 1 - 1 / q = 1 / q' := by linarith
           rw [this, one_div_mul_cancel hq'_pos.ne']
         have hB1 : ∫⁻ y:R3, (g y ^ (1 - 1 / q)) ^ q' = ∫⁻ y:R3, (g y) ^ (1:ℝ) := by
           refine lG_ λ y => ?_
           rw [← eR2_, h1]
         rw [hB1, show (1 - 1 / q:ℝ) = 1 / q' by linarith]
       · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
         have h1p_pos : 0 < 1 - 1 / p := by
           have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp_gt1
           linarith
         set α : ℝ := (1 / q') / (1 - 1 / p)
         set β : ℝ := (1 / q') / (1 / p - 1 / q)
         have hconj_ab : α.HolderConjugate β := by
           rw [rH_]
           have hα1 : 1 < α := by dsimp only [α]; rw [one_lt_div h1p_pos]; linarith
           refine ⟨hα1, ?_⟩
           dsimp only [α, β]
           rw [inv_div, inv_div, <- add_div, hsum_inv, div_self (by positivity)]
         have hB0 : ∫⁻ y:R3, (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ^ q' =
             ∫⁻ y:R3, (K (x - y) ^ (r * (1 - 1 / p) * q')) * (g y ^ (p * (1 / p - 1 / q) * q')) := by
           refine lG_ λ y => ?_
           rw [eM_ _ _ hq'_pos.le, <- eR2_, <- eR2_]
         rw [hB0]
         have hH2 := lH_ volume hconj_ab
           (hKx.pow_const (r * (1 - 1 / p) * q')) (hg.aemeasurable.pow_const (p * (1 / p - 1 / q) * q'))
         have hB1 : ∫⁻ y:R3, (K (x - y) ^ (r * (1 - 1 / p) * q')) ^ α = ∫⁻ z:R3, (K z) ^ r := by
           rw [← hK_shift x]
           refine lG_ λ y => ?_
           rw [← eR2_]
           congr 1; dsimp only [α]; field_simp [hq'_pos.ne', h1p_pos.ne']
         have hB2 : ∫⁻ y:R3, (g y ^ (p * (1 / p - 1 / q) * q')) ^ β = ∫⁻ y:R3, (g y) ^ p := by
           refine lG_ λ y => ?_
           rw [← eR2_]
           congr 1; dsimp only [β]; field_simp [hq'_pos.ne', h1pq.ne']
         rw [hB1, hB2] at hH2
         have hH2' := eP_ hH2 (by positivity : 0 ≤ 1 / q')
         rw [eM_ _ _ (by positivity), <- eR2_, <- eR2_] at hH2'
         have he1 : 1 / α * (1 / q') = 1 - 1 / p := by dsimp only [α]; field_simp [hq'_pos.ne', h1p_pos.ne']
         have he2 : 1 / β * (1 / q') = 1 / p - 1 / q := by dsimp only [β]; field_simp [hq'_pos.ne', h1pq.ne']
         rw [he1, he2] at hH2'
         exact hH2'
     rw [hA] at hH1
     have hH3 : ∫⁻ y:R3, K (x - y) ^ (r / q) * g y ^ (p / q) *
           (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ≤
         (∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) ^ (1 / q) *
           ((∫⁻ z:R3, (K z) ^ r) ^ (1 - 1 / p) * (∫⁻ y:R3, (g y) ^ p) ^ (1 / p - 1 / q)) :=
       hH1.trans (mul_le_mul_right hB _)
     have hpow := eP_ hH3 hq0.le
     rw [eM_ _ _ hq0.le, eM_ _ _ hq0.le,
       <- eR2_, <- eR2_, <- eR2_,
       one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
     have hrew : (∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) *
         ((∫⁻ z:R3, (K z) ^ r) ^ ((1 - 1 / p) * q) * (∫⁻ y:R3, (g y) ^ p) ^ ((1 / p - 1 / q) * q)) =
         (∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) *
         (∫⁻ z:R3, (K z) ^ r) ^ (q * (1 - 1 / p)) *
         (∫⁻ y:R3, (g y) ^ p) ^ (q * (1 / p - 1 / q)) := by
       rw [mul_comm (1 - 1 / p) q, mul_comm (1 / p - 1 / q) q, mul_assoc]
     exact hpow.trans_eq hrew
   have hmeas_prod : Measurable (λ w : R3 × R3 => (K (w.1 - w.2)) ^ r * (g w.2) ^ p) :=
     ((hK.comp (measurable_fst.sub measurable_snd)).pow_const r).mul ((hg.comp measurable_snd).pow_const p)
   have hint_q : ∫⁻ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ q ≤
       (∫⁻ z:R3, (K z) ^ r) ^ (q / r) * (∫⁻ y:R3, (g y) ^ p) ^ (q / p) := by
     have hswap : ∫⁻ x:R3, ∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p =
         (∫⁻ z:R3, (K z) ^ r) * ∫⁻ y:R3, (g y) ^ p := by
       rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
       have hinner : ∀ y:R3, ∫⁻ x:R3, (K (x - y)) ^ r * (g y) ^ p =
           (∫⁻ z:R3, (K z) ^ r) * (g y) ^ p := λ y => by
         have hm : Measurable (λ x:R3=> (K (x - y)) ^ r) :=
           (hK.comp (measurable_id.sub_const y)).pow_const r
         rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self (λ z => (K z) ^ r) y]
       simp_rw [hinner]
       exact lintegral_const_mul _ (hg.pow_const p)
     calc ∫⁻ x:R3, (∫⁻ y:R3, K (x - y) * g y) ^ q
         ≤ ∫⁻ x:R3, (∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) *
             ((∫⁻ z:R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y:R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
           lM_ λ x => by rw [← mul_assoc]; exact hpt x
       _ = (∫⁻ x:R3, ∫⁻ y:R3, (K (x - y)) ^ r * (g y) ^ p) *
             ((∫⁻ z:R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y:R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
           lintegral_mul_const _ hmeas_prod.lintegral_prod_right'
       _ = ((∫⁻ z:R3, (K z) ^ r) * (∫⁻ z:R3, (K z) ^ r) ^ (q * (1 - 1 / p))) *
             ((∫⁻ y:R3, (g y) ^ p) * (∫⁻ y:R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) := by
           rw [hswap]; ring
       _ = (∫⁻ z:R3, (K z) ^ r) ^ (q / r) * (∫⁻ y:R3, (g y) ^ p) ^ (q / p) := by
           have hmul : ∀ a : ℝ≥0∞, ∀ s:ℝ, 0 ≤ s -> a * a ^ s = a ^ (1 + s) := λ a s hs => by
             conv_lhs => lhs; rw [← ENNReal.rpow_one a]
             exact (ENNReal.rpow_add_of_nonneg (x := a) 1 s zero_le_one hs).symm
           congr 1
           · rw [hmul _ _ (by positivity)]
             congr 1
             have : 1 + q * (1 - 1 / p) = q * (1 + 1 / q - 1 / p) := by field_simp [hq0.ne']; ring
             rw [this, <- hhr]; ring
           · rw [hmul _ _ (by positivity)]
             congr 1; field_simp [hp0.ne', hq0.ne']; ring
   have hfin := eP_ hint_q (by positivity : 0 ≤ 1 / q)
   rw [eM_ _ _ (by positivity), <- eR2_, <- eR2_] at hfin
   have he1 : q / r * (1 / q) = 1 / r := by field_simp [hq0.ne', hr0.ne']
   have he2 : q / p * (1 / q) = 1 / p := by field_simp [hq0.ne', hp0.ne']
   rw [he1, he2] at hfin
   exact hfin
noncomputable def z9_ (M:ℝ) (hM : 0 < M) (f : SC_) : SC_ :=
 y6_ (x1_ M hM) f
noncomputable def z2_ (M:ℝ) (hM : 0 < M) (f : SC_) : SC_ :=
 f - z9_ M hM f
noncomputable def z4_ (k:ℤ) (f : SC_) : SC_ :=
 y6_ (w1_ k) f
lemma d3_ (M:ℝ) (hM : 0 < M) (f : SC_) (x:R3) :
  (z9_ M hM f : C3_) x =
   fourierInv (λ ξ:R3=> ((v2_ (M⁻¹ • ξ):ℝ) : ℂ) * fourier (f : C3_) ξ) x :=
 u1_ (x1_ M hM) f x
lemma v9_ (M:ℝ) (hM : 0 < M) (f : SC_) (ξ:R3) :
  fourier (z9_ M hM f : C3_) ξ = ((v2_ (M⁻¹ • ξ):ℝ) : ℂ) * fourier (f : C3_) ξ :=
 v5_ (x1_ M hM) f ξ
lemma fourier_P_gtS (M:ℝ) (hM : 0 < M) (f : SC_) (ξ:R3) :
  fourier (z2_ M hM f : C3_) ξ = ((1 - v2_ (M⁻¹ • ξ):ℝ) : ℂ) * fourier (f : C3_) ξ := by
 have hsub : (fourier (z2_ M hM f) : SC_) ξ =
   (fourier f : SC_) ξ - (fourier (z9_ M hM f) : SC_) ξ := by
  change (SchwartzMap.fourierTransformCLM ℂ (f - z9_ M hM f)) ξ = _
  rw [map_sub]; rfl
 rw [← congrFun (sF_ (z2_ M hM f)) ξ, hsub,
  congrFun (sF_ f) ξ, congrFun (sF_ (z9_ M hM f)) ξ,
  v9_]
 push_cast; ring
lemma e6_ (k:ℤ) (f : SC_) (ξ:R3) :
  fourier (z4_ k f : C3_) ξ =
   ((v2_ (((2:ℝ) ^ k)⁻¹ • ξ) - v2_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ):ℝ) : ℂ) *
    fourier (f : C3_) ξ := by
 rw [z4_, v5_, o1_]
lemma k2_ (k:ℤ) (f : SC_) :
  z4_ k f = y6_ (z8_ k) (z4_ k f) := by
 refine SchwartzMap.ext λ x => ?_
 have h1 : (y6_ (z8_ k) (z4_ k f) : C3_) x =
   fourierInv (λ ξ:R3=> (z8_ k : C3_) ξ * fourier (z4_ k f : C3_) ξ) x :=
  u1_ _ _ x
 rw [h1, z4_, u1_]
 refine congr_arg (λ g : C3_ => fourierInv g x) (funext λ ξ => ?_)
 rw [v5_, <- mul_assoc, q1_]
lemma j6_ {m n : ℤ} (hmn : m ≤ n) (f : SC_) (x:R3) :
   (z9_ ((2:ℝ) ^ n) (by positivity) f : C3_) x -
   (z9_ ((2:ℝ) ^ m) (by positivity) f : C3_) x =
   ∑ k ∈ Finset.Ioc m n, (z4_ k f : C3_) x := by
 have hsum : z9_ ((2:ℝ) ^ n) (by positivity) f - z9_ ((2:ℝ) ^ m) (by positivity) f =
     ∑ k ∈ Finset.Ioc m n, z4_ k f := by
   have htele : x1_ ((2:ℝ) ^ n) (by positivity) - x1_ ((2:ℝ) ^ m) (by positivity) =
       ∑ k ∈ Finset.Ioc m n, w1_ k := by
     refine SchwartzMap.ext λ ξ => ?_
     change (v2_ (((2:ℝ) ^ n)⁻¹ • ξ) : ℂ) - (v2_ (((2:ℝ) ^ m)⁻¹ • ξ) : ℂ) =
       (∑ k ∈ Finset.Ioc m n, w1_ k : SC_) ξ
     rw [SchwartzMap.sum_apply]
     have hterm : ∀ k : ℤ, (w1_ k : C3_) ξ =
         (v2_ (((2:ℝ) ^ k)⁻¹ • ξ) : ℂ) - (v2_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ) : ℂ) := λ k => by
       rw [o1_]; push_cast; rfl
     simp_rw [hterm]
     have htele_int : ∀ (g : ℤ -> ℂ) (d:ℕ),
         ∑ k ∈ Finset.Ioc m (m + (d:ℤ)), (g k - g (k - 1)) = g (m + (d:ℤ)) - g m := λ g d => by
       induction d with
       | zero => simp
       | succ d ih =>
         have hset : Finset.Ioc m (m + ((d + 1:ℕ):ℤ)) =
             insert (m + (d:ℤ) + 1) (Finset.Ioc m (m + (d:ℤ))) := by
           ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
         rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
         have hcast : m + ((d + 1:ℕ):ℤ) = m + (d:ℤ) + 1 := by omega
         rw [hcast, add_sub_cancel_right]; ring
     have hd := htele_int (λ k:ℤ=> (v2_ (((2:ℝ) ^ k)⁻¹ • ξ) : ℂ)) (n - m).toNat
     have hnm : m + ((n - m).toNat:ℤ) = n := by omega
     rw [hnm] at hd; exact hd.symm
   have hlin : ∀ S : Finset ℤ, (∑ k ∈ S, z4_ k f) = y6_ (∑ k ∈ S, w1_ k) f := λ S => by
     induction S using Finset.cons_induction with
     | empty =>
       refine SchwartzMap.ext λ y => ?_
       simp [u1_, Real.fourierInv_eq]
     | cons a s ha ih =>
       rw [Finset.sum_cons, Finset.sum_cons, ih]
       refine SchwartzMap.ext λ y => ?_
       change (z4_ a f : C3_) y + (y6_ (∑ k ∈ s, w1_ k) f : C3_) y =
         (y6_ (w1_ a + ∑ k ∈ s, w1_ k) f : C3_) y
       rw [z4_, u1_, u1_, u1_]
       simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.add_apply]
       have hint : ∀ m : SC_,
           Integrable (λ ξ:R3=> (Real.fourierChar (inner ℝ ξ y) : ℂ) * (m ξ * fourier (f : C3_) ξ)) volume := λ m => by
         obtain ⟨C, hC⟩ := m.decay' 0 0
         refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ ξ => ?_)
         · rw [← sF_ f]
           exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
             (m.continuous.mul (fourier f).continuous)).aestronglyMeasurable
         · rw [nM_, nM_, Circle.norm_coe, one_mul, <- congrFun (sF_ f) ξ]
           have hm0 : ‖m ξ‖ ≤ C := by change ‖m.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
           exact mR_ (hm0.trans (lML_ _ _)) (nN_ _)
       rw [← integral_add (hint _) (hint _)]
       congr 1; ext ξ; ring
   rw [hlin, <- htele]
   refine SchwartzMap.ext λ y => ?_
   change (z9_ ((2:ℝ) ^ n) _ f : C3_) y - (z9_ ((2:ℝ) ^ m) _ f : C3_) y = _
   rw [z9_, z9_, u1_, u1_, u1_]
   simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.sub_apply]
   have hint : ∀ g : SC_,
       Integrable (λ ξ:R3=> (Real.fourierChar (inner ℝ ξ y) : ℂ) * (g ξ * fourier (f : C3_) ξ)) volume := λ g => by
     obtain ⟨C, hC⟩ := g.decay' 0 0
     refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ ξ => ?_)
     · rw [← sF_ f]
       exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
         (g.continuous.mul (fourier f).continuous)).aestronglyMeasurable
     · rw [nM_, nM_, Circle.norm_coe, one_mul, <- congrFun (sF_ f) ξ]
       have hg0 : ‖g ξ‖ ≤ C := by change ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
       exact mR_ (hg0.trans (lML_ _ _)) (nN_ _)
   rw [← integral_sub (hint _) (hint _)]
   congr 1; ext ξ; ring
 have hx := congr_arg (λ g : SC_ => g x) hsum
 simpa only [SchwartzMap.sub_apply, SchwartzMap.sum_apply] using hx
lemma k3_ (f : SC_) (x:R3) :
   Tendsto (λ m:ℕ=> (z9_ ((2:ℝ) ^ (-(m:ℤ))) (by positivity) f : C3_) x) atTop (nhds 0) := by
 have hnorm : ∀ m : ℕ, ‖(z9_ ((2:ℝ) ^ (-(m:ℤ))) (by positivity) f : C3_) x‖ ≤
     ∫ ξ:R3, (if ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) then ‖fourier (f : C3_) ξ‖ else 0) := λ m => by
   rw [d3_]
   simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
   refine (norm_integral_le_integral_norm _).trans ?_
   have hint1 : Integrable (λ ξ:R3=> ‖(Real.fourierChar (inner ℝ ξ x) : ℂ) *
       (((v2_ (((2:ℝ) ^ (-(m:ℤ)))⁻¹ • ξ):ℝ) : ℂ) * fourier (f : C3_) ξ)‖) volume := by
     refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ λ ξ => ?_)
     · rw [← sF_ f]
       have hc : Continuous (λ ξ:R3=> ((v2_ (((2:ℝ) ^ (-(m:ℤ)))⁻¹ • ξ):ℝ) : ℂ)) :=
         Complex.ofRealCLM.continuous.comp (t1_ _).continuous
       exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
         (hc.mul (fourier f).continuous)).norm.aestronglyMeasurable
     · rw [rQ_ (nN_ _), nM_, nM_, Circle.norm_coe, one_mul,
         cR_, rQ_ (t7_ _), <- congrFun (sF_ f) ξ]
       exact mul_le_of_le_one_left (nN_ _) (t8_ _)
   have hint2 : Integrable (λ ξ:R3=>
       if ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) then ‖fourier (f : C3_) ξ‖ else 0) volume := by
     refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ λ ξ => ?_)
     · exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
         (sP_ continuous_norm.measurable
           (measurable_const (a := 2 * (2:ℝ) ^ (-(m:ℤ)))))).congr
         (ae_of_all _ λ ξ => by
           rw [Set.indicator_apply, congrFun (sF_ f) ξ]
           change (if ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) then ‖fourier (f : C3_) ξ‖ else 0) = _
           rfl)
     · rw [← congrFun (sF_ f) ξ]
       split_ifs <;> simp [nN_]
   refine integral_mono hint1 hint2 λ ξ => ?_
   rw [nM_, nM_, Circle.norm_coe, one_mul, cR_,
     rQ_ (t7_ _)]
   split_ifs with hle
   · exact mul_le_of_le_one_left (nN_ _) (t8_ _)
   · push_neg at hle
     have hge2 : 2 ≤ ‖((2:ℝ) ^ (-(m:ℤ)))⁻¹ • ξ‖ := by
       rw [norm_smul, rQ_ (by positivity)]
       have hpos : (0:ℝ) < (2:ℝ) ^ (-(m:ℤ)) := by positivity
       rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
     rw [v8_ hge2, zero_mul]
 have htend : Tendsto (λ m:ℕ=>
     ∫ ξ:R3, if ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) then ‖fourier (f : C3_) ξ‖ else 0) atTop (nhds 0) := by
   have h0 : (0:ℝ) = ∫ _:R3, (0:ℝ) := by simp
   conv_rhs => rw [h0]
   refine tendsto_integral_of_dominated_convergence (λ ξ => ‖(fourier f : SC_) ξ‖) ?_
     (fourier f).integrable.norm ?_ ?_
   · intro m
     exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
       (sP_ continuous_norm.measurable
         (measurable_const (a := 2 * (2:ℝ) ^ (-(m:ℤ)))))).congr
       (ae_of_all _ λ ξ => by
         rw [Set.indicator_apply, congrFun (sF_ f) ξ]
         change (if ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) then ‖fourier (f : C3_) ξ‖ else 0) = _
         rfl)
   · intro m
     exact ae_of_all _ λ ξ => by
       rw [congrFun (sF_ f) ξ]
       split_ifs <;> simp [nN_]
   · have hae : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
       rw [ae_iff]; simp
     filter_upwards [hae] with ξ hξ
     have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
     have h2tend : Tendsto (λ m:ℕ=> 2 * (2:ℝ) ^ (-(m:ℤ))) atTop (nhds 0) := by
       have h1 : (λ m:ℕ=> 2 * (2:ℝ) ^ (-(m:ℤ))) = λ m:ℕ=> 2 * ((1/2:ℝ) ^ m) := by
         ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
       rw [h1]
       simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ 1 / 2)
         (by norm_num : (1/2:ℝ) < 1)).const_mul 2
     have hev : ∀ᶠ m : ℕ in atTop, ¬ ‖ξ‖ ≤ 2 * (2:ℝ) ^ (-(m:ℤ)) := by
       filter_upwards [h2tend.eventually (gt_mem_nhds hξpos)] with m hm
       exact not_le.mpr hm
     exact tendsto_const_nhds.congr' (hev.mono λ m hm => (if_neg hm).symm)
 exact squeeze_zero_norm hnorm htend
lemma r0_ (f : SC_) :
  ∫ x:R3, ‖f x‖^2 = ∫ ξ:R3, ‖fourier (f : C3_) ξ‖^2 := by
 simpa [sF_] using (SchwartzMap.integral_norm_sq_fourier f).symm
lemma s2_ (f : SC_) :
   Integrable (λ ξ:R3=> ‖ξ‖^2 * ‖fourier (f : C3_) ξ‖^2) volume := by
 set g : SC_ := fourier f
 have hfg : ∀ ξ:R3, fourier (f : C3_) ξ = g ξ := λ ξ => (congrFun (sF_ f) ξ).symm
 simp_rw [hfg]
 obtain ⟨C, hC⟩ := g.decay' 2 0
 refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (ae_of_all _ λ ξ => ?_)
 rw [rQ_ (by positivity)]
 have h1 : ‖ξ‖^2 * ‖g ξ‖ ≤ max C 0 := by
   have h0 : ‖ξ‖^2 * ‖g ξ‖ ≤ C := by
     change ‖ξ‖^2 * ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
   exact h0.trans (lML_ _ _)
 calc ‖ξ‖^2 * ‖g ξ‖^2 = (‖ξ‖^2 * ‖g ξ‖) * ‖g ξ‖ := by ring
   _ ≤ max C 0 * ‖g ξ‖ := mR_ h1 (nN_ _)
lemma t4_ (f : SC_) :
   ∫ x:R3, (∑ j:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2) =
     (4 * Real.pi^2) * ∫ ξ:R3, ‖ξ‖^2 * ‖fourier (f : C3_) ξ‖^2 := by
 have hint_norm2 := s2_ f
 have hint_j : ∀ j:Fin 3, Integrable (λ ξ:R3=> (ξ j)^2 * ‖fourier (f : C3_) ξ‖^2) volume := λ j => by
   refine hint_norm2.mono' ?_ (ae_of_all _ λ ξ => ?_)
   · rw [← sF_ f]
     exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier f).continuous.norm.pow 2)).aestronglyMeasurable
   · rw [rQ_ (by positivity)]
     have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [rA_] using PiLp.norm_apply_le ξ j
     have hle : (ξ j)^2 ≤ ‖ξ‖^2 := by nlinarith [sq_abs (ξ j), aN_ (ξ j), nN_ ξ]
     exact mR_ hle (qN_ _)
 have hdj_int : ∀ j:Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (f : C3_) x (e3 j)‖^2) volume := λ j => by
   have hm := (schwartzPdc j f).memLp 2 volume
   simpa [z3_, r2_] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
 have hterm : ∀ j:Fin 3,
     ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2 =
       (4 * Real.pi^2) * ∫ ξ:R3, (ξ j)^2 * ‖fourier (f : C3_) ξ‖^2 := λ j => by
   change ∫ x:R3, ‖(schwartzPdc j f) x‖^2 = _
   rw [r0_ (schwartzPdc j f)]
   have hfun : (λ ξ:R3=> ‖fourier (schwartzPdc j f : C3_) ξ‖^2) =
       λ ξ:R3=> (4 * Real.pi^2) * ((ξ j)^2 * ‖fourier (f : C3_) ξ‖^2) := by
     ext ξ
     rw [y9_, nM_, mul_pow, nM_, nM_, nM_]
     simp only [Complex.norm_ofNat, cR_, Complex.norm_I, rA_,
       abs_of_pos Real.pi_pos, mul_one]
     have hsq : |ξ j|^2 = (ξ j)^2 := sq_abs _
     calc (2 * Real.pi * |ξ j|)^2 * ‖fourier (f : C3_) ξ‖^2
         = (4 * Real.pi^2) * (|ξ j|^2 * ‖fourier (f : C3_) ξ‖^2) := by ring
       _ = (4 * Real.pi^2) * ((ξ j)^2 * ‖fourier (f : C3_) ξ‖^2) := by rw [hsq]
   rw [hfun, integral_const_mul]
 rw [integral_finset_sum Finset.univ λ j _ => hdj_int j]
 simp_rw [hterm]
 rw [← Finset.mul_sum]; congr 1
 rw [← integral_finset_sum Finset.univ λ j _ => hint_j j]
 congr 1; ext ξ
 rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
 congr 1; refine fC_ rfl λ j _ => by rw [rA_, sq_abs]
lemma z1_ (f : SC_) {p : ℝ} (hp : 1 ≤ p) :
  Integrable (λ x:R3=> ‖f x‖ ^ p) volume := by
 have hp0 : 0 < p := by linarith
 have hm : MemLp (f : C3_) (ENNReal.ofReal p) volume := f.memLp (ENNReal.ofReal p) volume
 have h1 := hm.integrable_norm_rpow (by positivity) (by simp)
 simpa only [ENNReal.toReal_ofReal hp0.le] using h1
noncomputable def C_Kφ : ℝ := ∫ z:R3, ‖fourierInv (y1_ : C3_) z‖
noncomputable def s9_ (r:ℝ) : ℝ := (∫ z:R3, ‖fourierInv (u0_ : C3_) z‖ ^ r) ^ (1 / r)
noncomputable def m8_ : ℝ := ∑ j:Fin 3, ∫ z:R3, ‖fourierInv (r6_ j : C3_) z‖
lemma u3_ : 0 ≤ C_Kφ := iN_ λ _ => nN_ _
lemma t3_ (r:ℝ) : 0 ≤ s9_ r := rP_ (iN_ λ _ => by positivity) _
lemma k8_ : 0 ≤ m8_ := fS_ λ _ _ => iN_ λ _ => nN_ _
lemma k1_ {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
  (hhr : 1 / r = 1 + 1 / q - 1 / p) (k:ℤ) (f : SC_) :
  (∫ x:R3, ‖(z4_ k f : C3_) x‖ ^ q) ^ (1 / q) ≤
   s9_ r * ((2:ℝ) ^ k) ^ (3 / p - 3 / q) * (∫ x:R3, ‖(z4_ k f : C3_) x‖ ^ p) ^ (1 / p) := by
 have hp0 : 0 < p := by linarith
 have hq0 : 0 < q := by linarith
 have hr_inv_pos : 0 < 1 / r := by
  have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have : 0 < 1 / q := by positivity
  linarith
 have hr0 : 0 < r := by simpa [one_div] using inv_pos.mpr hr_inv_pos
 have hr1 : 1 ≤ r := by
  have : 1 / r ≤ 1 := by
   have : 1 / q ≤ 1 / p := (one_div_le_one_div hq0 hp0).mpr hpq
   linarith
  exact (div_le_one hr0).mp this
 set M : ℝ := (2:ℝ) ^ k
 have hM : 0 < M := by positivity
 have hrep : ∀ x:R3, (z4_ k f : C3_) x =
   ∫ y:R3, fourierInv (z8_ k : C3_) (x - y) * (z4_ k f : C3_) y := λ x => by
  conv_lhs => rw [k2_ k f]
  exact v3_ (z8_ k) (z4_ k f) x
 have hKm : Measurable (fourierInv (z8_ k : C3_)) := by
  rw [← sI_]; exact (fourierInv (z8_ k)).continuous.measurable
 have hY := x7_ hp hpq hhr hKm.enorm (z4_ k f).continuous.measurable.enorm
 have hscale : ∀ z:R3, fourierInv (z8_ k : C3_) z =
   ((M^3:ℝ) : ℂ) * fourierInv (u0_ : C3_) (M • z) := λ z => by
  have hfun : (z8_ k : C3_) = λ ξ:R3=> (u0_ : C3_) (M⁻¹ • ξ) :=
   funext (t9_ k)
  rw [hfun]
  exact v1_ u0_ hM z
 have hKr_int : Integrable (λ z:R3=> ‖fourierInv (z8_ k : C3_) z‖ ^ r) volume := by
  rw [← sI_]; exact z1_ (fourierInv (z8_ k)) hr1
 have hKr_val : (∫ z:R3, ‖fourierInv (z8_ k : C3_) z‖ ^ r) ^ (1 / r) =
   s9_ r * M ^ (3 / p - 3 / q) := by
  simp_rw [hscale]
  rw [y4_ hM, rU_ (by positivity) (iN_ λ _ => by positivity),
   <- rM_ hM.le, mul_comm]
  congr 2
  have hexp : (3 * r - 3) * (1 / r) = 3 * (1 - 1 / r) := by field_simp [hr0.ne']
  rw [hexp, hhr]; ring
 have h_eq_lin : ∀ (g : SC_) (s:ℝ), 1 ≤ s →
   (∫⁻ x:R3, ‖g x‖ₑ ^ s) ^ (1 / s) =
    ENNReal.ofReal ((∫ x:R3, ‖g x‖ ^ s) ^ (1 / s)) := λ g s hs => by
  have hs0 : 0 < s := by linarith
  have hint := z1_ g hs
  rw [← oP2_ (iN_ λ _ => by positivity) (by positivity)]
  congr 1
  rw [oE_ hint (ae_of_all _ λ _ => by positivity)]
  refine lG_ λ x => ?_
  rw [← ofReal_norm, <- oP2_ (nN_ _) hs0.le]
 have h_eq_K : (∫⁻ z:R3, ‖fourierInv (z8_ k : C3_) z‖ₑ ^ r) ^ (1 / r) =
   ENNReal.ofReal (s9_ r * M ^ (3 / p - 3 / q)) := by
  rw [← hKr_val, <- oP2_ (iN_ λ _ => by positivity) (by positivity)]
  congr 1
  rw [oE_ hKr_int (ae_of_all _ λ _ => by positivity)]
  refine lG_ λ z => ?_
  rw [← ofReal_norm, <- oP2_ (nN_ _) hr0.le]
 have hCnn : 0 ≤ s9_ r * M ^ (3 / p - 3 / q) := mN_ (t3_ r) (by positivity)
 have hfnn : 0 ≤ (∫ x:R3, ‖(z4_ k f : C3_) x‖ ^ p) ^ (1 / p) :=
  rP_ (iN_ λ _ => by positivity) _
 rw [← oI_ (mN_ hCnn hfnn)]
 rw [oM_ hCnn, <- h_eq_lin (z4_ k f) q (hp.trans hpq),
  <- h_eq_lin (z4_ k f) p hp, <- h_eq_K]
 refine (eP_ ?_ (by positivity)).trans hY
 refine lM_ λ x => eP_ ?_ hq0.le
 rw [hrep x]
 refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
 refine lG_ λ y => enorm_mul _ _
lemma r5_ {p : ℝ} (hp : 1 < p) (k:ℤ) (f : SC_) (x:R3) :
  ‖(z4_ k f : C3_) x‖ ≤
   s9_ (p / (p - 1)) * ((2:ℝ) ^ k) ^ (3 / p) * (∫ y:R3, ‖(z4_ k f : C3_) y‖ ^ p) ^ (1 / p) := by
 have hp0 : 0 < p := by linarith
 set q : ℝ := p / (p - 1)
 have hconj : p.HolderConjugate q := by
  rw [rH_]
  refine ⟨hp, ?_⟩; dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]; ring
 have hq0 : 0 < q := hconj.symm.pos
 have hq1 : 1 ≤ q := hconj.symm.lt.le
 set M : ℝ := (2:ℝ) ^ k
 have hM : 0 < M := by positivity
 have hrep : (z4_ k f : C3_) x =
   ∫ y:R3, fourierInv (z8_ k : C3_) (x - y) * (z4_ k f : C3_) y := by
  conv_lhs => rw [k2_ k f]
  exact v3_ (z8_ k) (z4_ k f) x
 rw [hrep]
 have hscale : ∀ z:R3, fourierInv (z8_ k : C3_) z =
   ((M^3:ℝ) : ℂ) * fourierInv (u0_ : C3_) (M • z) := λ z => by
  have hfun : (z8_ k : C3_) = λ ξ:R3=> (u0_ : C3_) (M⁻¹ • ξ) :=
   funext (t9_ k)
  rw [hfun]; exact v1_ u0_ hM z
 have hKm : Measurable (fourierInv (z8_ k : C3_)) := by
  rw [← sI_]; exact (fourierInv (z8_ k)).continuous.measurable
 have hKq_int : Integrable (λ z:R3=> ‖fourierInv (z8_ k : C3_) z‖ ^ q) volume := by
  rw [← sI_]; exact z1_ (fourierInv (z8_ k)) hq1
 have hKq_val : (∫ z:R3, ‖fourierInv (z8_ k : C3_) z‖ ^ q) ^ (1 / q) =
   s9_ q * M ^ (3 / p) := by
  simp_rw [hscale]
  rw [y4_ hM, rU_ (by positivity) (iN_ λ _ => by positivity),
   <- rM_ hM.le, mul_comm]
  congr 2
  have hexp : (3 * q - 3) * (1 / q) = 3 * (1 - 1 / q) := by field_simp [hq0.ne']
  have h1q : 1 - 1 / q = 1 / p := by
   have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith
  rw [hexp, h1q]; ring
 have hCnn : 0 ≤ s9_ q * M ^ (3 / p) := mN_ (t3_ q) (by positivity)
 have hfnn : 0 ≤ (∫ y:R3, ‖(z4_ k f : C3_) y‖ ^ p) ^ (1 / p) :=
  rP_ (iN_ λ _ => by positivity) _
 rw [← oI_ (mN_ hCnn hfnn)]
 rw [ofReal_norm, oM_ hCnn]
 have hKxm : Measurable (λ y:R3=> ‖fourierInv (z8_ k : C3_) (x - y)‖ₑ) :=
  (hKm.comp (measurable_const.sub measurable_id)).enorm
 have hH := lH_ volume hconj.symm
  hKxm.aemeasurable (z4_ k f).continuous.measurable.enorm.aemeasurable
 have hshift : ∫⁻ y:R3, ‖fourierInv (z8_ k : C3_) (x - y)‖ₑ ^ q =
   ∫⁻ z:R3, ‖fourierInv (z8_ k : C3_) z‖ₑ ^ q :=
  lintegral_sub_left_eq_self (λ z => ‖fourierInv (z8_ k : C3_) z‖ₑ ^ q) x
 rw [hshift] at hH
 have hlin_K : (∫⁻ z:R3, ‖fourierInv (z8_ k : C3_) z‖ₑ ^ q) ^ (1 / q) =
   ENNReal.ofReal (s9_ q * M ^ (3 / p)) := by
  rw [← hKq_val, <- oP2_ (iN_ λ _ => by positivity) (by positivity)]
  congr 1
  rw [oE_ hKq_int (ae_of_all _ λ _ => by positivity)]
  refine lG_ λ z => ?_
  rw [← ofReal_norm, <- oP2_ (nN_ _) hq0.le]
 have hlin_f : (∫⁻ y:R3, ‖(z4_ k f : C3_) y‖ₑ ^ p) ^ (1 / p) =
   ENNReal.ofReal ((∫ y:R3, ‖(z4_ k f : C3_) y‖ ^ p) ^ (1 / p)) := by
  rw [← oP2_ (iN_ λ _ => by positivity) (by positivity)]
  congr 1
  rw [oE_ (z1_ (z4_ k f) hp.le)
   (ae_of_all _ λ _ => by positivity)]
  refine lG_ λ y => ?_
  rw [← ofReal_norm, <- oP2_ (nN_ _) hp0.le]
 rw [← hlin_K, <- hlin_f]
 refine ((enorm_integral_le_lintegral_enorm _).trans_eq (lG_ λ y => enorm_mul _ _)).trans hH
lemma s5_ {p : ℝ} (hp : 1 ≤ p) (k:ℤ) (f : SC_) :
   (∫ x:R3, ‖(z4_ k f : C3_) x‖ ^ p) ^ (1 / p) ≤
     m8_ * ((2:ℝ) ^ k)⁻¹ *
       ∑ j:Fin 3, (∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖ ^ p) ^ (1 / p) := by
 have hp0 : 0 < p := by linarith
 set M : ℝ := (2:ℝ) ^ k
 have hM : 0 < M := by positivity
 let invSc (j:Fin 3) : SC_ :=
   r3_
     ((s3_ j).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero hM.ne')))
     ((n3_ j).comp (contDiff_const_smul M⁻¹))
 have hinv_eq : ∀ x:R3, (z4_ k f : C3_) x =
     ((M⁻¹:ℝ) : ℂ) * ∑ j:Fin 3, (y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x := λ x => by
   have hsumF : ∀ ξ:R3,
       fourier (z4_ k f : C3_) ξ =
       ((M⁻¹:ℝ) : ℂ) * ∑ j:Fin 3, (invSc j : C3_) ξ * fourier (schwartzPdc j (z4_ k f) : C3_) ξ := λ ξ => by
     have h1 : fourier (z4_ k f : C3_) ξ = (z8_ k : C3_) ξ * fourier (z4_ k f : C3_) ξ := by
       rw [z4_, v5_, <- mul_assoc, q1_]
     rw [h1, t9_, q5_, <- g4_ (M⁻¹ • ξ), Finset.sum_mul, Finset.mul_sum]
     refine fC_ rfl λ j _ => ?_
     rw [y9_]
     have hcoord : (M⁻¹ • ξ) j = M⁻¹ * ξ j := rfl
     change (w9_ j (M⁻¹ • ξ) * (2 * Real.pi * Complex.I * ((M⁻¹ • ξ) j : ℂ))) * fourier (z4_ k f : C3_) ξ =
       ((M⁻¹:ℝ) : ℂ) * (w9_ j (M⁻¹ • ξ) * ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (z4_ k f : C3_) ξ))
     rw [hcoord]; push_cast; ring
   have hS : z4_ k f = ((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)) := by
     refine SchwartzMap.ext λ y => ?_
     have hF : ∀ ξ:R3, fourier (z4_ k f : C3_) ξ =
         fourier ((((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)) : SC_) : C3_) ξ := λ ξ => by
       rw [hsumF ξ]
       have hlin : (fourier (((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f))) : SC_) ξ =
           ((M⁻¹:ℝ) : ℂ) * ∑ j:Fin 3, (fourier (y6_ (invSc j) (schwartzPdc j (z4_ k f))) : SC_) ξ := by
         change (SchwartzMap.fourierTransformCLM ℂ (((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)))) ξ = _
         rw [map_smul, map_sum, SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul]; rfl
       rw [← congrFun (sF_ _) ξ, hlin]
       congr 1; refine fC_ rfl λ j _ => ?_
       rw [congrFun (sF_ _) ξ, v5_]
     have hfi1 : Integrable (fourier (z4_ k f : C3_)) volume := by
       rw [← sF_]; exact (fourier (z4_ k f)).integrable
     have hfi2 : Integrable (fourier ((((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)) : SC_) : C3_)) volume := by
       rw [← sF_]
       exact (FourierTransform.fourier (((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)))).integrable
     have hL := congrFun ((z4_ k f).continuous.fourierInv_fourier_eq (z4_ k f).integrable hfi1) y
     have hR := congrFun ((((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f))).continuous.fourierInv_fourier_eq
       (((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f))).integrable hfi2) y
     change (z4_ k f : C3_) y = ((((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, y6_ (invSc j) (schwartzPdc j (z4_ k f)) : SC_) : C3_) y
     rw [← hL, <- hR]
     exact congr_arg (λ g : C3_ => fourierInv g y) (funext hF)
   have hx := congr_arg (λ g : SC_ => g x) hS
   simpa only [SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul] using hx
 have hterm : ∀ j:Fin 3,
     (∫ x:R3, ‖(y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x‖ ^ p) ^ (1 / p) ≤
       (∫ z:R3, ‖fourierInv (r6_ j : C3_) z‖) *
         (∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖ ^ p) ^ (1 / p) := λ j => by
   have hconv : ∀ x:R3, (y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x =
       ∫ y:R3, fourierInv (invSc j : C3_) (x - y) * (schwartzPdc j (z4_ k f) : C3_) y :=
     v3_ (invSc j) (schwartzPdc j (z4_ k f))
   have hKi : Integrable (fourierInv (invSc j : C3_)) volume := by
     rw [← sI_]; exact (fourierInv (invSc j)).integrable
   have hKm : Measurable (fourierInv (invSc j : C3_)) := by
     rw [← sI_]; exact (fourierInv (invSc j)).continuous.measurable
   have hcm : AEStronglyMeasurable (λ x:R3=> ∫ y:R3, fourierInv (invSc j : C3_) (x - y) * (schwartzPdc j (z4_ k f) : C3_) y) volume := by
     simp_rw [← hconv]; exact (y6_ (invSc j) (schwartzPdc j (z4_ k f))).continuous.aestronglyMeasurable
   have hy := (d0_ hp hKi hKm (z1_ (schwartzPdc j (z4_ k f)) hp)
     (schwartzPdc j (z4_ k f)).continuous.measurable hcm).2
   have hKnorm : ∫ z:R3, ‖fourierInv (invSc j : C3_) z‖ = ∫ z:R3, ‖fourierInv (r6_ j : C3_) z‖ := by
     have hsc : ∀ z:R3, fourierInv (invSc j : C3_) z =
         ((M^3:ℝ) : ℂ) * fourierInv (r6_ j : C3_) (M • z) := λ z =>
       v1_ (r6_ j) hM z
     simp_rw [hsc]
     simpa using y4_ (K := fourierInv (r6_ j : C3_)) (p := 1) hM
   rw [hKnorm] at hy
   simp_rw [← hconv] at hy
   have hpow := rL_ (iN_ λ _ => by positivity) hy (by positivity : 0 ≤ 1 / p)
   rw [rU_ (by positivity) (iN_ λ _ => by positivity),
     <- rM_ (iN_ λ _ => nN_ _), mul_one_div_cancel hp0.ne',
     r1_] at hpow
   simpa only [z3_] using hpow
 haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact oL_ hp⟩
 have hnorm_toLp : ∀ g : SC_,
     ‖g.toLp (ENNReal.ofReal p) volume‖ = (∫ x:R3, ‖g x‖ ^ p) ^ (1 / p) := λ g => by
   rw [Lp.norm_def, eLpNorm_congr_ae (g.coeFn_toLp (ENNReal.ofReal p) volume),
     eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp)]
   simp only [ENNReal.toReal_ofReal hp0.le]
   rw [← ENNReal.toReal_rpow, <- ENNReal.toReal_ofReal (iN_ λ _ => by positivity)]
   congr 2
   rw [oE_ (z1_ g hp) (ae_of_all _ λ _ => by positivity)]
   refine lG_ λ x => ?_
   rw [← ofReal_norm, <- oP2_ (nN_ _) hp0.le]
 have hsum_Lp : (∫ x:R3, ‖(z4_ k f : C3_) x‖ ^ p) ^ (1 / p) ≤
     M⁻¹ * ∑ j:Fin 3, (∫ x:R3, ‖(y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x‖ ^ p) ^ (1 / p) := by
   rw [← hnorm_toLp (z4_ k f)]
   have heq : (z4_ k f).toLp (ENNReal.ofReal p) volume =
       ((M⁻¹:ℝ) : ℂ) • ∑ j:Fin 3, (y6_ (invSc j) (schwartzPdc j (z4_ k f))).toLp (ENNReal.ofReal p) volume := by
     apply Lp.ext
     have h1 := (z4_ k f).coeFn_toLp (ENNReal.ofReal p) volume
     have h2 := Lp.coeFn_smul ((M⁻¹:ℝ) : ℂ) (∑ j:Fin 3, (y6_ (invSc j) (schwartzPdc j (z4_ k f))).toLp (ENNReal.ofReal p) volume)
     have h3 : (↑(∑ j:Fin 3, (y6_ (invSc j) (schwartzPdc j (z4_ k f))).toLp (ENNReal.ofReal p) volume) : C3_) =ᵐ[volume]
         λ x => ∑ j:Fin 3, (y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x := by
       simp only [Fin.sum_univ_three]
       have ha1 := Lp.coeFn_add
         ((y6_ (invSc 0) (schwartzPdc 0 (z4_ k f))).toLp (ENNReal.ofReal p) volume +
          (y6_ (invSc 1) (schwartzPdc 1 (z4_ k f))).toLp (ENNReal.ofReal p) volume)
         ((y6_ (invSc 2) (schwartzPdc 2 (z4_ k f))).toLp (ENNReal.ofReal p) volume)
       have ha2 := Lp.coeFn_add
         ((y6_ (invSc 0) (schwartzPdc 0 (z4_ k f))).toLp (ENNReal.ofReal p) volume)
         ((y6_ (invSc 1) (schwartzPdc 1 (z4_ k f))).toLp (ENNReal.ofReal p) volume)
       have h4 : ∀ j:Fin 3, ((y6_ (invSc j) (schwartzPdc j (z4_ k f))).toLp (ENNReal.ofReal p) volume : C3_) =ᵐ[volume]
           (y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) :=
         λ j => (y6_ (invSc j) (schwartzPdc j (z4_ k f))).coeFn_toLp (ENNReal.ofReal p) volume
       filter_upwards [ha1, ha2, h4 0, h4 1, h4 2] with x hxa1 hxa2 h0 h1' h2'
       simp only [Pi.add_apply] at hxa1 hxa2
       rw [hxa1, hxa2, h0, h1', h2']
     filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
     rw [hx1, hx2, Pi.smul_apply, hx3, hinv_eq x, smul_eq_mul]
   rw [heq, norm_smul, cR_, rQ_ (inv_nonneg.mpr hM.le)]
   refine mL_ ?_ (inv_nonneg.mpr hM.le)
   refine (norm_sum_le _ _).trans_eq ?_
   refine fC_ rfl λ j _ => hnorm_toLp _
 refine hsum_Lp.trans ?_
 calc M⁻¹ * ∑ j:Fin 3, (∫ x:R3, ‖(y6_ (invSc j) (schwartzPdc j (z4_ k f)) : C3_) x‖ ^ p) ^ (1 / p)
     ≤ M⁻¹ * ∑ j:Fin 3, (∫ z:R3, ‖fourierInv (r6_ j : C3_) z‖) *
         (∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖ ^ p) ^ (1 / p) :=
       mL_ (fL_ λ j _ => hterm j) (inv_nonneg.mpr hM.le)
   _ ≤ M⁻¹ * ∑ j:Fin 3, m8_ * (∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖ ^ p) ^ (1 / p) := by
       refine mL_ (fL_ λ j _ => ?_) (inv_nonneg.mpr hM.le)
       refine mR_ ?_ (rP_ (iN_ λ _ => by positivity) _)
       exact Finset.single_le_sum (f := λ i:Fin 3=> ∫ z:R3, ‖fourierInv (r6_ i : C3_) z‖)
         (λ i _ => iN_ λ _ => nN_ _) (mU_ j)
   _ = m8_ * M⁻¹ * ∑ j:Fin 3, (∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖ ^ p) ^ (1 / p) := by
       rw [← Finset.mul_sum]; ring
lemma g5_ (S : Finset ℤ) {α : ℝ} (hα : 0 < α) (a b : ℤ -> ℝ)
   (ha : ∀ k ∈ S, 0 ≤ a k) (hb : ∀ m ∈ S, 0 ≤ b m) :
   ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * a k * b m ≤
     (2 / (1 - (2:ℝ) ^ (-α))) *
       (∑ k ∈ S, (a k)^2) ^ (1/2:ℝ) * (∑ m ∈ S, (b m)^2) ^ (1/2:ℝ) := by
 set r : ℝ := (2:ℝ) ^ (-α)
 have hr_pos : 0 < r := by positivity
 have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
 have h1mr : 0 < 1 - r := by linarith
 have hrow : ∀ k : ℤ, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) ≤ 2 / (1 - r) := λ k => by
   have hsplit : ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) =
       (∑ m ∈ S.filter (λ m => k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|))) +
       (∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|))) :=
     (Finset.sum_filter_add_sum_filter_not S (λ m => k ≤ m) _).symm
   rw [hsplit]
   have hge : ∑ m ∈ S.filter (λ m => k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) ≤ 1 / (1 - r) := by
     let f : ℤ -> ℕ := λ m => (m - k).toNat
     have hinj : Set.InjOn f (S.filter (λ m => k ≤ m) : Set ℤ) := by
       intro m₁ hm₁ m₂ hm₂ heq
       simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
       have h1 : ((m₁ - k).toNat:ℤ) = m₁ - k := Int.toNat_of_nonneg (by linarith)
       have h2 : ((m₂ - k).toNat:ℤ) = m₂ - k := Int.toNat_of_nonneg (by linarith)
       dsimp only [f] at heq
       omega
     have hsum_eq : ∑ m ∈ S.filter (λ m => k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) =
         ∑ n ∈ (S.filter (λ m => k ≤ m)).image f, r ^ n := by
       rw [Finset.sum_image hinj]
       refine fC_ rfl λ m hm => ?_
       rw [Finset.mem_filter] at hm
       have hnat : ((f m:ℕ):ℝ) = (m - k:ℝ) := by
         dsimp only [f]
         have h1 : ((m - k).toNat:ℤ) = m - k := Int.toNat_of_nonneg (by linarith)
         exact_mod_cast h1
       have habs : |(k - m:ℝ)| = (m - k:ℝ) := by
         rw [abs_of_nonpos (by linarith)]; ring
       rw [habs, <- hnat, <- rN_ r (f m)]
       dsimp only [r]
       rw [← rM_ (by positivity : (0:ℝ) ≤ 2)]
       congr 1; ring
     rw [hsum_eq]
     set T := (S.filter (λ m => k ≤ m)).image f
     set N := T.sup id + 1
     have hsub : T ⊆ Finset.range N := λ n hn => by
       rw [fI_]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
     calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
           Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ => by positivity
       _ = (1 - r ^ N) / (1 - r) := by
           rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
       _ ≤ 1 / (1 - r) := dR_ (by linarith [pN_ hr_pos.le N]) h1mr.le
   have hlt : ∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) ≤ 1 / (1 - r) := by
     let f : ℤ -> ℕ := λ m => (k - m).toNat
     have hinj : Set.InjOn f (S.filter (λ m => ¬ k ≤ m) : Set ℤ) := by
       intro m₁ hm₁ m₂ hm₂ heq
       simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
       have h1 : ((k - m₁).toNat:ℤ) = k - m₁ := Int.toNat_of_nonneg (by linarith)
       have h2 : ((k - m₂).toNat:ℤ) = k - m₂ := Int.toNat_of_nonneg (by linarith)
       dsimp only [f] at heq
       omega
     have hsum_eq : ∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) =
         ∑ n ∈ (S.filter (λ m => ¬ k ≤ m)).image f, r ^ n := by
       rw [Finset.sum_image hinj]
       refine fC_ rfl λ m hm => ?_
       rw [Finset.mem_filter] at hm
       have hnat : ((f m:ℕ):ℝ) = (k - m:ℝ) := by
         dsimp only [f]
         have h1 : ((k - m).toNat:ℤ) = k - m := Int.toNat_of_nonneg (by linarith)
         exact_mod_cast h1
       have habs : |(k - m:ℝ)| = (k - m:ℝ) := aO_ (by linarith)
       rw [habs, <- hnat, <- rN_ r (f m)]
       dsimp only [r]
       rw [← rM_ (by positivity : (0:ℝ) ≤ 2)]
       congr 1; ring
     rw [hsum_eq]
     set T := (S.filter (λ m => ¬ k ≤ m)).image f
     set N := T.sup id + 1
     have hsub : T ⊆ Finset.range N := λ n hn => by
       rw [fI_]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
     calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
           Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ => by positivity
       _ = (1 - r ^ N) / (1 - r) := by
           rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
       _ ≤ 1 / (1 - r) := dR_ (by linarith [pN_ hr_pos.le N]) h1mr.le
   have h2r : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
   linarith
 set A := (∑ k ∈ S, (a k)^2) ^ (1/2:ℝ)
 set B := (∑ m ∈ S, (b m)^2) ^ (1/2:ℝ)
 have hA0 : 0 ≤ A := rP_ (fS_ λ _ _ => qN_ _) _
 have hB0 : 0 ≤ B := rP_ (fS_ λ _ _ => qN_ _) _
 by_cases hAzero : A = 0
 · have ha0 : ∀ k ∈ S, a k = 0 := λ k hk => by
     have hsq : ∑ i ∈ S, (a i)^2 = 0 := by
       have h1 : A^2 = ∑ i ∈ S, (a i)^2 := by
         dsimp only [A]
         rw [← rN_ _ 2, <- rM_ (fS_ λ _ _ => qN_ _)]
         norm_num
       rw [← h1, hAzero]; norm_num
     have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (λ i _ => qN_ (a i))).mp hsq k hk
     exact sq_eq_zero_iff.mp hk0
   have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * a k * b m = 0 :=
     Finset.sum_eq_zero λ k hk => Finset.sum_eq_zero λ m _ => by rw [ha0 k hk, mul_zero, zero_mul]
   rw [hL0, hAzero]; simp
 · by_cases hBzero : B = 0
   · have hb0 : ∀ m ∈ S, b m = 0 := λ m hm => by
       have hsq : ∑ i ∈ S, (b i)^2 = 0 := by
         have h1 : B^2 = ∑ i ∈ S, (b i)^2 := by
           dsimp only [B]
           rw [← rN_ _ 2, <- rM_ (fS_ λ _ _ => qN_ _)]
           norm_num
         rw [← h1, hBzero]; norm_num
       have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (λ i _ => qN_ (b i))).mp hsq m hm
       exact sq_eq_zero_iff.mp hm0
     have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * a k * b m = 0 :=
       Finset.sum_eq_zero λ k _ => Finset.sum_eq_zero λ m hm => by rw [hb0 m hm, mul_zero]
     rw [hL0, hBzero]; simp
   · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
     have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
     have hpt : ∀ k ∈ S, ∀ m ∈ S,
         (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * a k * b m ≤
         (1 / 2) * (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((B / A) * (a k)^2 + (A / B) * (b m)^2) := λ k _ m _ => by
       have hw : 0 ≤ (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) := by positivity
       have hsq : 0 ≤ (Real.sqrt (B / A) * a k - Real.sqrt (A / B) * b m)^2 := qN_ _
       have hab : a k * b m ≤ (1 / 2) * ((B / A) * (a k)^2 + (A / B) * (b m)^2) := by
         have h1 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
           rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hApos.ne', div_self hBpos.ne', Real.sqrt_one]
         have h2 : (Real.sqrt (B / A))^2 = B / A := Real.sq_sqrt (by positivity)
         have h3 : (Real.sqrt (A / B))^2 = A / B := Real.sq_sqrt (by positivity)
         have hexp : (Real.sqrt (B / A) * a k - Real.sqrt (A / B) * b m)^2 =
             (B / A) * (a k)^2 - 2 * (a k * b m) + (A / B) * (b m)^2 := by
           linear_combination (a k)^2 * h2 + (b m)^2 * h3 - 2 * a k * b m * h1
         linarith only [hsq, hexp]
       nlinarith [mL_ hab hw]
     have hsum1 : ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((B / A) * (a k)^2) ≤
         (2 / (1 - r)) * (A * B) := by
       have hA2 : ∑ k ∈ S, (a k)^2 = A^2 := by
         dsimp only [A]
         rw [← rN_ _ 2, <- rM_ (fS_ λ _ _ => qN_ _)]
         norm_num
       calc ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((B / A) * (a k)^2)
           = ∑ k ∈ S, (∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|))) * ((B / A) * (a k)^2) := by
             refine fC_ rfl λ k _ => (Finset.sum_mul _ _ _).symm
         _ ≤ ∑ k ∈ S, (2 / (1 - r)) * ((B / A) * (a k)^2) :=
             fL_ λ k _ => mR_ (hrow k) (by positivity)
         _ = (2 / (1 - r)) * (B / A) * ∑ k ∈ S, (a k)^2 := by
             rw [Finset.mul_sum]; refine fC_ rfl λ k _ => by ring
         _ = (2 / (1 - r)) * (A * B) := by rw [hA2]; field_simp [hApos.ne']
     have hsum2 : ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((A / B) * (b m)^2) ≤
         (2 / (1 - r)) * (A * B) := by
       have hB2 : ∑ m ∈ S, (b m)^2 = B^2 := by
         dsimp only [B]
         rw [← rN_ _ 2, <- rM_ (fS_ λ _ _ => qN_ _)]
         norm_num
       rw [Finset.sum_comm]
       have hsymm : ∀ m k : ℤ, |(k - m:ℝ)| = |(m - k:ℝ)| := λ m k => by rw [abs_sub_comm]
       simp_rw [hsymm]
       calc ∑ m ∈ S, ∑ k ∈ S, (2:ℝ) ^ (-(α * |(m - k:ℝ)|)) * ((A / B) * (b m)^2)
           = ∑ m ∈ S, (∑ k ∈ S, (2:ℝ) ^ (-(α * |(m - k:ℝ)|))) * ((A / B) * (b m)^2) := by
             refine fC_ rfl λ m _ => (Finset.sum_mul _ _ _).symm
         _ ≤ ∑ m ∈ S, (2 / (1 - r)) * ((A / B) * (b m)^2) :=
             fL_ λ m _ => mR_ (hrow m) (by positivity)
         _ = (2 / (1 - r)) * (A / B) * ∑ m ∈ S, (b m)^2 := by
             rw [Finset.mul_sum]; refine fC_ rfl λ m _ => by ring
         _ = (2 / (1 - r)) * (A * B) := by rw [hB2]; field_simp [hBpos.ne']
     calc ∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * a k * b m
         ≤ ∑ k ∈ S, ∑ m ∈ S, (1 / 2) * (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) *
             ((B / A) * (a k)^2 + (A / B) * (b m)^2) :=
           fL_ λ k hk => fL_ λ m hm => hpt k hk m hm
       _ = (1 / 2) * ((∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((B / A) * (a k)^2)) +
             (∑ k ∈ S, ∑ m ∈ S, (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((A / B) * (b m)^2))) := by
           have h1 : ∀ k m : ℤ, (1/2:ℝ) * (2:ℝ) ^ (-(α * |(k - m:ℝ)|)) *
               ((B / A) * (a k)^2 + (A / B) * (b m)^2) =
               (1/2:ℝ) * ((2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((B / A) * (a k)^2)) +
               (1/2:ℝ) * ((2:ℝ) ^ (-(α * |(k - m:ℝ)|)) * ((A / B) * (b m)^2)) := λ k m => by ring
           simp_rw [h1, Finset.sum_add_distrib, <- Finset.mul_sum]; ring
       _ ≤ (1 / 2) * ((2 / (1 - r)) * (A * B) + (2 / (1 - r)) * (A * B)) := by linarith [hsum1, hsum2]
       _ = (2 / (1 - r)) * A * B := by ring
lemma o0_ (k:ℤ) (f : SC_) (x:R3) :
   ‖(z4_ k f : C3_) x‖ ≤
     (s9_ 2 * m8_ * Real.sqrt 3) * ((2:ℝ) ^ k) ^ (1/2:ℝ) *
       (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) := by
 have h1 := r5_ (p := 2) (by norm_num) k f x
 have h2 := s5_ (p := 2) (by norm_num) k f
 have hdiv : (2:ℝ) / (2 - 1) = 2 := by norm_num
 rw [hdiv] at h1
 set M : ℝ := (2:ℝ) ^ k
 have hM : 0 < M := by positivity
 have hsum : ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤
     Real.sqrt 3 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) := by
   have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (λ _:Fin 3=> (1:ℝ))
     (λ j:Fin 3=> (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖ ^ (2:ℝ)) ^ (1/2:ℝ))
   have h1s : ∑ _j:Fin 3, (1:ℝ)^2 = 3 := by norm_num
   have h2s : ∑ j:Fin 3, ((∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖ ^ (2:ℝ)) ^ (1/2:ℝ))^2 =
       ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2 := by
     refine fC_ rfl λ j _ => ?_
     rw [← rN_ _ 2, <- rM_ (iN_ λ _ => by positivity)]
     norm_num
   rw [h1s, h2s] at hcs
   simpa [Real.sqrt_eq_rpow] using hcs
 have hMexp : M ^ (3/2:ℝ) * M⁻¹ = M ^ (1/2:ℝ) := by
   rw [← Real.rpow_neg_one M, <- rD_ hM]; congr 1; norm_num
 calc ‖(z4_ k f : C3_) x‖
     ≤ s9_ 2 * M ^ (3/2:ℝ) * (∫ y:R3, ‖(z4_ k f : C3_) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) := h1
   _ ≤ s9_ 2 * M ^ (3/2:ℝ) * (m8_ * M⁻¹ *
         ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖ ^ (2:ℝ)) ^ (1/2:ℝ)) :=
       mL_ h2 (mN_ (t3_ 2) (by positivity))
   _ ≤ s9_ 2 * M ^ (3/2:ℝ) * (m8_ * M⁻¹ *
         (Real.sqrt 3 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ^ (1/2:ℝ))) :=
       mL_ (mL_ hsum (mN_ k8_ (by positivity)))
         (mN_ (t3_ 2) (by positivity))
   _ = (s9_ 2 * m8_ * Real.sqrt 3) * (M ^ (3/2:ℝ) * M⁻¹) *
         (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) := by ring
   _ = (s9_ 2 * m8_ * Real.sqrt 3) * M ^ (1/2:ℝ) *
         (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) := by rw [hMexp]
lemma p9_ (k:ℤ) (f : SC_) (x:R3) :
   ‖(z4_ k f : C3_) x‖ ≤
     (s9_ (6 / 5) * m8_) * ((2:ℝ) ^ k) ^ (-1 / 2:ℝ) *
       ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^6) ^ (1/6:ℝ) := by
 have h1 := r5_ (p := 6) (by norm_num) k f x
 have h2 := s5_ (p := 6) (by norm_num) k f
 have hdiv : (6:ℝ) / (6 - 1) = 6 / 5 := by norm_num
 have h36 : (3:ℝ) / 6 = 1 / 2 := by norm_num
 rw [hdiv, h36] at h1
 set M : ℝ := (2:ℝ) ^ k
 have hM : 0 < M := by positivity
 have hMexp : M ^ (1/2:ℝ) * M⁻¹ = M ^ (-1 / 2:ℝ) := by
   rw [← Real.rpow_neg_one M, <- rD_ hM]; congr 1; norm_num
 have h6eq : ∀ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖ ^ (6:ℝ)) =
     ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^6 := λ j => by
   congr 1; ext y; exact rN_ _ 6
 simp_rw [h6eq] at h2
 calc ‖(z4_ k f : C3_) x‖
     ≤ s9_ (6 / 5) * M ^ (1/2:ℝ) * (∫ y:R3, ‖(z4_ k f : C3_) y‖ ^ (6:ℝ)) ^ (1/6:ℝ) := h1
   _ ≤ s9_ (6 / 5) * M ^ (1/2:ℝ) * (m8_ * M⁻¹ *
         ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^6) ^ (1/6:ℝ)) :=
       mL_ h2 (mN_ (t3_ _) (by positivity))
   _ = (s9_ (6 / 5) * m8_) * (M ^ (1/2:ℝ) * M⁻¹) *
         ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^6) ^ (1/6:ℝ) := by ring
   _ = (s9_ (6 / 5) * m8_) * M ^ (-1 / 2:ℝ) *
         ∑ j:Fin 3, (∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^6) ^ (1/6:ℝ) := by rw [hMexp]
lemma h2_ {k n : ℤ} (hkn : k ≤ n) (f : SC_) :
  (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) ≤
   ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z9_ ((2:ℝ) ^ n) (by positivity) f : C3_) y (e3 j)‖^2 := by
 have hint_L : ∀ j:Fin 3, Integrable (λ y:R3=> ‖fderiv ℝ (z4_ k f : C3_) y (e3 j)‖^2) volume := λ j => by
  simpa [z3_, r2_] using
   ((schwartzPdc j (z4_ k f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
 have hint_R : ∀ j:Fin 3, Integrable (λ y:R3=> ‖fderiv ℝ (z9_ ((2:ℝ) ^ n) (by positivity) f : C3_) y (e3 j)‖^2) volume := λ j => by
  simpa [z3_, r2_] using
   ((schwartzPdc j (z9_ ((2:ℝ) ^ n) (by positivity) f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
 rw [← integral_finsetSum Finset.univ λ j _ => hint_L j,
  <- integral_finsetSum Finset.univ λ j _ => hint_R j,
  t4_, t4_]
 refine mL_ ?_ (by positivity)
 refine integral_mono (s2_ _) (s2_ _) λ ξ => ?_
 rw [e6_, v9_, nM_, nM_, mul_pow, mul_pow]
 refine mL_ (mR_ ?_ (qN_ _)) (qN_ _)
 have h2k_le : (2:ℝ) ^ k ≤ (2:ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkn
 have h2km1_le : (2:ℝ) ^ (k - 1) ≤ (2:ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
 have hdiff_nn : 0 ≤ v2_ (((2:ℝ) ^ k)⁻¹ • ξ) - v2_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ) := by
  linarith [n2_ (by positivity : (0:ℝ) < (2:ℝ) ^ (k - 1)) h2km1_le ξ]
 have hdiff_le : v2_ (((2:ℝ) ^ k)⁻¹ • ξ) - v2_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ) ≤ v2_ (((2:ℝ) ^ n)⁻¹ • ξ) := by
  have h1 := n2_ (by positivity : (0:ℝ) < (2:ℝ) ^ k) h2k_le ξ
  linarith [t7_ (((2:ℝ) ^ (k - 1))⁻¹ • ξ)]
 simp only [cR_, rQ_ hdiff_nn, rQ_ (t7_ _)]
 exact pL_ hdiff_nn hdiff_le 2
noncomputable def p8_ : ℝ := s9_ 2 * m8_ * Real.sqrt 3
noncomputable def l7_ : ℝ := s9_ (6 / 5) * m8_
lemma n6_ : 0 ≤ p8_ :=
 mN_ (mN_ (t3_ 2) k8_) (Real.sqrt_nonneg 3)
lemma g2_ : 0 ≤ l7_ :=
 mN_ (t3_ (6 / 5)) k8_
lemma j3_ (S : Finset ℤ) (c : ℤ -> ℝ) (hc : ∀ k ∈ S, 0 ≤ c k) :
   (∑ k ∈ S, c k)^4 ≤
     12 * ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j)^2 * c k₃ * c k₄ := by
 let I : ℤ -> ℤ -> ℤ -> ℤ -> ℝ := λ a b d e => if (a ≤ d ∧ b ≤ d ∧ d ≤ e) then 1 else 0
 let Q : ℝ := ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j)^2 * c k₃ * c k₄
 have hQ_eq : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) = Q := by
   have h1 : ∀ d e : ℤ, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
       (if d ≤ e then 1 else 0) * ((∑ j ∈ S.filter (· ≤ d), c j)^2 * c d * c e) := λ d e => by
     by_cases hde : d ≤ e
     · rw [if_pos hde, one_mul]
       have hinner : ∀ a : ℤ, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
           (if a ≤ d then 1 else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) := λ a => by
         by_cases had : a ≤ d
         · rw [if_pos had, one_mul]
           have hrew : ∀ b ∈ S, I a b d e * (c a * c b * c d * c e) =
               if b ≤ d then c a * c b * c d * c e else 0 := λ b _ => by
             dsimp only [I]
             by_cases hbd : b ≤ d
             · rw [if_pos ⟨had, hbd, hde⟩, if_pos hbd, one_mul]
             · rw [if_neg (λ h => hbd h.2.1), if_neg hbd, zero_mul]
           rw [fC_ rfl hrew, <- Finset.sum_filter]
           have hfac : ∀ j ∈ S.filter (· ≤ d), c a * c j * c d * c e = (c a * c d * c e) * c j := λ j _ => by ring
           rw [fC_ rfl hfac, <- Finset.mul_sum]; ring
         · rw [if_neg had, zero_mul]
           refine Finset.sum_eq_zero λ b _ => ?_
           dsimp only [I]; rw [if_neg (λ h => had h.1), zero_mul]
       simp_rw [hinner]
       have hrew2 : ∀ a ∈ S, (if a ≤ d then (1:ℝ) else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) =
           if a ≤ d then c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e else 0 := λ a _ => by
         split_ifs <;> ring
       rw [fC_ rfl hrew2, <- Finset.sum_filter]
       have hfac2 : ∀ j ∈ S.filter (· ≤ d), c j * (∑ i ∈ S.filter (· ≤ d), c i) * c d * c e =
           ((∑ i ∈ S.filter (· ≤ d), c i) * c d * c e) * c j := λ j _ => by ring
       rw [fC_ rfl hfac2, <- Finset.mul_sum]; ring
     · rw [if_neg hde, zero_mul]
       refine Finset.sum_eq_zero λ a _ => Finset.sum_eq_zero λ b _ => ?_
       dsimp only [I]; rw [if_neg (λ h => hde h.2.2), zero_mul]
   have hswap1 : ∀ a : ℤ, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) =
       ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := λ a => by
     rw [Finset.sum_comm]
     refine fC_ rfl λ d _ => Finset.sum_comm
   have hswap2 : ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
       ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := by
     rw [Finset.sum_comm]
     refine fC_ rfl λ d _ => Finset.sum_comm
   calc ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e)
       = ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) :=
           fC_ rfl λ a _ => hswap1 a
     _ = ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := hswap2
     _ = ∑ d ∈ S, ∑ e ∈ S, (if d ≤ e then (1:ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j)^2 * c d * c e) :=
           fC_ rfl λ d _ => fC_ rfl λ e _ => h1 d e
     _ = ∑ e ∈ S, ∑ d ∈ S, (if d ≤ e then (1:ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j)^2 * c d * c e) :=
           Finset.sum_comm
     _ = Q := by
           dsimp only [Q]
           refine fC_ rfl λ e _ => ?_
           have hrew : ∀ d ∈ S, (if d ≤ e then (1:ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j)^2 * c d * c e) =
               if d ≤ e then (∑ j ∈ S.filter (· ≤ d), c j)^2 * c d * c e else 0 := λ d _ => by
             split_ifs <;> ring
           rw [fC_ rfl hrew, <- Finset.sum_filter]
 have h12 : ∀ x₀ x₁ x₂ x₃ : ℤ,
     (1:ℝ) ≤ I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
               I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
               I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
               I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃ := λ x₀ x₁ x₂ x₃ => by
   have hnn : ∀ a b d e, (0:ℝ) ≤ I a b d e := λ a b d e => by dsimp only [I]; split_ifs <;> norm_num
   have hone : ∀ a b d e, a ≤ d -> b ≤ d -> d ≤ e -> I a b d e = 1 := λ a b d e h1 h2 h3 => by
     dsimp only [I]; rw [if_pos ⟨h1, h2, h3⟩]
   have hmax : (x₁ ≤ x₀ ∧ x₂ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₂ ≤ x₁ ∧ x₃ ≤ x₁) ∨
       (x₀ ≤ x₂ ∧ x₁ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₀ ≤ x₃ ∧ x₁ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
   rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
   · have h2nd : (x₂ ≤ x₁ ∧ x₃ ≤ x₁) ∨ (x₁ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₁ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
     rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
     · linarith [hone x₂ x₃ x₁ x₀ a b h1, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀, hnn x₂ x₃ x₀ x₁,
         hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₁ x₃ x₂ x₀ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₂ x₃ x₀, hnn x₂ x₃ x₀ x₁,
         hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₁ x₂ x₃ x₀ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₂ x₃ x₀ x₁,
         hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
   · have h2nd : (x₂ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₀ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
     rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
     · linarith [hone x₂ x₃ x₀ x₁ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₃ x₂ x₁ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₂ x₃ x₁ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
   · have h2nd : (x₁ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₃ ≤ x₁) ∨ (x₀ ≤ x₃ ∧ x₁ ≤ x₃) := by omega
     rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
     · linarith [hone x₁ x₃ x₀ x₂ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₃ x₁ x₂ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₁ x₃ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₁ x₃ x₂ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
         hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
   · have h2nd : (x₁ ≤ x₀ ∧ x₂ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₂ ≤ x₁) ∨ (x₀ ≤ x₂ ∧ x₁ ≤ x₂) := by omega
     rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
     · linarith [hone x₁ x₂ x₀ x₃ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
         hnn x₀ x₁ x₃ x₂, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₂ x₁ x₃ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
         hnn x₀ x₁ x₃ x₂, hnn x₁ x₂ x₀ x₃, hnn x₀ x₁ x₂ x₃]
     · linarith [hone x₀ x₁ x₂ x₃ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
         hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
         hnn x₀ x₁ x₃ x₂, hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃]
 have hexpand : (∑ k ∈ S, c k)^4 =
     ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, c x₀ * c x₁ * c x₂ * c x₃ := by
   have h4 : ∀ a:ℝ, a^4 = a * (a * (a * a)) := λ a => by ring
   rw [h4]
   simp_rw [Finset.sum_mul, Finset.mul_sum]
   refine fC_ rfl λ _ _ => fC_ rfl λ _ _ =>
     fC_ rfl λ _ _ => fC_ rfl λ _ _ => by ring
 rw [hexpand]
 have hterm_le : ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, c x₀ * c x₁ * c x₂ * c x₃ ≤
     ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
       (I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
        I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
        I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
        I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃) * (c x₀ * c x₁ * c x₂ * c x₃) := by
   refine fL_ λ x₀ h₀ => fL_ λ x₁ h₁ =>
     fL_ λ x₂ h₂ => fL_ λ x₃ h₃ => ?_
   have hcp : 0 ≤ c x₀ * c x₁ * c x₂ * c x₃ :=
     mN_ (mN_ (mN_ (hc x₀ h₀) (hc x₁ h₁)) (hc x₂ h₂)) (hc x₃ h₃)
   simpa only [one_mul] using mR_ (h12 x₀ x₁ x₂ x₃) hcp
 have hQ_prod : ∀ σ : Equiv.Perm (Fin 4),
     ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
       I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
         (c x₀ * c x₁ * c x₂ * c x₃) = Q := λ σ => by
   let P : Finset (Fin 4 -> ℤ) := Fintype.piFinset λ _ => S
   have htoPi : ∀ F : (Fin 4 -> ℤ) -> ℝ,
       ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] = ∑ v ∈ P, F v := λ F => by
     let e : (((ℤ × ℤ) × ℤ) × ℤ) ≃ (Fin 4 -> ℤ) :=
       { toFun := λ p => ![p.1.1.1, p.1.1.2, p.1.2, p.2]
         invFun := λ v => (((v 0, v 1), v 2), v 3)
         left_inv := λ ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
         right_inv := λ v => by ext i; fin_cases i <;> rfl }
     rw [← Finset.sum_product', <- Finset.sum_product', <- Finset.sum_product']
     have hcard : ∀ p : ((ℤ × ℤ) × ℤ) × ℤ, p ∈ ((S ×ˢ S) ×ˢ S) ×ˢ S ↔ e p ∈ P := λ ⟨⟨⟨a, b⟩, d⟩, f⟩ => by
       simp only [Finset.mem_product, P, Fintype.mem_piFinset, e]
       constructor
       · rintro ⟨⟨⟨ha, hb⟩, hd⟩, hf⟩ i
         fin_cases i <;> assumption
       · intro h
         exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
     refine Finset.sum_nbij e (λ p hp => (hcard p).mp hp)
       (λ _ _ _ _ h => e.injective h)
       (λ v hv => ⟨e.symm v, (hcard _).mpr (by rw [e.apply_symm_apply]; exact hv), e.apply_symm_apply v⟩)
       (λ _ _ => rfl)
   have hprod_perm : ∀ v : Fin 4 -> ℤ, c (v 0) * c (v 1) * c (v 2) * c (v 3) =
       c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) := λ v => by
     have h1 : c (v 0) * c (v 1) * c (v 2) * c (v 3) = ∏ i : Fin 4, c (v i) := by
       simp [Fin.prod_univ_four, mul_assoc]
     have h2 : c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) = ∏ i : Fin 4, c (v (σ i)) := by
       simp [Fin.prod_univ_four, mul_assoc]
     rw [h1, h2]
     exact (Equiv.prod_comp σ λ i => c (v i)).symm
   have hrew_L : (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
       I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
         (c x₀ * c x₁ * c x₂ * c x₃)) =
       ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) :=
     htoPi (λ v => I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))
   rw [hrew_L]
   have hbij : ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) =
       ∑ v ∈ P, I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) := by
     refine Finset.sum_nbij (λ v i => v (σ i))
       (λ v hv => Fintype.mem_piFinset.mpr λ i => Fintype.mem_piFinset.mp hv (σ i))
       (λ u _ v _ huv => funext λ i => by
         have := congrFun huv (σ.symm i); simpa using this)
       (λ w hw => ⟨λ i => w (σ.symm i),
         Fintype.mem_piFinset.mpr λ i => Fintype.mem_piFinset.mp hw (σ.symm i),
         funext λ i => by simp⟩)
       (λ v _ => by rw [hprod_perm v])
   rw [hbij, <- htoPi (λ v => I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))]
   exact hQ_eq
 refine hterm_le.trans_eq ?_
 simp only [add_mul, Finset.sum_add_distrib]
 have hP : ∀ (i₀ i₁ i₂ i₃ : Fin 4),
     ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) = Finset.univ →
     (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
       I (![x₀, x₁, x₂, x₃] i₀) (![x₀, x₁, x₂, x₃] i₁) (![x₀, x₁, x₂, x₃] i₂) (![x₀, x₁, x₂, x₃] i₃) *
         (c x₀ * c x₁ * c x₂ * c x₃)) = Q := λ i₀ i₁ i₂ i₃ hsurj => by
   let f : Fin 4 -> Fin 4 := ![i₀, i₁, i₂, i₃]
   have hsur : Function.Surjective f := λ y => by
     have hy : y ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) := by rw [hsurj]; exact mU_ y
     simp only [Finset.mem_insert, Finset.mem_singleton] at hy
     rcases hy with rfl | rfl | rfl | rfl
     · exact ⟨0, rfl⟩
     · exact ⟨1, rfl⟩
     · exact ⟨2, rfl⟩
     · exact ⟨3, rfl⟩
   exact hQ_prod (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩)
 have e1 := hP 2 3 1 0 (by decide)
 have e2 := hP 1 3 2 0 (by decide)
 have e3 := hP 1 2 3 0 (by decide)
 have e4 := hP 2 3 0 1 (by decide)
 have e5 := hP 0 3 2 1 (by decide)
 have e6 := hP 0 2 3 1 (by decide)
 have e7 := hP 1 3 0 2 (by decide)
 have e8 := hP 0 3 1 2 (by decide)
 have e9 := hP 0 1 3 2 (by decide)
 have e10 := hP 1 2 0 3 (by decide)
 have e11 := hP 0 2 1 3 (by decide)
 have e12 := hP 0 1 2 3 (by decide)
 simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
 rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
 ring
lemma j8_ (m k₃:ℤ) :
   ∑ j ∈ Finset.Ioc m k₃, (2:ℝ) ^ ((j:ℝ) / 2) ≤ 4 * (2:ℝ) ^ ((k₃:ℝ) / 2) := by
 by_cases hmk : k₃ ≤ m
 · have hemp : Finset.Ioc m k₃ = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hmk)
   rw [hemp, Finset.sum_empty]; positivity
 · push_neg at hmk
   have hq_le : (2:ℝ) ^ (-(1/2:ℝ)) ≤ 3 / 4 := by
     have h1 : (4/3:ℝ) ≤ (2:ℝ) ^ (1/2:ℝ) := by
       rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
     rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
     calc ((2:ℝ) ^ (1/2:ℝ))⁻¹ ≤ (4/3:ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
       _ = 3 / 4 := by norm_num
   have hgeom : ∀ d : ℕ, ∑ r ∈ Finset.range d, ((2:ℝ) ^ (-(1/2:ℝ))) ^ r ≤ 4 := λ d => by
     induction d with
     | zero => simp
     | succ d ih =>
       rw [Finset.sum_range_succ']
       simp only [pow_zero, pow_succ', <- Finset.mul_sum]
       have hsum_nn : 0 ≤ ∑ r ∈ Finset.range d, ((2:ℝ) ^ (-(1/2:ℝ))) ^ r :=
         fS_ λ _ _ => by positivity
       nlinarith [rP_ (by norm_num : (0:ℝ) ≤ 2) (-(1/2:ℝ))]
   have hbij : ∑ j ∈ Finset.Ioc m k₃, (2:ℝ) ^ ((j:ℝ) / 2) =
       (2:ℝ) ^ ((k₃:ℝ) / 2) * ∑ r ∈ Finset.range (k₃ - m).toNat, ((2:ℝ) ^ (-(1/2:ℝ))) ^ r := by
     rw [Finset.mul_sum]
     refine Finset.sum_nbij (λ j => (k₃ - j).toNat)
       (λ j hj => by simp only [Finset.mem_Ioc] at hj; simp only [fI_]; omega)
       (λ a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega)
       (λ r hr => ⟨k₃ - (r:ℤ), by simp only [Finset.mem_coe, fI_] at hr; simp only [Finset.mem_coe, Finset.mem_Ioc]; omega,
         by simp only [Finset.mem_coe, fI_] at hr; dsimp only; omega⟩)
       (λ j hj => by
         simp only [Finset.mem_Ioc] at hj
         rw [← rN_ ((2:ℝ) ^ (-(1/2:ℝ))), <- rM_ (by norm_num : (0:ℝ) ≤ 2),
           <- rD_ (by norm_num : (0:ℝ) < 2)]
         congr 1
         have hcast : (((k₃ - j).toNat:ℕ):ℝ) = (k₃:ℝ) - (j:ℝ) := by
           exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ k₃ - j))
         rw [hcast]; ring)
   rw [hbij, mul_comm]
   exact mR_ (hgeom _) (by positivity)
noncomputable def w4_ : ℝ :=
 12 * (24 * p8_)^2 * (3 * l7_^2) * (2 / (1 - (2:ℝ) ^ (-(1/2:ℝ))))
lemma t6_ : 0 ≤ w4_ := by
 unfold w4_
 have h1 : (2:ℝ) ^ (-(1/2:ℝ)) < 1 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num : (1:ℝ)^2 < 2))
 have h2 : 0 < 1 - (2:ℝ) ^ (-(1/2:ℝ)) := sub_pos.mpr h1
 exact mN_ (mN_ (mN_ (by positivity) (by positivity)) (by positivity)) (div_nonneg (by norm_num) h2.le)
lemma i2_ {a b : ℝ} (hab : a ≤ b) (n:ℤ) (u : ℝ -> SC_)
   {η A2 : ℝ} (hη : 0 ≤ η) (hA2 : 0 ≤ A2)
   (hgrad : ∀ t ∈ Icc a b, ∀ j:Fin 3,
     ∫ x:R3, ‖fderiv ℝ (z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x (e3 j)‖^2 ≤ η^2)
   (hcont : ∀ k ≤ n, ∀ j:Fin 3,
     ContinuousOn (λ t:ℝ=> (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ)) (Icc a b))
   (hLTS : ∀ m : ℤ, m ≤ n →
     ∑ k ∈ Finset.Ioc m n, ∑ j:Fin 3,
       ∫ t in Icc a b, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) ≤ A2) :
   ∫⁻ t in Icc a b, (⨆ x:R3, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ) ^ (4:ℝ) ≤
     ENNReal.ofReal (w4_ * η^2 * A2) := by
 let g : ℤ -> ℝ -> ℝ := λ k t =>
   ∑ j:Fin 3, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ)
 let c : ℤ -> ℝ -> ℝ := λ k t =>
   min (p8_ * (2:ℝ) ^ ((k:ℝ) / 2) * (6 * η)) (l7_ * (2:ℝ) ^ (-(k:ℝ) / 2) * g k t)
 have hg_nn : ∀ k t, 0 ≤ g k t := λ k t =>
   fS_ λ _ _ => rP_ (iN_ λ _ => by positivity) _
 have hc_nn : ∀ k t, 0 ≤ c k t := λ k t =>
   le_min (mN_ (mN_ n6_ (by positivity)) (by positivity))
     (mN_ (mN_ g2_ (by positivity)) (hg_nn k t))
 have hc_cont : ∀ k ≤ n, ContinuousOn (c k) (Icc a b) := λ k hkn =>
   (continuous_fst.min continuous_snd).comp_continuousOn
     (continuousOn_const.prodMk (continuousOn_const.mul (continuousOn_finsetSum _ λ j _ => hcont k hkn j)))
 have hPdy_le_c : ∀ t ∈ Icc a b, ∀ k ≤ n, ∀ x:R3, ‖(z4_ k (u t) : C3_) x‖ ≤ c k t := λ t ht k hkn x => by
   have h2p : ((2:ℝ) ^ k) ^ (1/2:ℝ) = (2:ℝ) ^ ((k:ℝ) / 2) := by
     rw [← Real.rpow_intCast (2:ℝ) k, <- rM_ (by norm_num : (0:ℝ) ≤ 2)]; ring_nf
   have h2m : ((2:ℝ) ^ k) ^ (-1 / 2:ℝ) = (2:ℝ) ^ (-(k:ℝ) / 2) := by
     rw [← Real.rpow_intCast (2:ℝ) k, <- rM_ (by norm_num : (0:ℝ) ≤ 2)]; ring_nf
   refine le_min ?_ ?_
   · have hb2 := o0_ k (u t) x
     rw [h2p] at hb2
     refine hb2.trans ?_
     change p8_ * (2:ℝ) ^ ((k:ℝ) / 2) *
         (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) ≤ _
     refine mL_ ?_ (mN_ n6_ (by positivity))
     have hsum3 : ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) y (e3 j)‖^2 ≤ (6 * η)^2 := by
       have h1 : ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) y (e3 j)‖^2 ≤
           ∑ _j:Fin 3, η^2 := (h2_ hkn (u t)).trans (fL_ λ j _ => hgrad t ht j)
       have h2 : ∑ _j:Fin 3, η^2 = 3 * η^2 := by simp
       nlinarith [qN_ η]
     have hpow := rL_ (fS_ λ _ _ => iN_ λ _ => by positivity) hsum3 (by positivity : (0:ℝ) ≤ 1 / 2)
     rw [← rN_ (6 * η) 2, <- rM_ (by positivity)] at hpow
     norm_num at hpow; exact hpow
   · have hb6 := p9_ k (u t) x
     rw [h2m] at hb6; exact hb6
 let F : ℕ -> ℝ -> ℝ≥0∞ := λ N t =>
   ENNReal.ofReal ((∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)^4)
 have hF_mono : Monotone F := λ N₁ N₂ hN t => by
   refine oL_ (pL_ (fS_ λ k _ => hc_nn k t) ?_ 4)
   refine Finset.sum_le_sum_of_subset_of_nonneg (λ k hk => ?_) (λ k _ _ => hc_nn k t)
   simp only [Finset.mem_Ioc] at hk ⊢; omega
 have hF_aem : ∀ N : ℕ, AEMeasurable (F N) (volume.restrict (Icc a b)) := λ N => by
   have hcsum : ContinuousOn (λ t:ℝ=> (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)^4) (Icc a b) :=
     (continuousOn_finsetSum _ λ k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
   exact (ENNReal.continuous_ofReal.comp_continuousOn hcsum).aemeasurable mI_
 have hpt : ∀ t ∈ Icc a b,
     (⨆ x:R3, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ) ^ (4:ℝ) ≤ ⨆ N : ℕ, F N t := λ t ht => by
   have hsup : (⨆ x:R3, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ) ≤
       ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t) := by
     refine iSup_le λ x => ?_
     have htend := k3_ (u t) x
     have htend_shift : Filter.Tendsto (λ N:ℕ=> (z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x)
         Filter.atTop (nhds 0) := by
       rw [Metric.tendsto_atTop] at htend ⊢
       intro ε hε
       obtain ⟨N₀, hN₀⟩ := htend ε hε
       refine ⟨(N₀ + n.natAbs + 1), λ N hN => ?_⟩
       have hm : ∃ M : ℕ, n - (N:ℤ) = -(M:ℤ) ∧ N₀ ≤ M :=
         ⟨(N - n).toNat, by omega, by omega⟩
       obtain ⟨M, hMeq, hMge⟩ := hm
       have h1 := hN₀ M hMge
       simpa only [← hMeq] using h1
     have hle_N : ∀ N : ℕ, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x -
         (z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ ≤
         ∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t := λ N => by
       rw [j6_ (by omega : n - (N:ℤ) ≤ n) (u t) x]
       exact (norm_sum_le _ _).trans (fL_ λ k hk => hPdy_le_c t ht k (Finset.mem_Ioc.mp hk).2 x)
     have hle_e : ∀ N : ℕ, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ ≤
         ‖(z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ₑ +
         ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t) := λ N => by
       have htri : ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ ≤
           ‖(z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ₑ +
           ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x -
             (z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ₑ := by
         have heq : (z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x =
             (z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x +
             ((z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x -
               (z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x) := by ring
         conv_lhs => rw [heq]
         exact enorm_add_le _ _
       refine htri.trans (aL_ le_rfl ?_)
       rw [← ofReal_norm]
       exact (oL_ (hle_N N)).trans
         (le_iSup (λ M:ℕ=> ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t)) N)
     have htend_e1 : Filter.Tendsto (λ N:ℕ=> ‖(z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ₑ)
         Filter.atTop (nhds 0) := by
       simpa only [enorm_zero] using htend_shift.enorm
     have htend_e : Filter.Tendsto (λ N:ℕ=> ‖(z9_ ((2:ℝ) ^ (n - (N:ℤ))) (by positivity) (u t) : C3_) x‖ₑ +
         ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t))
         Filter.atTop (nhds (0 + ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t))) :=
       htend_e1.add tendsto_const_nhds
     have hlim := ge_of_tendsto htend_e (Filter.Eventually.of_forall hle_e)
     simpa only [zero_add] using hlim
   have hpow := eP_ hsup (by norm_num : (0:ℝ) ≤ 4)
   refine hpow.trans ?_
   have hmono_rpow : Monotone (λ y : ℝ≥0∞ => y ^ (4:ℝ)) := λ _ _ h => eP_ h (by norm_num)
   have hiSup_pow : (⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)) ^ (4:ℝ) =
       ⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)) ^ (4:ℝ) := by
     refine le_antisymm ?_ (iSup_le λ N => hmono_rpow (le_iSup (λ M:ℕ=> ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t)) N))
     have hle4 : ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t) ≤
         (⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)) ^ (4:ℝ)) ^ (1/4:ℝ) := by
       refine iSup_le λ N => ?_
       have h1 : (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N:ℤ)) n, c k t)) ^ (4:ℝ) ≤
           ⨆ M : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t)) ^ (4:ℝ) :=
         le_iSup (λ M:ℕ=> (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M:ℤ)) n, c k t)) ^ (4:ℝ)) N
       have h2 := eP_ h1 (by norm_num : (0:ℝ) ≤ 1 / 4)
       rw [← eR2_, show (4:ℝ) * (1/4:ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
       exact h2
     have h3 := eP_ hle4 (by norm_num : (0:ℝ) ≤ 4)
     rw [← eR2_, show (1/4:ℝ) * (4:ℝ) = 1 by norm_num, ENNReal.rpow_one] at h3
     exact h3
   rw [hiSup_pow]
   refine iSup_mono λ N => le_of_eq ?_
   dsimp only [F]
   rw [ENNReal.ofReal_pow (fS_ λ k _ => hc_nn k t),
     show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
 calc ∫⁻ t in Icc a b, (⨆ x:R3, ‖(z9_ ((2:ℝ) ^ n) (by positivity) (u t) : C3_) x‖ₑ) ^ (4:ℝ)
     ≤ ∫⁻ t in Icc a b, ⨆ N : ℕ, F N t :=
       setLIntegral_mono_ae' mI_ (ae_of_all _ λ t ht => hpt t ht)
   _ = ⨆ N : ℕ, ∫⁻ t in Icc a b, F N t :=
       lintegral_iSup' hF_aem (ae_of_all _ λ t N₁ N₂ hN => hF_mono hN t)
   _ ≤ ENNReal.ofReal (w4_ * η^2 * A2) := by
       refine iSup_le λ N => ?_
       set m : ℤ := n - (N:ℤ)
       set S : Finset ℤ := Finset.Ioc m n
       have hcont_F : ContinuousOn (λ t:ℝ=> (∑ k ∈ S, c k t)^4) (Icc a b) :=
         (continuousOn_finsetSum S λ k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
       have hint_F : IntegrableOn (λ t:ℝ=> (∑ k ∈ S, c k t)^4) (Icc a b) volume :=
         hcont_F.integrableOn_Icc
       rw [← oE_ hint_F (ae_of_all _ λ t => by positivity)]
       refine oL_ ?_
       have hpt_12 : ∀ t ∈ Icc a b, (∑ k ∈ S, c k t)^4 ≤
           12 * (24 * p8_ * η)^2 * l7_^2 *
             ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (g k₃ t * g k₄ t) := λ t _ => by
         refine (j3_ S (λ k => c k t) λ k _ => hc_nn k t).trans ?_
         have hinner : ∀ k₄ ∈ S, ∀ k₃ ∈ S.filter (· ≤ k₄),
             (∑ j ∈ S.filter (· ≤ k₃), c j t)^2 * c k₃ t * c k₄ t ≤
               (24 * p8_ * η)^2 * l7_^2 *
                 ((2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (g k₃ t * g k₄ t)) := λ k₄ _ k₃ _ => by
           have hsum_j : ∑ j ∈ S.filter (· ≤ k₃), c j t ≤ (24 * p8_ * η) * (2:ℝ) ^ ((k₃:ℝ) / 2) := by
             have hsub : S.filter (· ≤ k₃) ⊆ Finset.Ioc m k₃ := λ j hj => by
               simp only [Finset.mem_filter, Finset.mem_Ioc, S] at hj ⊢; omega
             calc ∑ j ∈ S.filter (· ≤ k₃), c j t
                 ≤ ∑ j ∈ S.filter (· ≤ k₃), p8_ * (2:ℝ) ^ ((j:ℝ) / 2) * (6 * η) :=
                   fL_ λ j _ => min_le_left _ _
               _ ≤ ∑ j ∈ Finset.Ioc m k₃, p8_ * (2:ℝ) ^ ((j:ℝ) / 2) * (6 * η) :=
                   Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ =>
                     mN_ (mN_ n6_ (by positivity)) (by positivity)
               _ = (6 * p8_ * η) * ∑ j ∈ Finset.Ioc m k₃, (2:ℝ) ^ ((j:ℝ) / 2) := by
                   rw [Finset.mul_sum]; refine fC_ rfl λ j _ => by ring
               _ ≤ (6 * p8_ * η) * (4 * (2:ℝ) ^ ((k₃:ℝ) / 2)) :=
                   mL_ (j8_ m k₃) (mN_ (mN_ (by norm_num) n6_) hη)
               _ = (24 * p8_ * η) * (2:ℝ) ^ ((k₃:ℝ) / 2) := by ring
           have hsq : (∑ j ∈ S.filter (· ≤ k₃), c j t)^2 ≤ (24 * p8_ * η)^2 * (2:ℝ) ^ (k₃:ℝ) := by
             have h1 := pL_ (fS_ λ _ _ => hc_nn _ _) hsum_j 2
             rw [mul_pow, <- rN_ ((2:ℝ) ^ ((k₃:ℝ) / 2)) 2,
               <- rM_ (by norm_num : (0:ℝ) ≤ 2)] at h1
             have h2 : ((k₃:ℝ) / 2) * ((2:ℕ):ℝ) = (k₃:ℝ) := by norm_num
             rwa [h2] at h1
           have hk3 : c k₃ t ≤ l7_ * (2:ℝ) ^ (-(k₃:ℝ) / 2) * g k₃ t := min_le_right _ _
           have hk4 : c k₄ t ≤ l7_ * (2:ℝ) ^ (-(k₄:ℝ) / 2) * g k₄ t := min_le_right _ _
           have hmul1 : (∑ j ∈ S.filter (· ≤ k₃), c j t)^2 * c k₃ t * c k₄ t ≤
               ((24 * p8_ * η)^2 * (2:ℝ) ^ (k₃:ℝ)) *
               (l7_ * (2:ℝ) ^ (-(k₃:ℝ) / 2) * g k₃ t) *
               (l7_ * (2:ℝ) ^ (-(k₄:ℝ) / 2) * g k₄ t) :=
             mD_ (mD_ hsq hk3 (hc_nn k₃ t) (by positivity)) hk4 (hc_nn k₄ t)
               (mN_ (by positivity) (mN_ (mN_ g2_ (by positivity)) (hg_nn k₃ t)))
           refine hmul1.trans_eq ?_
           have hexp : (2:ℝ) ^ (k₃:ℝ) * (2:ℝ) ^ (-(k₃:ℝ) / 2) * (2:ℝ) ^ (-(k₄:ℝ) / 2) =
               (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) := by
             rw [← rD_ (by norm_num : (0:ℝ) < 2), <- rD_ (by norm_num : (0:ℝ) < 2)]
             congr 1; push_cast; ring
           calc ((24 * p8_ * η)^2 * (2:ℝ) ^ (k₃:ℝ)) *
                 (l7_ * (2:ℝ) ^ (-(k₃:ℝ) / 2) * g k₃ t) *
                 (l7_ * (2:ℝ) ^ (-(k₄:ℝ) / 2) * g k₄ t)
               = (24 * p8_ * η)^2 * l7_^2 *
                 (((2:ℝ) ^ (k₃:ℝ) * (2:ℝ) ^ (-(k₃:ℝ) / 2) * (2:ℝ) ^ (-(k₄:ℝ) / 2)) * (g k₃ t * g k₄ t)) := by ring
             _ = (24 * p8_ * η)^2 * l7_^2 * ((2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (g k₃ t * g k₄ t)) := by
                 rw [hexp]
         have hsum_le := fL_ λ k₄ hk₄ => fL_ λ k₃ hk₃ => hinner k₄ hk₄ k₃ hk₃
         simp_rw [← Finset.mul_sum] at hsum_le
         have h12 := mL_ hsum_le (by norm_num : (0:ℝ) ≤ 12)
         linarith
       have hint_gg : ∀ k₃ ∈ S, ∀ k₄ ∈ S, IntegrableOn (λ t:ℝ=> g k₃ t * g k₄ t) (Icc a b) volume := λ k₃ hk₃ k₄ hk₄ =>
         ((continuousOn_finsetSum _ λ j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).mul
          (continuousOn_finsetSum _ λ j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j)).integrableOn_Icc
       have hint_RHS : IntegrableOn (λ t:ℝ=> 12 * (24 * p8_ * η)^2 * l7_^2 *
           ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (g k₃ t * g k₄ t)) (Icc a b) volume :=
         (integrable_finsetSum S λ k₄ hk₄ =>
           integrable_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
             (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _).const_mul _
       have hint_mono := setIntegral_mono_on hint_F hint_RHS mI_ hpt_12
       rw [integral_const_mul, integral_finsetSum S λ k₄ hk₄ =>
         integrable_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
           (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _] at hint_mono
       have hsum_swap : ∑ k₄ ∈ S, ∫ t in Icc a b, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (g k₃ t * g k₄ t) =
           ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t := by
         refine fC_ rfl λ k₄ hk₄ => ?_
         rw [integral_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
           (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _]
         refine fC_ rfl λ k₃ _ => integral_const_mul _ _
       rw [hsum_swap] at hint_mono
       let an : ℤ -> ℝ := λ k => (∫ t in Icc a b, (g k t)^2) ^ (1/2:ℝ)
       have han_nn : ∀ k, 0 ≤ an k := λ k => rP_ (iN_ λ _ => qN_ _) _
       have hcs : ∀ k₃ ∈ S, ∀ k₄ ∈ S, ∫ t in Icc a b, g k₃ t * g k₄ t ≤ an k₃ * an k₄ := λ k₃ hk₃ k₄ hk₄ => by
         have h2_3 : IntegrableOn (λ t:ℝ=> (g k₃ t)^2) (Icc a b) volume :=
           ((continuousOn_finsetSum _ λ j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).pow 2).integrableOn_Icc
         have h2_4 : IntegrableOn (λ t:ℝ=> (g k₄ t)^2) (Icc a b) volume :=
           ((continuousOn_finsetSum _ λ j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j).pow 2).integrableOn_Icc
         by_cases h3z : an k₃ = 0
         · have hI3 : ∫ t in Icc a b, (g k₃ t)^2 = 0 := by
             have hsq : an k₃^2 = ∫ t in Icc a b, (g k₃ t)^2 := by
               dsimp only [an]; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]; norm_num
             rw [← hsq, h3z]; norm_num
           have hae := (integral_eq_zero_iff_of_nonneg (λ _ => qN_ _) h2_3).mp hI3
           have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
             refine integral_eq_zero_of_ae ?_
             filter_upwards [hae] with t ht
             have : g k₃ t = 0 := eq_zero_of_pow_eq_zero ht
             simp [this]
           rw [hzero, h3z, zero_mul]
         · by_cases h4z : an k₄ = 0
           · have hI4 : ∫ t in Icc a b, (g k₄ t)^2 = 0 := by
               have hsq : an k₄^2 = ∫ t in Icc a b, (g k₄ t)^2 := by
                 dsimp only [an]; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]; norm_num
               rw [← hsq, h4z]; norm_num
             have hae := (integral_eq_zero_iff_of_nonneg (λ _ => qN_ _) h2_4).mp hI4
             have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
               refine integral_eq_zero_of_ae ?_
               filter_upwards [hae] with t ht
               have : g k₄ t = 0 := eq_zero_of_pow_eq_zero ht
               simp [this]
             rw [hzero, h4z, mul_zero]
           · have h3p : 0 < an k₃ := lt_of_le_of_ne (han_nn k₃) (Ne.symm h3z)
             have h4p : 0 < an k₄ := lt_of_le_of_ne (han_nn k₄) (Ne.symm h4z)
             have hpt_amgm : ∀ t ∈ Icc a b, g k₃ t * g k₄ t ≤
                 (1 / 2) * (an k₄ / an k₃) * (g k₃ t)^2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t)^2 := λ t _ => by
               have hsq : 0 ≤ (an k₄ * g k₃ t - an k₃ * g k₄ t)^2 := qN_ _
               have hmul : 2 * (an k₃ * an k₄) * (g k₃ t * g k₄ t) ≤
                   an k₄^2 * (g k₃ t)^2 + an k₃^2 * (g k₄ t)^2 := by linarith
               have hdiv := dR_ hmul (mul_pos (by norm_num : (0:ℝ) < 2) (mul_pos h3p h4p)).le
               have hL : 2 * (an k₃ * an k₄) * (g k₃ t * g k₄ t) / (2 * (an k₃ * an k₄)) = g k₃ t * g k₄ t := by
                 field_simp [h3p.ne', h4p.ne']
               have hR : (an k₄^2 * (g k₃ t)^2 + an k₃^2 * (g k₄ t)^2) / (2 * (an k₃ * an k₄)) =
                   (1 / 2) * (an k₄ / an k₃) * (g k₃ t)^2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t)^2 := by
                 field_simp [h3p.ne', h4p.ne']
               rwa [hL, hR] at hdiv
             have hint_amgm : IntegrableOn (λ t:ℝ=> (1 / 2) * (an k₄ / an k₃) * (g k₃ t)^2 +
                 (1 / 2) * (an k₃ / an k₄) * (g k₄ t)^2) (Icc a b) volume :=
               (h2_3.const_mul _).add (h2_4.const_mul _)
             calc ∫ t in Icc a b, g k₃ t * g k₄ t
                 ≤ ∫ t in Icc a b, (1 / 2) * (an k₄ / an k₃) * (g k₃ t)^2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t)^2 :=
                   setIntegral_mono_on (hint_gg k₃ hk₃ k₄ hk₄) hint_amgm mI_ hpt_amgm
               _ = (1 / 2) * (an k₄ / an k₃) * (∫ t in Icc a b, (g k₃ t)^2) +
                   (1 / 2) * (an k₃ / an k₄) * (∫ t in Icc a b, (g k₄ t)^2) := by
                   have hadd := integral_add (h2_3.const_mul ((1 / 2) * (an k₄ / an k₃))) (h2_4.const_mul ((1 / 2) * (an k₃ / an k₄)))
                   rw [hadd, integral_const_mul, integral_const_mul]
               _ = an k₃ * an k₄ := by
                   have hI3 : ∫ t in Icc a b, (g k₃ t)^2 = an k₃^2 := by
                     dsimp only [an]; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]; norm_num
                   have hI4 : ∫ t in Icc a b, (g k₄ t)^2 = an k₄^2 := by
                     dsimp only [an]; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]; norm_num
                   rw [hI3, hI4]; field_simp [h3p.ne', h4p.ne']; ring
       have hschur : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (an k₃ * an k₄) ≤
           (2 / (1 - (2:ℝ) ^ (-(1/2:ℝ)))) * ∑ k ∈ S, (an k)^2 := by
         have hle_schur := g5_ S (α := 1 / 2) (by norm_num) an an (λ k _ => han_nn k) (λ k _ => han_nn k)
         have hsq_half : (∑ k ∈ S, (an k)^2) ^ (1/2:ℝ) * (∑ k ∈ S, (an k)^2) ^ (1/2:ℝ) =
             ∑ k ∈ S, (an k)^2 := by
           by_cases hz : ∑ k ∈ S, (an k)^2 = 0
           · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
           · have hpos : 0 < ∑ k ∈ S, (an k)^2 :=
               lt_of_le_of_ne (fS_ λ _ _ => qN_ _) (Ne.symm hz)
             rw [← rD_ hpos]; norm_num
         rw [mul_assoc, hsq_half] at hle_schur
         have hrew : ∀ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (an k₃ * an k₄) ≤
             ∑ k₃ ∈ S, (2:ℝ) ^ (-(1 / 2 * |(k₃ - k₄:ℝ)|)) * an k₃ * an k₄ := λ k₄ _ => by
           calc ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (an k₃ * an k₄)
               = ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (-(1 / 2 * |(k₃ - k₄:ℝ)|)) * an k₃ * an k₄ := by
                 refine fC_ rfl λ k₃ hk₃ => ?_
                 have hle : (k₃:ℝ) ≤ (k₄:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk₃).2
                 rw [abs_of_nonpos (sub_nonpos.mpr hle), mul_assoc]
                 congr 2; push_cast; ring
             _ ≤ ∑ k₃ ∈ S, (2:ℝ) ^ (-(1 / 2 * |(k₃ - k₄:ℝ)|)) * an k₃ * an k₄ :=
                 Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                   λ _ _ _ => mN_ (mN_ (by positivity) (han_nn _)) (han_nn _)
         exact ((fL_ hrew).trans_eq Finset.sum_comm).trans hle_schur
       have han_sum_le : ∑ k ∈ S, (an k)^2 ≤ 3 * A2 := by
         have hk_bound : ∀ k ∈ S, (an k)^2 ≤
             3 * ∑ j:Fin 3, ∫ t in Icc a b, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := λ k hk => by
           have hsq : (an k)^2 = ∫ t in Icc a b, (g k t)^2 := by
             dsimp only [an]; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => qN_ _)]; norm_num
           rw [hsq]
           have hpt3 : ∀ t ∈ Icc a b, (g k t)^2 ≤
               3 * ∑ j:Fin 3, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := λ t _ => by
             dsimp only [g]
             simp only [Fin.sum_univ_three]
             have hsq6 : ∀ j:Fin 3,
                 ((∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ))^2 =
                   (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := λ j => by
               rw [← rN_ _ 2, <- rM_ (iN_ λ _ => by positivity)]; norm_num
             rw [← hsq6 0, <- hsq6 1, <- hsq6 2]
             nlinarith [qN_ ((∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 0)‖^6) ^ (1/6:ℝ) -
                 (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 1)‖^6) ^ (1/6:ℝ)),
               qN_ ((∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 1)‖^6) ^ (1/6:ℝ) -
                 (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 2)‖^6) ^ (1/6:ℝ)),
               qN_ ((∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 2)‖^6) ^ (1/6:ℝ) -
                 (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 0)‖^6) ^ (1/6:ℝ))]
           have hint_j : ∀ j:Fin 3, IntegrableOn (λ t:ℝ=> (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ)) (Icc a b) volume := λ j => by
             have hcont2 := (hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2
             have heq : (λ t:ℝ=> ((∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ))^2) =
                 λ t:ℝ=> (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := by
               ext t; rw [← rN_ _ 2, <- rM_ (iN_ λ _ => by positivity)]; norm_num
             rw [← heq]; exact hcont2.integrableOn_Icc
           have hint_g2 : IntegrableOn (λ t:ℝ=> (g k t)^2) (Icc a b) volume :=
             ((continuousOn_finsetSum _ λ j _ => hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2).integrableOn_Icc
           calc ∫ t in Icc a b, (g k t)^2
               ≤ ∫ t in Icc a b, 3 * ∑ j:Fin 3, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) :=
                 setIntegral_mono_on hint_g2 ((integrable_finsetSum Finset.univ λ j _ => hint_j j).const_mul 3) mI_ hpt3
             _ = 3 * ∑ j:Fin 3, ∫ t in Icc a b, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := by
                 rw [integral_const_mul, integral_finsetSum Finset.univ λ j _ => hint_j j]
         calc ∑ k ∈ S, (an k)^2
             ≤ ∑ k ∈ S, 3 * ∑ j:Fin 3, ∫ t in Icc a b, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) :=
               fL_ hk_bound
           _ = 3 * ∑ k ∈ S, ∑ j:Fin 3, ∫ t in Icc a b, (∫ x:R3, ‖fderiv ℝ (z4_ k (u t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) := by
               rw [← Finset.mul_sum]
           _ ≤ 3 * A2 := mL_ (hLTS m (by omega)) (by norm_num)
       have hstep1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
           (2 / (1 - (2:ℝ) ^ (-(1/2:ℝ)))) * (3 * A2) := by
         have h1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
             ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2:ℝ) ^ (((k₃ - k₄:ℤ):ℝ) / 2) * (an k₃ * an k₄) :=
           fL_ λ k₄ hk₄ => fL_ λ k₃ hk₃ =>
             mL_ (hcs k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄) (rP_ (by norm_num : (0:ℝ) ≤ 2) _)
         have hpos_c : 0 ≤ 2 / (1 - (2:ℝ) ^ (-(1/2:ℝ))) := by
           have hlt : (2:ℝ) ^ (-(1/2:ℝ)) < 1 := by
             rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
             exact inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num : (1:ℝ)^2 < 2))
           exact div_nonneg (by norm_num) (sub_pos.mpr hlt).le
         exact (h1.trans hschur).trans (mL_ han_sum_le hpos_c)
       refine hint_mono.trans ((mL_ hstep1
         (mN_ (mN_ (by norm_num) (qN_ _)) (qN_ _))).trans_eq ?_)
       unfold w4_; ring
noncomputable def d7_ : ℝ := s9_ (3 / 2)
lemma i0_ : 0 ≤ d7_ := t3_ (3 / 2)
lemma h4_ (k:ℤ) (j:Fin 3) (f g : SC_) :
   |(∫ x:R3, ‖fderiv ℝ (z4_ k f : C3_) x (e3 j)‖^6) ^ (1/6:ℝ) -
    (∫ x:R3, ‖fderiv ℝ (z4_ k g : C3_) x (e3 j)‖^6) ^ (1/6:ℝ)| ≤
     d7_ * (2:ℝ) ^ k * (∫ x:R3, ‖fderiv ℝ ((f - g : SC_) : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) := by
 have hnorm6 : ∀ h : SC_,
     (∫ x:R3, ‖h x‖^6) ^ (1/6:ℝ) = (eLpNorm (h : C3_) 6 volume).toReal := λ h => by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   rw [← ENNReal.toReal_rpow, <- ENNReal.toReal_ofReal (iN_ λ _ => by positivity)]
   congr 2
   have hint : Integrable (λ x:R3=> ‖h x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ h (p := 6) (by norm_num)
   rw [oE_ hint (ae_of_all _ λ _ => by positivity)]
   refine lG_ λ x => by
     rw [← ofReal_norm, ENNReal.ofReal_pow (nN_ _), show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
 have hsub_sch : schwartzPdc j (z4_ k f) - schwartzPdc j (z4_ k g) = z4_ k (schwartzPdc j (f - g)) := by
   unfold z4_
   rw [l2_, l2_]
   refine SchwartzMap.ext λ x => ?_
   change (y6_ (w1_ k) (schwartzPdc j f) : C3_) x - (y6_ (w1_ k) (schwartzPdc j g) : C3_) x =
     (y6_ (w1_ k) (schwartzPdc j (f - g)) : C3_) x
   have hlin : schwartzPdc j (f - g) = schwartzPdc j f - schwartzPdc j g := by
     refine SchwartzMap.ext λ y => ?_
     change fderiv ℝ ((f - g : SC_) : C3_) y (e3 j) =
       fderiv ℝ (f : C3_) y (e3 j) - fderiv ℝ (g : C3_) y (e3 j)
     have hf := (f.smooth 2).differentiable (by norm_num) y
     have hg := (g.smooth 2).differentiable (by norm_num) y
     have heq : ((f - g : SC_) : C3_) = (f : C3_) - (g : C3_) := rfl
     rw [heq, fderiv_sub hf hg]; rfl
   rw [hlin, v3_, v3_, v3_]
   have hKi : Integrable (fourierInv (w1_ k : C3_)) volume := by
     rw [← sI_]; exact (fourierInv (w1_ k)).integrable
   have hint_c : ∀ h : SC_, Integrable (λ y:R3=> fourierInv (w1_ k : C3_) (x - y) * (h : C3_) y) volume := λ h => by
     obtain ⟨C, hC⟩ := h.decay' 0 0
     have hmaj : Integrable (λ y:R3=> ‖fourierInv (w1_ k : C3_) (x - y)‖) volume :=
       (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
         (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hKi.norm
     refine (hmaj.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ y => ?_)
     · have hc1 : Continuous (fourierInv (w1_ k : C3_)) := by
         rw [← sI_]; exact (fourierInv (w1_ k)).continuous
       exact ((hc1.comp (continuous_const.sub continuous_id)).mul h.continuous).aestronglyMeasurable
     · rw [nM_, mul_comm]
       have hb : ‖h y‖ ≤ max C 0 :=
         (by change ‖h.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖h y‖ ≤ C).trans (lML_ _ _)
       exact mR_ hb (nN_ _)
   have hrew : (λ y:R3=> fourierInv (w1_ k : C3_) (x - y) * ((schwartzPdc j f - schwartzPdc j g : SC_) : C3_) y) =
       λ y:R3=> fourierInv (w1_ k : C3_) (x - y) * (schwartzPdc j f : C3_) y -
         fourierInv (w1_ k : C3_) (x - y) * (schwartzPdc j g : C3_) y := by
     ext y; change _ * ((schwartzPdc j f : C3_) y - (schwartzPdc j g : C3_) y) = _; ring
   rw [hrew, integral_sub (hint_c _) (hint_c _)]
 have htri : |(∫ x:R3, ‖(schwartzPdc j (z4_ k f) : C3_) x‖^6) ^ (1/6:ℝ) -
     (∫ x:R3, ‖(schwartzPdc j (z4_ k g) : C3_) x‖^6) ^ (1/6:ℝ)| ≤
     (∫ x:R3, ‖(z4_ k (schwartzPdc j (f - g)) : C3_) x‖^6) ^ (1/6:ℝ) := by
   rw [hnorm6, hnorm6, hnorm6, abs_sub_le_iff]
   have hstep : ∀ u v : SC_,
       (eLpNorm (u : C3_) 6 volume).toReal - (eLpNorm (v : C3_) 6 volume).toReal ≤
         (eLpNorm ((u - v : SC_) : C3_) 6 volume).toReal := λ u v => by
     have h1 : eLpNorm (u : C3_) 6 volume ≤ eLpNorm (v : C3_) 6 volume + eLpNorm ((u - v : SC_) : C3_) 6 volume := by
       have heq : (u : C3_) = (v : C3_) + ((u - v : SC_) : C3_) := by
         ext x; change (u : C3_) x = (v : C3_) x + ((u : C3_) x - (v : C3_) x); ring
       conv_lhs => rw [heq]
       exact eLpNorm_add_le (v.memLp 6 volume).aestronglyMeasurable ((u - v).memLp 6 volume).aestronglyMeasurable (by norm_num)
     have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(v.memLp 6 volume).eLpNorm_ne_top, ((u - v).memLp 6 volume).eLpNorm_ne_top⟩) h1
     rw [ENNReal.toReal_add (v.memLp 6 volume).eLpNorm_ne_top ((u - v).memLp 6 volume).eLpNorm_ne_top] at hto
     linarith
   constructor
   · rw [← hsub_sch]; exact hstep _ _
   · have hneg : eLpNorm ((schwartzPdc j (z4_ k g) - schwartzPdc j (z4_ k f) : SC_) : C3_) 6 volume =
         eLpNorm ((schwartzPdc j (z4_ k f) - schwartzPdc j (z4_ k g) : SC_) : C3_) 6 volume := by
       have heq : ((schwartzPdc j (z4_ k g) - schwartzPdc j (z4_ k f) : SC_) : C3_) =
           -(((schwartzPdc j (z4_ k f) - schwartzPdc j (z4_ k g) : SC_) : C3_)) := by
         ext x; change (schwartzPdc j (z4_ k g) : C3_) x - (schwartzPdc j (z4_ k f) : C3_) x =
           -((schwartzPdc j (z4_ k f) : C3_) x - (schwartzPdc j (z4_ k g) : C3_) x); ring
       rw [heq, eLpNorm_neg]
     rw [← hsub_sch, <- hneg]; exact hstep _ _
 refine htri.trans ?_
 have hb := k1_ (p := 2) (q := 6) (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num) k (schwartzPdc j (f - g))
 have h3 : (3:ℝ) / 2 - 3 / 6 = 1 := by norm_num
 rw [h3, r1_] at hb
 have hrew6 : (∫ x:R3, ‖(z4_ k (schwartzPdc j (f - g)) : C3_) x‖ ^ (6:ℝ)) =
     ∫ x:R3, ‖(z4_ k (schwartzPdc j (f - g)) : C3_) x‖^6 := by
   congr 1; ext x; exact rN_ _ 6
 have hL2_le : (∫ x:R3, ‖(z4_ k (schwartzPdc j (f - g)) : C3_) x‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤
     (∫ x:R3, ‖fderiv ℝ ((f - g : SC_) : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) := by
   refine rL_ (iN_ λ _ => by positivity) ?_ (by positivity)
   have h2eq : ∀ h : SC_, ∫ x:R3, ‖h x‖ ^ (2:ℝ) = ∫ x:R3, ‖h x‖^2 := λ h => by
     congr 1; ext x; exact rN_ _ 2
   rw [h2eq, r0_]
   change _ ≤ ∫ x:R3, ‖(schwartzPdc j (f - g) : C3_) x‖^2
   rw [r0_ (schwartzPdc j (f - g))]
   have hint_L : Integrable (λ ξ:R3=> ‖fourier (z4_ k (schwartzPdc j (f - g)) : C3_) ξ‖^2) volume := by
     have := ((fourier (z4_ k (schwartzPdc j (f - g)))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
     simpa [sF_, r2_] using this
   have hint_R : Integrable (λ ξ:R3=> ‖fourier (schwartzPdc j (f - g) : C3_) ξ‖^2) volume := by
     have := ((fourier (schwartzPdc j (f - g))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
     simpa [sF_, r2_] using this
   refine integral_mono hint_L hint_R λ ξ => ?_
   rw [z4_, v5_, k9_, n8_, nM_, cR_,
     rQ_ (f2_ _), mul_pow]
   have hle1 : h9_ (((2:ℝ) ^ k)⁻¹ • ξ)^2 ≤ 1 := by
     have h0 := f2_ (((2:ℝ) ^ k)⁻¹ • ξ)
     have h1 := e8_ (((2:ℝ) ^ k)⁻¹ • ξ)
     nlinarith
   exact mul_le_of_le_one_left (qN_ _) hle1
 rw [hrew6] at hb
 exact hb.trans (mL_ hL2_le (mN_ i0_ (by positivity)))
end OMA.LPToolkit
namespace OMA.FLIMWeight
open MeasureTheory Set Filter Topology Real Complex Function Metric
open scoped ENNReal NNReal BigOperators ContDiff
open OMA.LPToolkit
noncomputable def pd (j:Fin 3) (f : R3 -> ℝ) (x:R3) : ℝ := fderiv ℝ f x (e3 j)
noncomputable def rEps (ε:ℝ) (z:R3) : ℝ := Real.sqrt (‖z‖^2 + ε^2)
noncomputable def y0_ (J τ:ℝ) : ℝ :=
 Real.smoothTransition τ * Real.smoothTransition (J - τ)
noncomputable def ar (J Rm r:ℝ) : ℝ :=
 if r ≤ Rm then 1
 else (J - 1)⁻¹ * ∫ τ in Icc (Real.log (r / Rm)) J, y0_ J τ
noncomputable def e7_ (J Rm r:ℝ) : ℝ :=
 (J - 1)⁻¹ * ∫ τ in (Real.log (r / Rm))..J, y0_ J τ
noncomputable def w5_ (J Rm r:ℝ) : ℝ :=
 -(J - 1)⁻¹ * y0_ J (Real.log (r / Rm)) / r
noncomputable def ga (J Rm:ℝ) (x:R3) : R3 :=
 (ar J Rm ‖x‖ / ‖x‖) • x
noncomputable def la (J Rm:ℝ) (x:R3) : ℝ :=
 (2 * ar J Rm ‖x‖ - if ‖x‖ ≤ Rm then 0 else
  (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖x‖ / Rm)) *
   Real.smoothTransition (J - Real.log (‖x‖ / Rm))) / ‖x‖
noncomputable def v4_ (J Rm ε:ℝ) (z:R3) : R3 :=
 (ar J Rm (rEps ε z) / rEps ε z) • z
lemma x5_ (J:ℝ) : ContDiff ℝ ∞ (y0_ J) :=
 Real.smoothTransition.contDiff.mul
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
lemma s8_ (J τ:ℝ) : 0 ≤ y0_ J τ :=
 mN_ (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma p1_ (J τ:ℝ) : y0_ J τ ≤ 1 := by
 have h1 := Real.smoothTransition.nonneg τ
 have h2 := Real.smoothTransition.le_one τ
 have h3 := Real.smoothTransition.nonneg (J - τ)
 have h4 := Real.smoothTransition.le_one (J - τ)
 unfold y0_; nlinarith
lemma l0_ {J τ : ℝ} (h : τ ≤ 0) : y0_ J τ = 0 := by
 unfold y0_; rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
lemma p7_ {J τ : ℝ} (h : J ≤ τ) : y0_ J τ = 0 := by
 unfold y0_; rw [Real.smoothTransition.zero_of_nonpos (show J - τ ≤ 0 by linarith), mul_zero]
lemma j7_ (x:ℝ) :
   Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
 by_cases h0 : x ≤ 0
 · rw [Real.smoothTransition.zero_of_nonpos h0,
     Real.smoothTransition.one_of_one_le (by linarith), zero_add]
 · by_cases h1 : 1 ≤ x
   · rw [Real.smoothTransition.one_of_one_le h1,
       Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
   · push Not at h0 h1
     have h1x : 0 < 1 - x := by linarith
     unfold Real.smoothTransition
     have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
       (add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1x)).ne'
     rw [show 1 - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
     field_simp [hden]
lemma v6_ :
  ∫ τ in Icc (0:ℝ) 1, Real.smoothTransition τ = 1 / 2 := by
 have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
 have hc2 : Continuous (λ τ:ℝ=> Real.smoothTransition (1 - τ)) :=
  hc.comp (continuous_const.sub continuous_id)
 have h1 : ∫ τ in Icc (0:ℝ) 1, Real.smoothTransition τ = ∫ τ in (0:ℝ)..1, Real.smoothTransition τ := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
   MeasureTheory.integral_Icc_eq_integral_Ioc]
 have h2 : ∫ τ in (0:ℝ)..1, Real.smoothTransition (1 - τ) = ∫ τ in (0:ℝ)..1, Real.smoothTransition τ := by
  simpa [sub_zero, sub_self] using
   intervalIntegral.integral_comp_sub_left (λ x => Real.smoothTransition x) (1:ℝ) (a := (0:ℝ)) (b := 1)
 have h3 : (∫ τ in (0:ℝ)..1, Real.smoothTransition τ) + (∫ τ in (0:ℝ)..1, Real.smoothTransition (1 - τ)) = 1 := by
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 1)
   (hc2.intervalIntegrable (μ := volume) 0 1)]
  have heq : (λ τ => Real.smoothTransition τ + Real.smoothTransition (1 - τ)) = λ _ => (1:ℝ) :=
   funext j7_
  rw [heq]; simp
 rw [h1]; linarith
lemma q3_ {J : ℝ} (hJ : 2 ≤ J) :
  ∫ τ in (0:ℝ)..J, y0_ J τ = J - 1 := by
 have hc : Continuous (y0_ J) := (x5_ J).continuous
 have hs1 := intervalIntegral.integral_add_adjacent_intervals
  (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 J)
 have hs2 := intervalIntegral.integral_add_adjacent_intervals
  (hc.intervalIntegrable (μ := volume) 1 (J - 1)) (hc.intervalIntegrable (μ := volume) (J - 1) J)
 rw [← hs1, <- hs2]
 have hI1 : ∫ τ in (0:ℝ)..1, y0_ J τ = 1 / 2 := by
  have heq : EqOn (y0_ J) Real.smoothTransition (uIcc 0 1) := λ τ hτ => by
   rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hτ
   unfold y0_; rw [Real.smoothTransition.one_of_one_le (x := J - τ) (by linarith [hτ.2]), mul_one]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_of_le (by norm_num),
   <- MeasureTheory.integral_Icc_eq_integral_Ioc, v6_]
 have hI2 : ∫ τ in (1:ℝ)..(J - 1), y0_ J τ = J - 2 := by
  have heq : EqOn (y0_ J) (λ _ => (1:ℝ)) (uIcc 1 (J - 1)) := λ τ hτ => by
   rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ J - 1)] at hτ
   unfold y0_
   rw [Real.smoothTransition.one_of_one_le hτ.1, Real.smoothTransition.one_of_one_le (by linarith [hτ.2]), mul_one]
  rw [intervalIntegral.integral_congr heq]; simp; ring
 have hI3 : ∫ τ in (J - 1)..J, y0_ J τ = 1 / 2 := by
  have heq : EqOn (y0_ J) (λ τ => Real.smoothTransition (J - τ)) (uIcc (J - 1) J) := λ τ hτ => by
   rw [Set.uIcc_of_le (by linarith : J - 1 ≤ J)] at hτ
   unfold y0_; rw [Real.smoothTransition.one_of_one_le (by linarith [hτ.1]), one_mul]
  rw [intervalIntegral.integral_congr heq]
  have hch := intervalIntegral.integral_comp_sub_left (λ x => Real.smoothTransition x) J (a := J - 1) (b := J)
  have hsub1 : J - (J - 1) = (1:ℝ) := by ring
  have hsub2 : J - J = (0:ℝ) := by ring
  rw [hsub1, hsub2] at hch
  rw [hch, intervalIntegral.integral_of_le (by norm_num),
   <- MeasureTheory.integral_Icc_eq_integral_Ioc, v6_]
 rw [hI1, hI2, hI3]; ring
lemma e5_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : 0 < r) :
   ar J Rm r = e7_ J Rm r := by
 have hc : Continuous (y0_ J) := (x5_ J).continuous
 unfold ar e7_
 split_ifs with hle
 · have hlog : Real.log (r / Rm) ≤ 0 := Real.log_nonpos (div_nonneg hr.le hRm.le) ((div_le_one hRm).mpr hle)
   have hsp := intervalIntegral.integral_add_adjacent_intervals
     (hc.intervalIntegrable (μ := volume) (Real.log (r / Rm)) 0) (hc.intervalIntegrable (μ := volume) 0 J)
   have hz : ∫ τ in (Real.log (r / Rm))..(0:ℝ), y0_ J τ = 0 := by
     have heq : EqOn (y0_ J) (λ _ => (0:ℝ)) (uIcc (Real.log (r / Rm)) 0) := λ τ hτ => by
       rw [Set.uIcc_of_le hlog] at hτ; exact l0_ hτ.2
     rw [intervalIntegral.integral_congr heq]; simp
   rw [← hsp, hz, zero_add, q3_ hJ, inv_mul_cancel₀ (by linarith)]
 · push_neg at hle
   by_cases hJle : Real.log (r / Rm) ≤ J
   · rw [intervalIntegral.integral_of_le hJle, MeasureTheory.integral_Icc_eq_integral_Ioc]
   · push_neg at hJle
     rw [Set.Icc_eq_empty (not_le.mpr hJle), setIntegral_empty, mul_zero]
     have hz : ∫ τ in J..(Real.log (r / Rm)), y0_ J τ = 0 := by
       have heq : EqOn (y0_ J) (λ _ => (0:ℝ)) (uIcc J (Real.log (r / Rm))) := λ τ hτ => by
         rw [Set.uIcc_of_le hJle.le] at hτ; exact p7_ hτ.1
       rw [intervalIntegral.integral_congr heq]; simp
     rw [intervalIntegral.integral_symm, hz, neg_zero, mul_zero]
lemma o6_ {J Rm : ℝ} (hJ : 2 ≤ J) (r:ℝ) : 0 ≤ ar J Rm r := by
 unfold ar
 split_ifs
 · norm_num
 · exact mN_ (inv_nonneg.mpr (by linarith))
     (sN_ mI_ λ τ _ => s8_ J τ)
lemma m5_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (r:ℝ) : ar J Rm r ≤ 1 := by
 unfold ar
 split_ifs with hr
 · exact le_rfl
 · push_neg at hr
   have hlog : 0 ≤ Real.log (r / Rm) := Real.log_nonneg ((one_le_div hRm).mpr hr.le)
   have hsub : Icc (Real.log (r / Rm)) J ⊆ Icc 0 J := Icc_subset_Icc_left hlog
   have hc : Continuous (y0_ J) := (x5_ J).continuous
   have hmono : ∫ τ in Icc (Real.log (r / Rm)) J, y0_ J τ ≤ ∫ τ in Icc (0:ℝ) J, y0_ J τ :=
     setIntegral_mono_set hc.integrableOn_Icc (aF_ λ _ => s8_ J _) hsub.eventuallyLE
   have hfull : ∫ τ in Icc (0:ℝ) J, y0_ J τ = J - 1 := by
     rw [MeasureTheory.integral_Icc_eq_integral_Ioc, <- intervalIntegral.integral_of_le (by linarith),
       q3_ hJ]
   rw [hfull] at hmono
   have hJ1 : 0 < J - 1 := by linarith
   calc (J - 1)⁻¹ * ∫ τ in Icc (Real.log (r / Rm)) J, y0_ J τ
       ≤ (J - 1)⁻¹ * (J - 1) := mL_ hmono (inv_nonneg.mpr hJ1.le)
     _ = 1 := inv_mul_cancel₀ hJ1.ne'
lemma j1_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : Real.exp J * Rm ≤ r) :
   ar J Rm r = 0 := by
 have hgt : Rm < r := by
   have he : 1 < Real.exp J := Real.one_lt_exp_iff.mpr (by linarith)
   nlinarith
 unfold ar; rw [if_neg (not_le.mpr hgt)]
 have hlog : J ≤ Real.log (r / Rm) := by
   rw [Real.le_log_iff_exp_le (div_pos (hRm.trans hgt) hRm), le_div_iff₀ hRm]
   exact hr
 rcases hlog.eq_or_lt with heq | hlt
 · rw [← heq, Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure, mul_zero]
 · rw [Set.Icc_eq_empty (not_le.mpr hlt), setIntegral_empty, mul_zero]
lemma n5_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : 0 < r) :
  HasDerivAt (ar J Rm) (w5_ J Rm r) r := by
 have heq : ar J Rm =ᶠ[𝓝 r] e7_ J Rm := by
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  exact e5_ hJ hRm hs
 refine HasDerivAt.congr_of_eventuallyEq ?_ heq
 have hlog_d : HasDerivAt (λ s:ℝ=> Real.log (s / Rm)) (r⁻¹) r := by
  have h1 : HasDerivAt (λ s:ℝ=> s / Rm) (1 / Rm) r := (hasDerivAt_id r).div_const Rm
  have h2 := h1.log (div_pos hr hRm).ne'
  convert h2 using 1
  field_simp [hRm.ne', hr.ne']
 have hint_d : HasDerivAt (λ u:ℝ=> ∫ τ in u..J, y0_ J τ) (-y0_ J (Real.log (r / Rm))) (Real.log (r / Rm)) := by
  have hrev : (λ u:ℝ=> ∫ τ in u..J, y0_ J τ) = λ u => -(∫ τ in J..u, y0_ J τ) :=
   funext λ u => intervalIntegral.integral_symm J u
  rw [hrev]
  exact (intervalIntegral.integral_hasDerivAt_right
   ((x5_ J).continuous.intervalIntegrable J (Real.log (r / Rm)))
   ((x5_ J).continuous.stronglyMeasurableAtFilter volume (𝓝 _))
   (x5_ J).continuous.continuousAt).neg
 have hcomp := (hint_d.comp r hlog_d).const_mul (J - 1)⁻¹
 have heq_d : (J - 1)⁻¹ * (-y0_ J (Real.log (r / Rm)) * r⁻¹) = w5_ J Rm r := by
  unfold w5_; ring
 rwa [heq_d] at hcomp
lemma o2_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hr : 0 < r) :
  |w5_ J Rm r| ≤ (J - 1)⁻¹ / r := by
 unfold w5_
 rw [abs_div, aM_, abs_neg, aO_ (inv_nonneg.mpr (by linarith)),
  aO_ (s8_ J _), abs_of_pos hr]
 exact dR_ (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith)) (p1_ J _)) hr.le
lemma y7_ {ε : ℝ} (hε : 0 < ε) (z:R3) : 0 < rEps ε z :=
 Real.sqrt_pos.mpr (by positivity)
lemma s7_ (ε:ℝ) (z:R3) : ‖z‖ ≤ rEps ε z := by
 calc ‖z‖ = Real.sqrt (‖z‖^2) := (Real.sqrt_sq (nN_ z)).symm
   _ ≤ Real.sqrt (‖z‖^2 + ε^2) := Real.sqrt_le_sqrt (by linarith [qN_ ε])
lemma u2_ {ε : ℝ} (hε : 0 ≤ ε) (z:R3) : ε ≤ rEps ε z := by
 calc ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε).symm
   _ ≤ Real.sqrt (‖z‖^2 + ε^2) := Real.sqrt_le_sqrt (by linarith [qN_ ‖z‖])
lemma g8_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (z:R3) :
   ‖v4_ J Rm ε z‖ ≤ 1 := by
 unfold v4_
 have hr : 0 < rEps ε z := y7_ hε z
 rw [norm_smul, rQ_ (div_nonneg (o6_ hJ _) hr.le), div_mul_eq_mul_div]
 rw [div_le_one hr]
 calc ar J Rm (rEps ε z) * ‖z‖ ≤ 1 * rEps ε z :=
       mD_ (m5_ hJ hRm _) (s7_ ε z) (nN_ z) zero_le_one
   _ = rEps ε z := one_mul _
lemma h3_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) {z : R3}
  (hz : Real.exp J * Rm ≤ ‖z‖) : v4_ J Rm ε z = 0 := by
 unfold v4_
 rw [j1_ hJ hRm (hz.trans (s7_ ε z)), zero_div, zero_smul]
lemma g6_ (ε:ℝ) (z:R3) : rEps ε z^2 = ‖z‖^2 + ε^2 :=
 Real.sq_sqrt (by positivity)
lemma r4_ {ε : ℝ} (hε : 0 < ε) (j:Fin 3) (z:R3) : |z.ofLp j| ≤ rEps ε z := by
 have h1 : |z.ofLp j| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z j; rwa [rA_] at this
 exact h1.trans (s7_ ε z)
lemma x4_ {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rEps ε) :=
 ((contDiff_norm_sq ℝ).add contDiff_const).sqrt λ z => ne_of_gt (by positivity)
lemma d6_ (j k:Fin 3) (z:R3) :
  pd k (λ y:R3=> y.ofLp j) z = if j = k then (1:ℝ) else 0 := by
 have hclm : HasFDerivAt (λ y:R3=> y.ofLp j) (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt
 change fderiv ℝ (λ y:R3=> y.ofLp j) z (e3 k) = _
 rw [hclm.fderiv]
 change (e3 k).ofLp j = if j = k then (1:ℝ) else 0
 simp [e3, PiLp.single_apply]
lemma d1_ {ε : ℝ} (hε : 0 < ε) (j:Fin 3) (z:R3) :
   pd j (rEps ε) z = z.ofLp j / rEps ε z := by
 have hnorm_inner : (λ y:R3=> ‖y‖^2 + ε^2) =
     (λ t => inner ℝ (id t) (id t)) + λ _ => ε^2 := by
   ext y; simp [real_inner_self_eq_norm_sq]
 have hsq_d : HasFDerivAt (λ y:R3=> ‖y‖^2 + ε^2) (2 • innerSL ℝ z) z := by
   have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).add (hasFDerivAt_const (ε^2) z)
   have hdiff : DifferentiableAt ℝ (λ y:R3=> ‖y‖^2 + ε^2) z := by
     rw [hnorm_inner]; exact h1.differentiableAt
   have hfder : fderiv ℝ (λ y:R3=> ‖y‖^2 + ε^2) z = 2 • innerSL ℝ z := by
     rw [hnorm_inner, h1.fderiv]; ext v
     simp [two_smul, innerSL_apply_apply, real_inner_comm]
   exact hfder ▸ hdiff.hasFDerivAt
 have hsqrt_d : HasFDerivAt (rEps ε)
     ((1 / (2 * Real.sqrt (‖z‖^2 + ε^2))) • (2 • innerSL ℝ z)) z :=
   (Real.hasDerivAt_sqrt (ne_of_gt (by positivity : 0 < ‖z‖^2 + ε^2))).comp_hasFDerivAt z hsq_d
 change fderiv ℝ (rEps ε) z (e3 j) = _
 rw [hsqrt_d.fderiv]
 simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
 have hinner : inner ℝ z (e3 j) = z.ofLp j := by
   rw [EuclideanSpace.inner_eq_star_dotProduct]
   simp only [e3, dotProduct, star_trivial, EuclideanSpace.single_apply]
   rw [Finset.sum_eq_single j]
   · simp
   · intro i _ hij; simp [hij]
   · intro h; exact absurd (mU_ j) h
 rw [hinner]; unfold rEps
 have hr : 0 < Real.sqrt (‖z‖^2 + ε^2) := Real.sqrt_pos.mpr (by positivity)
 field_simp; ring
lemma k0_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) :
  ContDiffOn ℝ 1 (ar J Rm) (Ioi 0) := by
 have hd : ∀ r ∈ Ioi (0:ℝ), HasDerivAt (ar J Rm) (w5_ J Rm r) r :=
  λ r hr => n5_ hJ hRm hr
 have hcont : ContinuousOn (w5_ J Rm) (Ioi 0) := by
  unfold w5_
  have hlog : ContinuousOn (λ r:ℝ=> Real.log (r / Rm)) (Ioi 0) :=
   (continuousOn_id.div_const Rm).log λ r hr => (div_pos hr hRm).ne'
  exact (continuousOn_const.mul ((x5_ J).continuous.comp_continuousOn hlog)).div
   continuousOn_id λ r hr => ne_of_gt hr
 refine contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0) |>.mpr ?_
 refine ⟨λ r hr => (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
 refine hcont.congr λ r hr => ?_
 exact (hd r hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 r hr)
lemma y2_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (k:Fin 3) :
  ContDiff ℝ 1 (λ z:R3=> (v4_ J Rm ε z).ofLp k) := by
 have heq : (λ z:R3=> (v4_ J Rm ε z).ofLp k) =
   λ z => (ar J Rm (rEps ε z) / rEps ε z) * z.ofLp k := by
  ext z; rfl
 rw [heq]
 have hr_cd : ContDiff ℝ 1 (rEps ε) := (x4_ hε).of_le (by simp)
 have har_cd : ContDiff ℝ 1 (λ z:R3=> ar J Rm (rEps ε z)) :=
  (k0_ hJ hRm).comp_contDiff hr_cd (λ z => y7_ hε z)
 exact (har_cd.div hr_cd λ z => (y7_ hε z).ne').mul
  (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
lemma i4_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (j k:Fin 3) (z:R3) :
  pd j (λ y:R3=> (v4_ J Rm ε y).ofLp k) z =
   ar J Rm (rEps ε z) * ((if k = j then (1:ℝ) else 0) / rEps ε z -
    z.ofLp k * z.ofLp j / rEps ε z^3) +
   w5_ J Rm (rEps ε z) * (z.ofLp k * z.ofLp j / rEps ε z^2) := by
 have hr_pos : 0 < rEps ε z := y7_ hε z
 have hr_d : DifferentiableAt ℝ (rEps ε) z := ((x4_ hε).differentiable (by simp)) z
 have har_d : DifferentiableAt ℝ (λ y:R3=> ar J Rm (rEps ε y)) z :=
  (n5_ hJ hRm hr_pos).differentiableAt.comp z hr_d
 have hinv := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt z hr_d.hasFDerivAt
 have hdiv := har_d.hasFDerivAt.mul hinv
 have hz_d : DifferentiableAt ℝ (λ y:R3=> y.ofLp k) z :=
  (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).differentiableAt
 have heq : (λ y:R3=> (v4_ J Rm ε y).ofLp k) =
   λ y => (ar J Rm (rEps ε y) * (rEps ε y)⁻¹) * y.ofLp k := by
  ext y; simp [v4_, div_eq_mul_inv]
 rw [heq]
 have hmul := hdiv.mul hz_d.hasFDerivAt
 have har_fd : fderiv ℝ (λ y:R3=> ar J Rm (rEps ε y)) z (e3 j) =
   w5_ J Rm (rEps ε z) * (z.ofLp j / rEps ε z) := by
  have hcomp := (n5_ hJ hRm hr_pos).comp_hasFDerivAt z hr_d.hasFDerivAt
  change fderiv ℝ (ar J Rm ∘ rEps ε) z (e3 j) = _
  rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  change w5_ J Rm (rEps ε z) * pd j (rEps ε) z = _
  rw [d1_ hε j z]
 change fderiv ℝ ((λ y:R3=> ar J Rm (rEps ε y)) * ((λ y => y⁻¹) ∘ rEps ε) * λ y => y.ofLp k) z (e3 j) = _
 rw [hmul.fderiv]
 simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
  ContinuousLinearMap.neg_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
 change (ar J Rm (rEps ε z) * (rEps ε z)⁻¹) * pd j (λ y:R3=> y.ofLp k) z +
  z.ofLp k * (ar J Rm (rEps ε z) * (-(rEps ε z^2)⁻¹ * pd j (rEps ε) z) +
   (rEps ε z)⁻¹ * fderiv ℝ (λ y:R3=> ar J Rm (rEps ε y)) z (e3 j)) = _
 rw [d6_ k j z, har_fd, d1_ hε j z]
 field_simp [hr_pos.ne']; ring
lemma t2_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
   (j k:Fin 3) (z:R3) :
   |pd j (λ y:R3=> (v4_ J Rm ε y).ofLp k) z| ≤ 3 / rEps ε z := by
 rw [i4_ hJ hRm hε j k z]
 have hr : 0 < rEps ε z := y7_ hε z
 have har0 : 0 ≤ ar J Rm (rEps ε z) := o6_ hJ _
 have har1 : ar J Rm (rEps ε z) ≤ 1 := m5_ hJ hRm _
 have hzk : |z.ofLp k| ≤ rEps ε z := r4_ hε k z
 have hzj : |z.ofLp j| ≤ rEps ε z := r4_ hε j z
 have hprod : |z.ofLp k * z.ofLp j| ≤ rEps ε z^2 := by
   rw [aM_, sq]; exact mD_ hzk hzj (aN_ _) hr.le
 have h1 : |ar J Rm (rEps ε z) * ((if k = j then (1:ℝ) else 0) / rEps ε z -
     z.ofLp k * z.ofLp j / rEps ε z^3)| ≤ 2 / rEps ε z := by
   rw [aM_, aO_ har0]
   have hbr : |(if k = j then (1:ℝ) else 0) / rEps ε z - z.ofLp k * z.ofLp j / rEps ε z^3| ≤ 2 / rEps ε z := by
     refine (abs_sub _ _).trans ?_
     have ha : |(if k = j then (1:ℝ) else 0) / rEps ε z| ≤ 1 / rEps ε z := by
       split_ifs <;> simp [abs_of_pos hr, hr.le]
     have hb : |z.ofLp k * z.ofLp j / rEps ε z^3| ≤ 1 / rEps ε z := by
       rw [abs_div, abs_of_pos (pow_pos hr 3)]
       rw [div_le_div_iff₀ (pow_pos hr 3) hr]
       nlinarith [hprod]
     have h2eq : 1 / rEps ε z + 1 / rEps ε z = 2 / rEps ε z := by ring
     linarith
   calc ar J Rm (rEps ε z) * _ ≤ 1 * (2 / rEps ε z) := mD_ har1 hbr (aN_ _) zero_le_one
     _ = 2 / rEps ε z := one_mul _
 have h2 : |w5_ J Rm (rEps ε z) * (z.ofLp k * z.ofLp j / rEps ε z^2)| ≤ 1 / rEps ε z := by
   rw [aM_, abs_div, abs_of_pos (pow_pos hr 2)]
   have hq : |z.ofLp k * z.ofLp j| / rEps ε z^2 ≤ 1 := (div_le_one (pow_pos hr 2)).mpr hprod
   have hd : |w5_ J Rm (rEps ε z)| ≤ 1 / rEps ε z :=
     (o2_ hJ hr).trans (dR_ (inv_le_one_of_one_le₀ (by linarith)) hr.le)
   calc |w5_ J Rm (rEps ε z)| * (|z.ofLp k * z.ofLp j| / rEps ε z^2)
       ≤ (1 / rEps ε z) * 1 := mD_ hd hq (div_nonneg (aN_ _) (qN_ _)) (by positivity)
     _ = 1 / rEps ε z := mul_one _
 calc |ar J Rm (rEps ε z) * _ + w5_ J Rm (rEps ε z) * _|
     ≤ _ + _ := abs_add_le _ _
   _ ≤ 2 / rEps ε z + 1 / rEps ε z := aL_ h1 h2
   _ = 3 / rEps ε z := by ring
lemma i9_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (k:Fin 3) {z : R3} (hz : z ≠ 0) :
  Tendsto (λ n:ℕ=> (v4_ J Rm ((n:ℝ) + 1)⁻¹ z).ofLp k) atTop (𝓝 ((ga J Rm z).ofLp k)) := by
 have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
 have h1 : Tendsto (λ n:ℕ=> ((n:ℝ) + 1)⁻¹) atTop (𝓝 (0:ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have hr_lim : Tendsto (λ n:ℕ=> rEps ((n:ℝ) + 1)⁻¹ z) atTop (𝓝 ‖z‖) := by
  have hsq : Tendsto (λ n:ℕ=> ‖z‖^2 + (((n:ℝ) + 1)⁻¹)^2) atTop (𝓝 (‖z‖^2 + 0^2)) :=
   tendsto_const_nhds.add (h1.pow 2)
  simpa only [Function.comp_def, rEps, Real.sqrt_sq (nN_ z), zero_pow two_ne_zero, add_zero] using
   (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
 have har_c : ContinuousAt (ar J Rm) ‖z‖ :=
  (k0_ hJ hRm).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hzn)
 have hdiv : Tendsto (λ n:ℕ=> ar J Rm (rEps ((n:ℝ) + 1)⁻¹ z) / rEps ((n:ℝ) + 1)⁻¹ z)
   atTop (𝓝 (ar J Rm ‖z‖ / ‖z‖)) :=
  (har_c.tendsto.comp hr_lim).div hr_lim hzn.ne'
 simpa [v4_, ga] using hdiv.mul_const (z.ofLp k)
lemma q7_ {r : ℝ} (hr : 0 ≤ r) :
   (volume (Metric.closedBall (0:R3) r)).toReal ≤ (2 * r)^3 := by
 have hsub : Metric.closedBall (0:R3) r ⊆
     (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _:Fin 3=> Icc (-r) r) := by
   intro x hx
   rw [Metric.mem_closedBall, dist_zero_right] at hx
   refine ⟨x.ofLp, ?_, rfl⟩
   intro i _
   have hi : |x.ofLp i| ≤ r := by
     have := PiLp.norm_apply_le x i; rw [rA_] at this; exact this.trans hx
   exact abs_le.mp hi
 have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
 have hvol_box : volume ((MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _:Fin 3=> Icc (-r) r)) =
     ENNReal.ofReal ((2 * r)^3) := by
   have himg : (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _:Fin 3=> Icc (-r) r) =
       (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm ⁻¹' (Set.univ.pi λ _:Fin 3=> Icc (-r) r) := by
     ext x; constructor
     · rintro ⟨y, hy, rfl⟩; exact hy
     · intro hx; exact ⟨x.ofLp, hx, rfl⟩
   rw [himg, hmp.measure_preimage (MeasurableSet.univ_pi λ _ => mI_).nullMeasurableSet]
   change Measure.pi (λ _:Fin 3=> (volume : Measure ℝ)) (Set.univ.pi λ _:Fin 3=> Icc (-r) r) = _
   rw [Measure.pi_pi]
   simp only [Real.volume_Icc, sub_neg_eq_add, <- two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
   rw [← ENNReal.ofReal_pow (by positivity)]
 have hle : volume (Metric.closedBall (0:R3) r) ≤ ENNReal.ofReal ((2 * r)^3) :=
   (measure_mono hsub).trans_eq hvol_box
 exact (ENNReal.toReal_mono oT_ hle).trans_eq (ENNReal.toReal_ofReal (by positivity))
lemma u6_ {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
   ∫ z in Metric.closedBall (0:R3) R, (1 / rEps ε z)^2 ≤ 64 * R := by
 have hcont : Continuous (λ z:R3=> (1 / rEps ε z)^2) :=
   (continuous_const.div (x4_ hε).continuous λ z => (y7_ hε z).ne').pow 2
 have hint : IntegrableOn (λ z:R3=> (1 / rEps ε z)^2) (Metric.closedBall (0:R3) R) volume :=
   hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
 have hle_sum : ∫⁻ z in Metric.closedBall (0:R3) R, ENNReal.ofReal ((1 / rEps ε z)^2) ≤
     ENNReal.ofReal (64 * R) := by
   let A : ℕ -> Set R3 := λ m => {z : R3 | R / 2 ^ (m + 1) < ‖z‖ ∧ ‖z‖ ≤ R / 2 ^ m}
   have hAm : ∀ m, MeasurableSet (A m) := λ m =>
     (measurableSet_lt measurable_const continuous_norm.measurable).inter
       (sP_ continuous_norm.measurable measurable_const)
   have hcov : Metric.closedBall (0:R3) R \ {(0:R3)} ⊆ ⋃ m : ℕ, A m := by
     intro z ⟨hzb, hz0⟩
     rw [Metric.mem_closedBall, dist_zero_right] at hzb
     have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz0)
     obtain ⟨m, hm⟩ : ∃ m : ℕ, R / 2 ^ (m + 1) < ‖z‖ ∧ ‖z‖ ≤ R / 2 ^ m := by
       have hex : ∃ m : ℕ, R / 2 ^ (m + 1) < ‖z‖ := by
         obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖z‖)
         refine ⟨m, ?_⟩
         have h2m : (m:ℝ) < 2 ^ (m + 1) := by
           have h1 : (m:ℝ) < (2:ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
           have h2 : (2:ℝ) ^ (m + 1) = 2 * (2:ℝ) ^ m := by ring
           linarith [show (0:ℝ) < 2 ^ m by positivity]
         rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 ^ (m + 1))]
         have hdiv := (div_lt_iff₀ hzp).mp hm
         nlinarith
       classical
       let m := Nat.find hex
       have hm1 : R / 2 ^ (m + 1) < ‖z‖ := Nat.find_spec hex
       have hm2 : ‖z‖ ≤ R / 2 ^ m := by
         rcases hm_eq : m with _ | k
         · simpa using hzb
         · have hlt : k < Nat.find hex := by change k < m; omega
           have hnot := Nat.find_min hex hlt
           push Not at hnot; exact hnot
       exact ⟨m, hm1, hm2⟩
     exact Set.mem_iUnion.mpr ⟨m, hm⟩
   have hzero : volume ({(0:R3)} : Set R3) = 0 := measure_singleton (0:R3)
   have hdiff_eq : ∫⁻ z in Metric.closedBall (0:R3) R, ENNReal.ofReal ((1 / rEps ε z)^2) =
       ∫⁻ z in Metric.closedBall (0:R3) R \ {(0:R3)}, ENNReal.ofReal ((1 / rEps ε z)^2) := by
     refine (setLIntegral_congr ?_).symm
     exact MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero)
   rw [hdiff_eq]
   calc ∫⁻ z in Metric.closedBall (0:R3) R \ {(0:R3)}, ENNReal.ofReal ((1 / rEps ε z)^2)
       ≤ ∫⁻ z in ⋃ m : ℕ, A m, ENNReal.ofReal ((1 / rEps ε z)^2) := lintegral_mono_set hcov
     _ ≤ ∑' m : ℕ, ∫⁻ z in A m, ENNReal.ofReal ((1 / rEps ε z)^2) := lintegral_iUnion_le _ _
     _ ≤ ∑' m : ℕ, ENNReal.ofReal (32 * R * (1/2:ℝ) ^ m) := by
         refine ENNReal.tsum_le_tsum λ m => ?_
         have hpt : ∀ z ∈ A m, ENNReal.ofReal ((1 / rEps ε z)^2) ≤
             ENNReal.ofReal ((2 ^ (m + 1) / R)^2) := λ z hz => by
           refine oL_ ?_
           have h1 : R / 2 ^ (m + 1) ≤ rEps ε z := hz.1.le.trans (s7_ ε z)
           have h2 : 1 / rEps ε z ≤ 2 ^ (m + 1) / R := by
             rw [one_div, <- inv_div]
             exact inv_anti₀ (by positivity) h1
           exact pL_ (div_nonneg zero_le_one (y7_ hε z).le) h2 2
         calc ∫⁻ z in A m, ENNReal.ofReal ((1 / rEps ε z)^2)
             ≤ ∫⁻ _z in A m, ENNReal.ofReal ((2 ^ (m + 1) / R)^2) :=
               setLIntegral_mono' (hAm m) hpt
           _ = ENNReal.ofReal ((2 ^ (m + 1) / R)^2) * volume (A m) := setLIntegral_const _ _
           _ ≤ ENNReal.ofReal ((2 ^ (m + 1) / R)^2) * volume (Metric.closedBall (0:R3) (R / 2 ^ m)) :=
               mE_ le_rfl (measure_mono λ z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
           _ ≤ ENNReal.ofReal ((2 ^ (m + 1) / R)^2) * ENNReal.ofReal ((2 * (R / 2 ^ m))^3) := by
               refine mE_ le_rfl ?_
               have hfin : volume (Metric.closedBall (0:R3) (R / 2 ^ m)) ≠ ⊤ :=
                 measure_closedBall_lt_top.ne
               rw [← ENNReal.ofReal_toReal hfin]
               exact oL_ (q7_ (by positivity))
           _ = ENNReal.ofReal (32 * R * (1/2:ℝ) ^ m) := by
               rw [← oM_ (by positivity)]
               congr 1; rw [one_div, inv_pow]; field_simp; ring
     _ = ENNReal.ofReal (64 * R) := by
         have hsum : Summable (λ m:ℕ=> 32 * R * (1/2:ℝ) ^ m) :=
           (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
         rw [← ENNReal.ofReal_tsum_of_nonneg (λ m => by positivity) hsum,
           tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
         congr 1; ring
 rw [← oE_ hint (aF_ λ _ => qN_ _)] at hle_sum
 exact (oI_ (by positivity)).mp hle_sum
end OMA.FLIMWeight
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma t0_ {l : ℝ} (s : LocalSchwartzSolution l)
  {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
  (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
  {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
  {f₁ f₂ : SC_} (hf₁ : s.u t₁ = (f₁ : C3_)) (hf₂ : s.u t₂ = (f₂ : C3_)) (j:Fin 3) :
  ∫ x:R3, ‖fderiv ℝ ((f₁ - f₂ : SC_) : C3_) x (e3 j)‖^2 ≤ dist (v t₁) (v t₂)^2 := by
 have h1 := OMA.Energy3D.e0_ s hv ht₁ ht₂ j
 rw [dist_eq_norm]
 refine le_trans (le_of_eq ?_) h1
 congr 1; ext x
 have heq : ((f₁ - f₂ : SC_) : C3_) = (f₁ : C3_) - (f₂ : C3_) := rfl
 rw [heq, fderiv_sub ((f₁.smooth 2).differentiable (by norm_num) x) ((f₂.smooth 2).differentiable (by norm_num) x)]
 simp only [ContinuousLinearMap.sub_apply, OMA.Energy3D.pdc, hf₁, hf₂]; rfl
lemma p3_ {M : ℝ} (hM : 0 < M) (f : SC_) (x:R3) :
  (z9_ M hM f : C3_) x + (z2_ M hM f : C3_) x = (f : C3_) x := by
 unfold z2_
 change (z9_ M hM f : C3_) x + ((f : C3_) x - (z9_ M hM f : C3_) x) = (f : C3_) x
 ring
lemma m7_ {M : ℝ} (hM : 0 < M) (f : SC_) (x:R3) :
   (z2_ M hM f : C3_) x =
     fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (f : C3_) ξ) x := by
 unfold z2_
 change (f : C3_) x - (z9_ M hM f : C3_) x = _
 have hf_inv : (f : C3_) x = fourierInv (fourier (f : C3_)) x := by
   have hfi : Integrable (fourier (f : C3_)) volume := by
     rw [← sF_]; exact (fourier f).integrable
   exact (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
 rw [hf_inv, z9_, u1_]
 simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
 have hint1 : Integrable (λ ξ:R3=> (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : C3_) ξ) volume := by
   have hfi : Integrable (fourier (f : C3_)) volume := by
     rw [← sF_]; exact (fourier f).integrable
   refine hfi.norm.mono' ?_ (ae_of_all _ λ ξ => ?_)
   · have hc : Continuous (fourier (f : C3_)) := by
       rw [← sF_]; exact (fourier f).continuous
     exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul hc).aestronglyMeasurable
   · rw [nM_, Circle.norm_coe, one_mul]
 have hint2 : Integrable (λ ξ:R3=> (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((x1_ M hM : C3_) ξ * fourier (f : C3_) ξ)) volume := by
   have hfi : Integrable (fourier (f : C3_)) volume := by
     rw [← sF_]; exact (fourier f).integrable
   refine hfi.norm.mono' ?_ (ae_of_all _ λ ξ => ?_)
   · have hc : Continuous (fourier (f : C3_)) := by
       rw [← sF_]; exact (fourier f).continuous
     exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
       ((x1_ M hM).continuous.mul hc)).aestronglyMeasurable
   · rw [nM_, Circle.norm_coe, one_mul, nM_, w6_, cR_,
       rQ_ (t7_ _)]
     exact mul_le_of_le_one_left (nN_ _) (t8_ _)
 rw [← integral_sub hint1 hint2]
 congr 1; ext ξ
 rw [w6_]; unfold v2_; push_cast; ring
lemma h6_ (k:ℤ) (f : SC_) (x:R3) :
  (z4_ k f : C3_) x =
   fourierInv (λ ξ:R3=>
    ((Real.smoothTransition ((4 - ‖((2:ℝ) ^ k)⁻¹ • ξ‖^2) / 3) -
     Real.smoothTransition ((4 - ‖((2:ℝ) ^ (k - 1))⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) *
     fourier (f : C3_) ξ) x := by
 rw [z4_, u1_]
 refine congr_arg (λ g : C3_ => fourierInv g x) ?_
 ext ξ; rw [o1_]; unfold v2_; rfl
lemma m9_ {a b : ℝ} {F : ℝ -> C3_}
   (hF4 : ∀ t ∈ Icc a b, MemLp (F t) 4 volume)
   (htend : ∀ t₀ ∈ Icc a b, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Icc a b, |t - t₀| < δ →
     (∫ x:R3, ‖F t x - F t₀ x‖^4) ^ (1/4:ℝ) < ε) :
   ContinuousOn (λ t:ℝ=> ∫ x:R3, ‖F t x‖^4) (Icc a b) := by
 have hnorm4 : ∀ t ∈ Icc a b, (∫ x:R3, ‖F t x‖^4) ^ (1/4:ℝ) = (eLpNorm (F t) 4 volume).toReal := λ t ht => by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   rw [← ENNReal.toReal_rpow, <- ENNReal.toReal_ofReal (iN_ λ _ => by positivity)]
   congr 2
   have hint : Integrable (λ x:R3=> ‖F t x‖^4) volume := by
     simpa [Real.rpow_ofNat] using (hF4 t ht).integrable_norm_rpow (by norm_num) (by norm_num)
   rw [oE_ hint (ae_of_all _ λ _ => by positivity)]
   refine lG_ λ x => by
     rw [← ofReal_norm, ENNReal.ofReal_pow (nN_ _), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
 have hcont_r : ContinuousOn (λ t:ℝ=> (∫ x:R3, ‖F t x‖^4) ^ (1/4:ℝ)) (Icc a b) := by
   rw [Metric.continuousOn_iff]
   intro t₀ ht₀ ε hε
   obtain ⟨δ, hδ, hclose⟩ := htend t₀ ht₀ ε hε
   refine ⟨δ, hδ, λ t ht hdist => ?_⟩
   rw [Real.dist_eq] at hdist ⊢
   have htri : |(∫ x:R3, ‖F t x‖^4) ^ (1/4:ℝ) - (∫ x:R3, ‖F t₀ x‖^4) ^ (1/4:ℝ)| ≤
       (∫ x:R3, ‖F t x - F t₀ x‖^4) ^ (1/4:ℝ) := by
     have hsub_mem : MemLp (F t - F t₀) 4 volume := (hF4 t ht).sub (hF4 t₀ ht₀)
     have hsub_eq : (∫ x:R3, ‖F t x - F t₀ x‖^4) ^ (1/4:ℝ) = (eLpNorm (F t - F t₀) 4 volume).toReal := by
       rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
       simp only [ENNReal.toReal_ofNat]
       rw [← ENNReal.toReal_rpow, <- ENNReal.toReal_ofReal (iN_ λ _ => by positivity)]
       congr 2
       have hint : Integrable (λ x:R3=> ‖F t x - F t₀ x‖^4) volume := by
         simpa [Real.rpow_ofNat, Pi.sub_apply] using hsub_mem.integrable_norm_rpow (by norm_num) (by norm_num)
       rw [oE_ hint (ae_of_all _ λ _ => by positivity)]
       refine lG_ λ x => by
         simp only [Pi.sub_apply]
         rw [← ofReal_norm, ENNReal.ofReal_pow (nN_ _), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
     rw [hnorm4 t ht, hnorm4 t₀ ht₀, hsub_eq, abs_sub_le_iff]
     constructor
     · have h1 : eLpNorm (F t) 4 volume ≤ eLpNorm (F t₀) 4 volume + eLpNorm (F t - F t₀) 4 volume := by
         have heq : F t = F t₀ + (F t - F t₀) := by ext x; simp
         conv_lhs => rw [heq]
         exact eLpNorm_add_le (hF4 t₀ ht₀).aestronglyMeasurable hsub_mem.aestronglyMeasurable (by norm_num)
       have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hF4 t₀ ht₀).eLpNorm_ne_top, hsub_mem.eLpNorm_ne_top⟩) h1
       rw [ENNReal.toReal_add (hF4 t₀ ht₀).eLpNorm_ne_top hsub_mem.eLpNorm_ne_top] at hto; linarith
     · have h1 : eLpNorm (F t₀) 4 volume ≤ eLpNorm (F t) 4 volume + eLpNorm (F t - F t₀) 4 volume := by
         have heq : F t₀ = F t - (F t - F t₀) := by ext x; simp
         conv_lhs => rw [heq]
         exact eLpNorm_sub_le (hF4 t ht).aestronglyMeasurable hsub_mem.aestronglyMeasurable (by norm_num)
       have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hF4 t ht).eLpNorm_ne_top, hsub_mem.eLpNorm_ne_top⟩) h1
       rw [ENNReal.toReal_add (hF4 t ht).eLpNorm_ne_top hsub_mem.eLpNorm_ne_top] at hto; linarith
   exact htri.trans_lt (hclose t ht hdist)
 have hpow4 := hcont_r.pow 4
 refine hpow4.congr λ t _ => ?_
 dsimp only [Pi.pow_apply]; symm
 rw [← rN_ _ 4, <- rM_ (iN_ λ _ => by positivity)]; norm_num
lemma h7_ {h : C3_} (hm : AEStronglyMeasurable h volume)
  (h2 : Integrable (λ x:R3=> ‖h x‖^2) volume)
  (h6 : Integrable (λ x:R3=> ‖h x‖^6) volume) :
  ∫ x:R3, ‖h x‖^4 ≤ (∫ x:R3, ‖h x‖^2) ^ (1/2:ℝ) * (∫ x:R3, ‖h x‖^6) ^ (1/2:ℝ) := by
 have h4_int : Integrable (λ x:R3=> ‖h x‖^4) volume := by
  refine ((h2.add h6).const_mul (1 / 2)).mono' (hm.norm.pow 4) (ae_of_all _ λ x => ?_)
  dsimp only [Pi.add_apply]; rw [rQ_ (by positivity)]
  nlinarith [qN_ (‖h x‖ - ‖h x‖^3)]
 rw [← oI_ (mN_ (rP_ (iN_ λ _ => by positivity) _)
  (rP_ (iN_ λ _ => by positivity) _))]
 rw [oE_ h4_int (ae_of_all _ λ _ => by positivity),
  oM_ (rP_ (iN_ λ _ => by positivity) _),
  <- oP2_ (iN_ λ _ => by positivity) (by positivity),
  <- oP2_ (iN_ λ _ => by positivity) (by positivity),
  oE_ h2 (ae_of_all _ λ _ => by positivity),
  oE_ h6 (ae_of_all _ λ _ => by positivity)]
 have h2c : (2:ℝ).HolderConjugate 2 := by rw [rH_]; norm_num
 have hH := lH_ volume h2c (hm.enorm) (hm.enorm.pow_const (3:ℝ))
 have hL : ∫⁻ x:R3, ENNReal.ofReal (‖h x‖^4) = ∫⁻ x:R3, ‖h x‖ₑ * ‖h x‖ₑ ^ (3:ℝ) := by
  refine lG_ λ x => ?_
  rw [ENNReal.ofReal_pow (nN_ _), ofReal_norm, <- ENNReal.rpow_natCast _ 4,
   show ((4:ℕ):ℝ) = 4 by norm_num]
  conv_rhs => lhs; rw [← ENNReal.rpow_one ‖h x‖ₑ]
  rw [← ENNReal.rpow_add_of_nonneg (x := ‖h x‖ₑ) 1 3 (by norm_num) (by norm_num)]; norm_num
 have hR1 : ∫⁻ x:R3, ‖h x‖ₑ ^ (2:ℝ) = ∫⁻ x:R3, ENNReal.ofReal (‖h x‖^2) := by
  refine lG_ λ x => ?_
  rw [ENNReal.ofReal_pow (nN_ _), ofReal_norm, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
 have hR2 : ∫⁻ x:R3, (‖h x‖ₑ ^ (3:ℝ)) ^ (2:ℝ) = ∫⁻ x:R3, ENNReal.ofReal (‖h x‖^6) := by
  refine lG_ λ x => ?_
  rw [← eR2_, show (3:ℝ) * 2 = ((6:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast,
   ENNReal.ofReal_pow (nN_ _), ofReal_norm]
 simp only [Pi.mul_apply] at hH
 rw [hL, <- hR1, <- hR2]
 exact hH
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma y8_ {α : Type*} [MeasurableSpace α] {μ : Measure α}
   {f : α -> ℝ} (hf0 : ∀ a, 0 ≤ f a) :
   ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
 by_cases hf : Integrable f μ
 · rw [oE_ hf (aF_ hf0)]
 · rw [integral_undef hf, ENNReal.ofReal_zero]; exact bot_le
lemma y5_ (g : SC_) :
  fourierInv (fourier g : SC_) = g :=
 FourierTransform.fourierInv_fourier_eq g
lemma x0_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
  (k:Fin 3) (z:R3) : |(v4_ J Rm ε z).ofLp k| ≤ 1 := by
 have h1 : |(v4_ J Rm ε z).ofLp k| ≤ ‖v4_ J Rm ε z‖ := by
  have := PiLp.norm_apply_le (v4_ J Rm ε z) k; rwa [rA_] at this
 exact h1.trans (g8_ hJ hRm hε z)
lemma z6_ {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α -> ℝ) :
  ENNReal.ofReal |∫ a, f a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |f a| ∂μ := by
 refine (oL_ ?_).trans (y8_ λ _ => aN_ _)
 simpa only [rA_] using norm_integral_le_integral_norm f
lemma w8_ {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α -> E) :
  ENNReal.ofReal ‖∫ a, f a ∂μ‖ ≤ ∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ :=
 (oL_ (norm_integral_le_integral_norm f)).trans
  (y8_ λ _ => nN_ _)
lemma i3_ (f g : SC_) (ξ:R3) :
  fourier ((f - g : SC_) : C3_) ξ = fourier (f : C3_) ξ - fourier (g : C3_) ξ := by
 rw [← sF_, <- sF_, <- sF_]
 change (SchwartzMap.fourierTransformCLM ℂ (f - g)) ξ = _
 rw [map_sub, SchwartzMap.sub_apply]; rfl
lemma fourier_P_gtS {M : ℝ} (hM : 0 < M) (f : SC_) (ξ:R3) :
  fourier (z2_ M hM f : C3_) ξ = ((1 - v2_ (M⁻¹ • ξ):ℝ) : ℂ) * fourier (f : C3_) ξ := by
 unfold z2_; rw [i3_, v9_]; push_cast; ring
lemma d4_ {M : ℝ} (hM : 0 < M) (f g : SC_) :
  z9_ M hM (f + g) = z9_ M hM f + z9_ M hM g := by
 refine SchwartzMap.ext λ x => ?_
 have hF : ∀ ξ:R3, fourier (z9_ M hM (f + g) : C3_) ξ =
   fourier ((z9_ M hM f + z9_ M hM g : SC_) : C3_) ξ := λ ξ => by
  have hadd : ∀ a b : SC_,
    fourier ((a + b : SC_) : C3_) ξ = fourier (a : C3_) ξ + fourier (b : C3_) ξ := λ a b => by
   rw [← sF_, <- sF_, <- sF_]
   change (SchwartzMap.fourierTransformCLM ℂ (a + b)) ξ = _
   rw [map_add, SchwartzMap.add_apply]; rfl
  rw [v9_, hadd f g, hadd (z9_ M hM f) (z9_ M hM g), v9_, v9_]; ring
 have hL := congr_arg (λ h : SC_ => h x) (y5_ (z9_ M hM (f + g)))
 have hR := congr_arg (λ h : SC_ => h x) (y5_ (z9_ M hM f + z9_ M hM g))
 rw [← hL, <- hR, congrFun (sI_ _) x, congrFun (sI_ _) x,
  sF_, sF_]
 exact congr_arg (λ h : C3_ => fourierInv h x) (funext hF)
lemma d5_ {M : ℝ} (hM : 0 < M) (f g : SC_) :
  z2_ M hM (f + g) = z2_ M hM f + z2_ M hM g := by
 unfold z2_; rw [d4_]; abel
lemma e3_ {M : ℝ} (hM : 0 < M) (f g : SC_) :
  z2_ M hM (f - g) = z2_ M hM f - z2_ M hM g := by
 have h := d5_ hM (f - g) g
 rw [sub_add_cancel] at h
 exact eq_sub_of_add_eq h.symm
noncomputable def y3_ (f g : SC_) : SC_ :=
 SchwartzMap.smulLeftCLM ℂ (f : C3_) g
lemma x3_ (f g : SC_) (x:R3) :
  (y3_ f g : C3_) x = (f : C3_) x * (g : C3_) x := by
 change SchwartzMap.smulLeftCLM ℂ (f : C3_) g x = _
 rw [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]
noncomputable def z5_ (f : SC_) : SC_ where
 toFun x := starRingEnd ℂ ((f : C3_) x)
 smooth' := Complex.conjCLE.contDiff.comp f.smooth'
 decay' k n := by
  obtain ⟨C, hC⟩ := f.decay' k n
  refine ⟨C, λ x => ?_⟩
  have hf_cd : ContDiffAt ℝ n (f : C3_) x :=
   f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : iteratedFDeriv ℝ n (λ y => starRingEnd ℂ ((f : C3_) y)) x =
    Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : C3_) x) :=
   Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hf_cd (by simp)
  rw [h2]
  have h3 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : C3_) x)‖ ≤
    ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (f : C3_) x‖ :=
   ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have h4 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
   ContinuousLinearMap.opNorm_le_bound _ zero_le_one λ z => by simp
  have h5 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : C3_) x)‖ ≤
    ‖iteratedFDeriv ℝ n (f : C3_) x‖ := h3.trans (mul_le_of_le_one_left (nN_ _) h4)
  exact (mL_ h5 (pN_ (nN_ x) k)).trans (hC x)
noncomputable def z0_ (us : SC_) : SC_ :=
 let sq := y3_ us (z5_ us)
 y3_ (y3_ sq sq) us
lemma x2_ (us : SC_) (x:R3) :
  (z0_ us : C3_) x = ((‖(us : C3_) x‖^4:ℝ) : ℂ) * (us : C3_) x := by
 dsimp only [z0_]
 rw [x3_, x3_, x3_]
 change (((us : C3_) x * starRingEnd ℂ ((us : C3_) x)) *
  ((us : C3_) x * starRingEnd ℂ ((us : C3_) x))) * (us : C3_) x = _
 have hmc : (us : C3_) x * starRingEnd ℂ ((us : C3_) x) = ((‖(us : C3_) x‖^2:ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
 rw [hmc, <- Complex.ofReal_mul]
 congr 2; ring
lemma n1_ {M : ℝ} (hM : 0 < M) (f : SC_) :
   (∫ x:R3, ‖(z2_ M hM f) x‖^2) ^ (1/2:ℝ) ≤
     (2 * π * M)⁻¹ * (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) := by
 have hsq : ∫ x:R3, ‖(z2_ M hM f) x‖^2 ≤
     (2 * π * M)⁻¹^2 * ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2 := by
   rw [r0_ (z2_ M hM f)]
   have hkin := t4_ f
   have hint_j : ∀ j:Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (f : C3_) x (e3 j)‖^2) volume := λ j => by
     simpa [z3_] using ((schwartzPdc j f).memLp 2 volume).norm.integrable_sq
   rw [integral_finset_sum Finset.univ λ j _ => hint_j j] at hkin
   have hle : ∫ ξ:R3, ‖fourier (z2_ M hM f : C3_) ξ‖^2 ≤
       M⁻¹^2 * ∫ ξ:R3, ‖ξ‖^2 * ‖fourier (f : C3_) ξ‖^2 := by
     rw [← integral_const_mul]
     have hiL : Integrable (λ ξ:R3=> ‖fourier (z2_ M hM f : C3_) ξ‖^2) volume := by
       have := ((fourier (z2_ M hM f)).memLp 2 volume).norm.integrable_sq
       simpa [sF_] using this
     refine integral_mono hiL ((s2_ f).const_mul (M⁻¹^2)) λ ξ => ?_
     rw [fourier_P_gtS hM f ξ, nM_, cR_,
       rQ_ (sub_nonneg.mpr (t8_ _)), mul_pow]
     by_cases hleM : ‖ξ‖ ≤ M
     · have h1 : ‖M⁻¹ • ξ‖ ≤ 1 := by
         rw [norm_smul, rQ_ (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM]; linarith
       rw [s6_ h1, sub_self, zero_pow two_ne_zero, zero_mul]
       positivity
     · push Not at hleM
       have h01 : (1 - v2_ (M⁻¹ • ξ))^2 ≤ 1 := by
         have h0 := t7_ (M⁻¹ • ξ); have h1 := t8_ (M⁻¹ • ξ); nlinarith
       have hM2 : 1 ≤ M⁻¹^2 * ‖ξ‖^2 := by
         rw [← mul_pow, inv_mul_eq_div, one_le_sq_iff_one_le_abs, abs_of_pos (div_pos (hM.trans hleM) hM),
           one_le_div hM]
         exact hleM.le
       calc (1 - v2_ (M⁻¹ • ξ))^2 * ‖fourier (f : C3_) ξ‖^2
           ≤ 1 * ‖fourier (f : C3_) ξ‖^2 := mR_ h01 (qN_ _)
         _ ≤ (M⁻¹^2 * ‖ξ‖^2) * ‖fourier (f : C3_) ξ‖^2 := mR_ hM2 (qN_ _)
         _ = M⁻¹^2 * (‖ξ‖^2 * ‖fourier (f : C3_) ξ‖^2) := by ring
   refine hle.trans_eq ?_
   have hpi : 4 * π^2 ≠ 0 := by positivity
   have hkin' : ∫ ξ:R3, ‖ξ‖^2 * ‖fourier (f : C3_) ξ‖^2 =
       (4 * π^2)⁻¹ * ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2 := by
     field_simp [hpi]; linarith
   rw [hkin']; field_simp [Real.pi_pos.ne', hM.ne']; ring
 have hpow := rL_ (iN_ λ _ => qN_ _) hsq (by norm_num : (0:ℝ) ≤ 1 / 2)
 refine hpow.trans_eq ?_
 rw [rU_ (by positivity) (fS_ λ _ _ => iN_ λ _ => qN_ _),
   <- rN_ _ 2, <- rM_ (by positivity),
   show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_]
noncomputable def t5_ (q:ℝ) : ℝ :=
 (∫ z:R3, ‖fourierInv (y1_ : C3_) z‖ ^ q) ^ (1 / q)
lemma x6_ (q:ℝ) : 0 ≤ t5_ q :=
 rP_ (iN_ λ _ => by positivity) _
lemma q9_ (j:Fin 3) (g : R3 -> ℝ) (hg : ContDiff ℝ 1 g)
   (hg_bd : ∃ B:ℝ, ∀ y:R3, |g y| ≤ B ∧ |pd j g y| ≤ B)
   (f : SC_) :
   ∫ y:R3, (g y : ℂ) * (schwartzPdc j f : C3_) y =
     - ∫ y:R3, (pd j g y : ℂ) * (f : C3_) y := by
 obtain ⟨B, hB⟩ := hg_bd
 have hB0 : 0 ≤ B := (aN_ (g 0)).trans (hB 0).1
 have hgf_int : Integrable (λ y:R3=> (g y : ℂ) * (schwartzPdc j f : C3_) y) volume :=
   ((schwartzPdc j f).integrable.norm.const_mul B).mono'
     ((Complex.continuous_ofReal.comp hg.continuous).mul (schwartzPdc j f).continuous).aestronglyMeasurable
     (aF_ λ y => by
       rw [nM_, cR_, rA_]
       exact mR_ (hB y).1 (nN_ _))
 have hdgf_int : Integrable (λ y:R3=> (pd j g y : ℂ) * (f : C3_) y) volume := by
   have hdg_c : Continuous (pd j g) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
   exact (f.integrable.norm.const_mul B).mono'
     ((Complex.continuous_ofReal.comp hdg_c).mul f.continuous).aestronglyMeasurable
     (aF_ λ y => by
       rw [nM_, cR_, rA_]
       exact mR_ (hB y).2 (nN_ _))
 have hfg_int : Integrable (λ y:R3=> (g y : ℂ) * (f : C3_) y) volume :=
   (f.integrable.norm.const_mul B).mono'
     ((Complex.continuous_ofReal.comp hg.continuous).mul f.continuous).aestronglyMeasurable
     (aF_ λ y => by
       rw [nM_, cR_, rA_]
       exact mR_ (hB y).1 (nN_ _))
 let eL : R3 ≃ᵐ ℝ × (Fin 2 -> ℝ) :=
   (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm.trans
     (MeasurableEquiv.piFinSuccAbove (λ _:Fin 3=> ℝ) j)
 have heL_mp : MeasurePreserving eL (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
   (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
     (volume_preserving_piFinSuccAbove (λ _:Fin 3=> ℝ) j)
 have h1d_eq : ∀ (a:ℝ) (v : Fin 2 -> ℝ), eL.symm (a, v) = eL.symm (0, v) + a • e3 j := λ a v => by
   ext i
   change (Fin.insertNth (α := λ _:Fin 3=> ℝ) j a v) i =
     (Fin.insertNth (α := λ _:Fin 3=> ℝ) j (0:ℝ) v) i + a * (e3 j).ofLp i
   by_cases hij : i = j
   · subst hij; simp [e3, PiLp.single_apply]
   · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
     simp [e3, PiLp.single_apply, Fin.succAbove_ne, Fin.insertNth_apply_succAbove]
 have hderiv_axis : ∀ (v : Fin 2 -> ℝ) (a:ℝ),
     HasDerivAt (λ s:ℝ=> (g (eL.symm (s, v)) : ℂ)) (pd j g (eL.symm (a, v)) : ℂ) a ∧
     HasDerivAt (λ s:ℝ=> (f : C3_) (eL.symm (s, v))) ((schwartzPdc j f : C3_) (eL.symm (a, v))) a := λ v a => by
   have hline : HasDerivAt (λ s:ℝ=> eL.symm (s, v)) (e3 j) a := by
     have hrew : (λ s:ℝ=> eL.symm (s, v)) = λ s => eL.symm (0, v) + s • e3 j := funext λ s => h1d_eq s v
     rw [hrew]
     have h1 : HasDerivAt (λ s:ℝ=> eL.symm (0, v) + s • e3 j) (0 + (1:ℝ) • e3 j) a :=
       (hasDerivAt_const a (eL.symm (0, v))).add ((hasDerivAt_id a).smul_const (e3 j))
     rwa [zero_add, one_smul] at h1
   constructor
   · have hg_d : HasFDerivAt g (fderiv ℝ g (eL.symm (a, v))) (eL.symm (a, v)) :=
       (hg.differentiable (by norm_num) (eL.symm (a, v))).hasFDerivAt
     exact (hg_d.comp_hasDerivAt a hline).ofReal_comp
   · have hf_d : HasFDerivAt (f : C3_) (fderiv ℝ (f : C3_) (eL.symm (a, v))) (eL.symm (a, v)) :=
       ((f.smooth 2).differentiable (by norm_num) (eL.symm (a, v))).hasFDerivAt
     exact hf_d.comp_hasDerivAt a hline
 have hL_ch := heL_mp.symm.integral_comp' (g := λ y:R3=> (g y : ℂ) * (schwartzPdc j f : C3_) y)
 have hR_ch := heL_mp.symm.integral_comp' (g := λ y:R3=> (pd j g y : ℂ) * (f : C3_) y)
 rw [← hL_ch, <- hR_ch]
 have h1_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hgf_int
 have h2_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hdgf_int
 have h3_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hfg_int
 dsimp only [Function.comp_def] at h1_prod h2_prod h3_prod
 rw [integral_prod_symm _ h1_prod, integral_prod_symm _ h2_prod, <- integral_neg]
 refine iG_ ?_
 filter_upwards [h1_prod.prod_left_ae, h2_prod.prod_left_ae, h3_prod.prod_left_ae] with v hv1 hv2 hv3
 have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (λ a _ => (hderiv_axis v a).1) (λ a _ => (hderiv_axis v a).2) hv1 hv2 hv3
 exact hibp
lemma m2_ (j:Fin 3) (g : R3 -> ℝ) (hg : ContDiff ℝ 1 g)
  (Cg Cdg:ℝ) (hCg : ∀ y:R3, |g y| ≤ Cg) (hCdg : ∀ y:R3, |pd j g y| ≤ Cdg)
  (a b : SC_) :
  ∫ y:R3, (g y : ℂ) * ((a : C3_) y * (schwartzPdc j b : C3_) y) =
   - ∫ y:R3, ((pd j g y : ℂ) * (a : C3_) y + (g y : ℂ) * (schwartzPdc j a : C3_) y) * (b : C3_) y := by
 have hB : ∃ B:ℝ, ∀ y:R3, |g y| ≤ B ∧ |pd j g y| ≤ B :=
  ⟨max Cg Cdg, λ y => ⟨(hCg y).trans (lML_ _ _), (hCdg y).trans (le_max_right _ _)⟩⟩
 have hibp := q9_ j g hg hB (y3_ a b)
 have hprod_d : ∀ y:R3, (schwartzPdc j (y3_ a b) : C3_) y =
   (schwartzPdc j a : C3_) y * (b : C3_) y + (a : C3_) y * (schwartzPdc j b : C3_) y := λ y => by
  have hfun : (y3_ a b : C3_) = (a : C3_) * (b : C3_) := funext (x3_ a b)
  change fderiv ℝ (y3_ a b : C3_) y (e3 j) = _
  rw [hfun]
  have ha_d : DifferentiableAt ℝ (a : C3_) y := (a.smooth 2).differentiable (by norm_num) y
  have hb_d : DifferentiableAt ℝ (b : C3_) y := (b.smooth 2).differentiable (by norm_num) y
  rw [(ha_d.hasFDerivAt.mul hb_d.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [z3_, z3_]; ring
 have hB0 : 0 ≤ max Cg Cdg := (aN_ (g 0)).trans ((hCg 0).trans (lML_ _ _))
 have hint_ab : ∀ p q : SC_, Integrable (λ y:R3=> (g y : ℂ) * ((p : C3_) y * (q : C3_) y)) volume := λ p q => by
  have hpq : Integrable (λ y:R3=> ‖(p : C3_) y‖ * ‖(q : C3_) y‖) volume :=
   ((p.memLp 2 volume).norm.integrable_sq.add (q.memLp 2 volume).norm.integrable_sq).mono'
    (p.continuous.norm.mul q.continuous.norm).aestronglyMeasurable
    (aF_ λ y => by
     rw [rQ_ (mN_ (nN_ _) (nN_ _))]
     simp only [Pi.add_apply]; nlinarith [qN_ (‖(p : C3_) y‖ - ‖(q : C3_) y‖)])
  refine (hpq.const_mul (max Cg Cdg)).mono'
   ((Complex.continuous_ofReal.comp hg.continuous).mul (p.continuous.mul q.continuous)).aestronglyMeasurable
   (aF_ λ y => by
    rw [nM_, nM_, cR_, rA_]
    exact mR_ ((hCg y).trans (lML_ _ _)) (mN_ (nN_ _) (nN_ _)))
 have hint_dg : Integrable (λ y:R3=> (pd j g y : ℂ) * ((a : C3_) y * (b : C3_) y)) volume := by
  have hdg_c : Continuous (pd j g) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hab : Integrable (λ y:R3=> ‖(a : C3_) y‖ * ‖(b : C3_) y‖) volume :=
   ((a.memLp 2 volume).norm.integrable_sq.add (b.memLp 2 volume).norm.integrable_sq).mono'
    (a.continuous.norm.mul b.continuous.norm).aestronglyMeasurable
    (aF_ λ y => by
     rw [rQ_ (mN_ (nN_ _) (nN_ _))]
     simp only [Pi.add_apply]; nlinarith [qN_ (‖(a : C3_) y‖ - ‖(b : C3_) y‖)])
  refine (hab.const_mul (max Cg Cdg)).mono'
   ((Complex.continuous_ofReal.comp hdg_c).mul (a.continuous.mul b.continuous)).aestronglyMeasurable
   (aF_ λ y => by
    rw [nM_, nM_, cR_, rA_]
    exact mR_ ((hCdg y).trans (le_max_right _ _)) (mN_ (nN_ _) (nN_ _)))
 have hL : ∫ y:R3, (g y : ℂ) * (schwartzPdc j (y3_ a b) : C3_) y =
   (∫ y:R3, (g y : ℂ) * ((schwartzPdc j a : C3_) y * (b : C3_) y)) +
   (∫ y:R3, (g y : ℂ) * ((a : C3_) y * (schwartzPdc j b : C3_) y)) := by
  rw [← integral_add (hint_ab (schwartzPdc j a) b) (hint_ab a (schwartzPdc j b))]
  refine iG_ (aF_ λ y => by dsimp only; rw [hprod_d y]; ring)
 have hR : ∫ y:R3, ((pd j g y : ℂ) * (a : C3_) y + (g y : ℂ) * (schwartzPdc j a : C3_) y) * (b : C3_) y =
   (∫ y:R3, (pd j g y : ℂ) * ((a : C3_) y * (b : C3_) y)) +
   (∫ y:R3, (g y : ℂ) * ((schwartzPdc j a : C3_) y * (b : C3_) y)) := by
  rw [← integral_add hint_dg (hint_ab (schwartzPdc j a) b)]
  refine iG_ (aF_ λ y => by ring)
 simp_rw [x3_] at hibp
 rw [hL] at hibp
 rw [hR]
 linear_combination hibp
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma u8_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
   (k:Fin 3) (z:R3) :
   ‖fderiv ℝ (λ w:R3=> (v4_ J Rm ε w).ofLp k) z‖ ≤ 9 / ε := by
 refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ v => ?_
 have hv_exp : v = ∑ j:Fin 3, v.ofLp j • e3 j := by
   ext i
   simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
     e3, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mU_, ↓reduceIte]
 conv_lhs => rw [hv_exp]
 rw [map_sum]
 calc ‖∑ j:Fin 3, fderiv ℝ (λ w:R3=> (v4_ J Rm ε w).ofLp k) z (v.ofLp j • e3 j)‖
     ≤ ∑ j:Fin 3, ‖fderiv ℝ (λ w:R3=> (v4_ J Rm ε w).ofLp k) z (v.ofLp j • e3 j)‖ := norm_sum_le _ _
   _ = ∑ j:Fin 3, |v.ofLp j| * |pd j (λ w:R3=> (v4_ J Rm ε w).ofLp k) z| := by
       refine fC_ rfl λ j _ => ?_
       rw [map_smul, norm_smul, rA_, rA_]; rfl
   _ ≤ ∑ _j:Fin 3, ‖v‖ * (3 / ε) := by
       refine fL_ λ j _ => mD_ ?_ ?_ (aN_ _) (nN_ _)
       · have := PiLp.norm_apply_le v j; rwa [rA_] at this
       · exact (t2_ hJ hRm hε j k z).trans
           (dL_ (by norm_num) hε (u2_ hε.le z))
   _ = 9 / ε * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
lemma n0_ {M : ℝ} (hM : 0 < M) (f : SC_) :
  ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z2_ M hM f : C3_) x (e3 j)‖^2 ≤
   ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2 := by
 refine fL_ λ j _ => ?_
 change ∫ x:R3, ‖(schwartzPdc j (z2_ M hM f) : C3_) x‖^2 ≤
  ∫ x:R3, ‖(schwartzPdc j f) x‖^2
 rw [r0_, r0_]
 have hi1 : Integrable (λ ξ:R3=> ‖fourier (schwartzPdc j (z2_ M hM f) : C3_) ξ‖^2) volume := by
  simpa [sF_] using ((fourier (schwartzPdc j (z2_ M hM f))).memLp 2 volume).norm.integrable_sq
 have hi2 : Integrable (λ ξ:R3=> ‖fourier (schwartzPdc j f : C3_) ξ‖^2) volume := by
  simpa [sF_] using ((fourier (schwartzPdc j f)).memLp 2 volume).norm.integrable_sq
 refine integral_mono hi1 hi2 λ ξ => ?_
 have hF : fourier (schwartzPdc j (z2_ M hM f) : C3_) ξ =
   ((1 - v2_ (M⁻¹ • ξ):ℝ) : ℂ) * fourier (schwartzPdc j f : C3_) ξ := by
  rw [y9_, y9_, fourier_P_gtS hM f ξ]; ring
 rw [hF, nM_, mul_pow, cR_, rQ_ (sub_nonneg.mpr (t8_ _))]
 have hle1 : (1 - v2_ (M⁻¹ • ξ))^2 ≤ 1 := by
  have h0 := t7_ (M⁻¹ • ξ); have h1 := t8_ (M⁻¹ • ξ); nlinarith
 exact mul_le_of_le_one_left (qN_ _) hle1
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H2
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff
lemma w7_ (f : SC_) (x:R3) :
  (z5_ f : C3_) x = starRingEnd ℂ ((f : C3_) x) := rfl
lemma q2_ (j:Fin 3) (f : SC_) (y:R3) :
  (schwartzPdc j (z5_ f) : C3_) y = starRingEnd ℂ ((schwartzPdc j f : C3_) y) := by
 change fderiv ℝ (λ w:R3=> starRingEnd ℂ ((f : C3_) w)) y (e3 j) =
  starRingEnd ℂ (fderiv ℝ (f : C3_) y (e3 j))
 have hf_d : DifferentiableAt ℝ (f : C3_) y := (f.smooth 1).differentiable (by simp) y
 have hcomp := (Complex.conjCLE.hasFDerivAt.comp y hf_d.hasFDerivAt).fderiv
 change fderiv ℝ (Complex.conjCLE ∘ (f : C3_)) y (e3 j) = _
 rw [hcomp]; rfl
noncomputable def w2_ (J Rm δ:ℝ) (z:R3) : ℝ :=
 ∑ k:Fin 3, pd k (λ y:R3=> (v4_ J Rm δ y).ofLp k) z
lemma f6_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) (z:R3) :
  w2_ J Rm δ z =
   ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3) +
   w5_ J Rm (rEps δ z) * (‖z‖^2 / rEps δ z^2) := by
 unfold w2_
 have hterm : ∀ k:Fin 3, pd k (λ y:R3=> (v4_ J Rm δ y).ofLp k) z =
   ar J Rm (rEps δ z) * (1 / rEps δ z - (z.ofLp k)^2 / rEps δ z^3) +
   w5_ J Rm (rEps δ z) * ((z.ofLp k)^2 / rEps δ z^2) := λ k => by
  rw [i4_ hJ hRm hδ k k z]; simp [sq]
 simp_rw [hterm, Finset.sum_add_distrib, <- Finset.mul_sum, Finset.sum_sub_distrib,
  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, <- Finset.sum_div]
 have hnsq : ∑ k:Fin 3, (z.ofLp k)^2 = ‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [rA_, sq_abs]
 rw [hnsq]; ring
lemma n7_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) :
  Continuous (w2_ J Rm δ) :=
 continuous_finset_sum Finset.univ λ k _ =>
  ((y2_ hJ hRm hδ k).continuous_fderiv (by norm_num)).clm_apply continuous_const
lemma s1_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  {z : R3} (hz : Real.exp J * Rm ≤ ‖z‖) : w2_ J Rm δ z = 0 := by
 rw [f6_ hJ hRm hδ z]
 have hr : Real.exp J * Rm ≤ rEps δ z := hz.trans (s7_ δ z)
 have har0 : ar J Rm (rEps δ z) = 0 := j1_ hJ hRm hr
 have hlog : J ≤ Real.log (rEps δ z / Rm) := by
  have hgt : 0 < rEps δ z := y7_ hδ z
  rw [Real.le_log_iff_exp_le (div_pos hgt hRm), le_div_iff₀ hRm]; exact hr
 have hd0 : w5_ J Rm (rEps δ z) = 0 := by
  unfold w5_; rw [p7_ hlog]; ring
 rw [har0, hd0]; ring
lemma l6_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) (z:R3) :
   |w2_ J Rm δ z| ≤ 4 / rEps δ z := by
 rw [f6_ hJ hRm hδ z]
 have hr : 0 < rEps δ z := y7_ hδ z
 have hnr : ‖z‖^2 ≤ rEps δ z^2 := by rw [g6_]; linarith [qN_ δ]
 have h1 : |ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3)| ≤ 3 / rEps δ z := by
   have hbr_nn : 0 ≤ 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 := by
     have hq : ‖z‖^2 / rEps δ z^3 ≤ 1 / rEps δ z := by
       rw [div_le_div_iff₀ (pow_pos hr 3) hr]; nlinarith [hnr]
     have h13 : 1 / rEps δ z ≤ 3 / rEps δ z := dR_ (by norm_num) hr.le
     linarith
   have hbr_le : 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 ≤ 3 / rEps δ z := by
     have : 0 ≤ ‖z‖^2 / rEps δ z^3 := by positivity
     linarith
   rw [aM_, aO_ (o6_ hJ _), aO_ hbr_nn]
   exact (mD_ (m5_ hJ hRm _) hbr_le hbr_nn zero_le_one).trans_eq (one_mul _)
 have h2 : |w5_ J Rm (rEps δ z) * (‖z‖^2 / rEps δ z^2)| ≤ 1 / rEps δ z := by
   rw [aM_, aO_ (by positivity : 0 ≤ ‖z‖^2 / rEps δ z^2)]
   have hq : ‖z‖^2 / rEps δ z^2 ≤ 1 := (div_le_one (pow_pos hr 2)).mpr hnr
   have hd : |w5_ J Rm (rEps δ z)| ≤ 1 / rEps δ z :=
     (o2_ hJ hr).trans (dR_ (inv_le_one_of_one_le₀ (by linarith)) hr.le)
   exact (mD_ hd hq (by positivity) (by positivity)).trans_eq (mul_one _)
 calc |ar J Rm (rEps δ z) * _ + w5_ J Rm (rEps δ z) * _|
     ≤ _ + _ := abs_add_le _ _
   _ ≤ 3 / rEps δ z + 1 / rEps δ z := aL_ h1 h2
   _ = 4 / rEps δ z := by ring
lemma m6_ {J₀ J Rm r : ℝ} (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm)
   (hr0 : 0 < r) (hr : r ≤ Real.exp (J - J₀) * Rm) :
   (J₀ - 1) / (J - 1) ≤ ar J Rm r := by
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 unfold ar
 split_ifs with hle
 · rw [div_le_one hJ1]; linarith
 · push Not at hle
   have hlog : Real.log (r / Rm) ≤ J - J₀ := by
     rw [Real.log_le_iff_le_exp (div_pos hr0 hRm), div_le_iff₀ hRm]; exact hr
   have hsub : Icc (J - J₀) (J - 1) ⊆ Icc (Real.log (r / Rm)) J :=
     Icc_subset_Icc hlog (by linarith)
   have hc : Continuous (y0_ J) := (x5_ J).continuous
   have hmono : ∫ τ in Icc (J - J₀) (J - 1), y0_ J τ ≤
       ∫ τ in Icc (Real.log (r / Rm)) J, y0_ J τ :=
     setIntegral_mono_set hc.integrableOn_Icc (aF_ λ _ => s8_ J _) hsub.eventuallyLE
   have heq1 : ∫ τ in Icc (J - J₀) (J - 1), y0_ J τ = J₀ - 1 := by
     have hcongr : EqOn (y0_ J) (λ _ => (1:ℝ)) (Icc (J - J₀) (J - 1)) := λ τ hτ => by
       unfold y0_
       rw [Real.smoothTransition.one_of_one_le (by linarith [hτ.1]),
         Real.smoothTransition.one_of_one_le (x := J - τ) (by linarith [hτ.2]), mul_one]
     rw [setIntegral_congr_fun mI_ hcongr, setIntegral_const, smul_eq_mul, mul_one,
       Real.volume_real_Icc_of_le (by linarith)]
     ring
   rw [heq1] at hmono
   rw [div_eq_inv_mul]
   exact mL_ hmono (inv_nonneg.mpr hJ1.le)
lemma h5_ {J₀ J Rm r : ℝ} (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm)
   (hr : Real.exp (J - J₀) * Rm ≤ r) :
   ar J Rm r ≤ J₀ / (J - 1) := by
 have hJ1 : 0 < J - 1 := by linarith
 have hRm_lt : Rm < r := by
   have : 1 < Real.exp (J - J₀) := Real.one_lt_exp_iff.mpr (by linarith)
   nlinarith
 unfold ar; rw [if_neg (not_le.mpr hRm_lt)]
 have hlog : J - J₀ ≤ Real.log (r / Rm) := by
   rw [Real.le_log_iff_exp_le (div_pos (hRm.trans hRm_lt) hRm), le_div_iff₀ hRm]; exact hr
 rw [div_eq_inv_mul J₀ (J - 1)]
 refine mL_ ?_ (inv_nonneg.mpr hJ1.le)
 by_cases hJle : Real.log (r / Rm) ≤ J
 · calc ∫ τ in Icc (Real.log (r / Rm)) J, y0_ J τ
       ≤ ∫ _τ in Icc (Real.log (r / Rm)) J, (1:ℝ) :=
         setIntegral_mono_on (x5_ J).continuous.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
           mI_ λ τ _ => p1_ J τ
     _ = J - Real.log (r / Rm) := by
         rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hJle]
     _ ≤ J₀ := by linarith
 · push Not at hJle
   rw [Set.Icc_eq_empty (not_le.mpr hJle), setIntegral_empty]; linarith
lemma e2_ {J Rm r₁ r₂ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
  ar J Rm r₂ ≤ ar J Rm r₁ := by
 have hdiff : ∀ r ∈ Icc r₁ r₂, HasDerivAt (ar J Rm) (w5_ J Rm r) r := λ r hr =>
  n5_ hJ hRm (lt_of_lt_of_le hr₁ hr.1)
 have hneg : ∀ r ∈ Icc r₁ r₂, w5_ J Rm r ≤ 0 := λ r hr => by
  unfold w5_
  have hrp : 0 < r := lt_of_lt_of_le hr₁ hr.1
  have : 0 ≤ (J - 1)⁻¹ * y0_ J (Real.log (r / Rm)) :=
   mN_ (inv_nonneg.mpr (by linarith)) (s8_ J _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hrp.le
 have hmono := antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂)
  (λ r hr => (hdiff r hr).continuousAt.continuousWithinAt)
  (λ r hr => (hdiff r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  (λ r hr => by rw [(hdiff r (interior_subset hr)).deriv]; exact hneg r (interior_subset hr))
 exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
lemma e1_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) : Antitone (ar J Rm) := λ r₁ r₂ hle => by
 by_cases h1 : r₁ ≤ Rm
 · have har1 : ar J Rm r₁ = 1 := by unfold ar; rw [if_pos h1]
   rw [har1]; exact m5_ hJ hRm r₂
 · push Not at h1
   exact e2_ hJ hRm (hRm.trans h1) hle
lemma x9_ {J₀ J Rm : ℝ} (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm)
   {z : R3} (hz : ‖z‖ ≤ Real.exp (J - J₀) * Rm) : 0 ≤ la J Rm z := by
 unfold la
 by_cases hz0 : z = 0
 · subst hz0; simp
 · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
   refine div_nonneg ?_ hzp.le
   have har := m6_ hJ₀ hJ hRm hzp hz
   have hJ1 : 0 < J - 1 := by linarith
   split_ifs
   · have : 0 ≤ ar J Rm ‖z‖ := o6_ (Rm := Rm) (by linarith) _; linarith
   · have hk : (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖z‖ / Rm)) *
         Real.smoothTransition (J - Real.log (‖z‖ / Rm)) ≤ (J - 1)⁻¹ := by
       rw [mul_assoc]
       exact mul_le_of_le_one_right (inv_nonneg.mpr hJ1.le) (p1_ J _)
     have h2 : (2 * J₀ - 2) / (J - 1) ≤ 2 * ar J Rm ‖z‖ := by
       have h' := mL_ har (by norm_num : (0:ℝ) ≤ 2)
       have heq : 2 * ((J₀ - 1) / (J - 1)) = (2 * J₀ - 2) / (J - 1) := by ring
       linarith
     have h3 : (J - 1)⁻¹ = 1 / (J - 1) := (one_div _).symm
     have h4 : (1:ℝ) / (J - 1) ≤ (2 * J₀ - 2) / (J - 1) :=
       dR_ (by linarith) hJ1.le
     linarith
lemma f9_ {J₀ J Rm δ : ℝ} (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   {z : R3} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ Real.exp (J - J₀) * Rm) :
   |w2_ J Rm δ z| ≤ 2 * la J Rm z := by
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
 have hrp : 0 < rEps δ z := y7_ hδ z
 have hnr : ‖z‖ ≤ rEps δ z := s7_ δ z
 have har_mono : ar J Rm (rEps δ z) ≤ ar J Rm ‖z‖ := e2_ hJ2 hRm hzp hnr
 have har_lo : (J₀ - 1) / (J - 1) ≤ ar J Rm ‖z‖ := m6_ hJ₀ hJ hRm hzp hz
 have hla_lo : (5 / 3) * (ar J Rm ‖z‖ / ‖z‖) ≤ la J Rm z := by
   unfold la
   rw [← mul_div_assoc]
   refine dR_ ?_ hzp.le
   split_ifs
   · linarith [o6_ (Rm := Rm) hJ2 ‖z‖]
   · have hk : (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖z‖ / Rm)) *
         Real.smoothTransition (J - Real.log (‖z‖ / Rm)) ≤ (J - 1)⁻¹ := by
       rw [mul_assoc]; exact mul_le_of_le_one_right (inv_nonneg.mpr hJ1.le) (p1_ J _)
     have h13 : (1/3:ℝ) * ar J Rm ‖z‖ ≥ (J - 1)⁻¹ := by
       have h3 : (3:ℝ) / (J - 1) ≤ ar J Rm ‖z‖ :=
         (dR_ (by linarith) hJ1.le).trans har_lo
       have heq : (1/3:ℝ) * (3 / (J - 1)) = (J - 1)⁻¹ := by field_simp [hJ1.ne']
       nlinarith
     linarith
 have hterm_le : |w2_ J Rm δ z| ≤ 3 * (ar J Rm ‖z‖ / ‖z‖) + (J - 1)⁻¹ / ‖z‖ := by
   rw [f6_ hJ2 hRm hδ z]
   have hnr2 : ‖z‖^2 ≤ rEps δ z^2 := by rw [g6_]; linarith [qN_ δ]
   have h1 : |ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3)| ≤ 3 * (ar J Rm ‖z‖ / ‖z‖) := by
     have hbr_nn : 0 ≤ 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 := by
       have hq : ‖z‖^2 / rEps δ z^3 ≤ 1 / rEps δ z := by
         rw [div_le_div_iff₀ (pow_pos hrp 3) hrp]; nlinarith [hnr2]
       have h13 : 1 / rEps δ z ≤ 3 / rEps δ z := dR_ (by norm_num) hrp.le
       linarith
     have hbr_le : 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 ≤ 3 / ‖z‖ := by
       have h1' : 3 / rEps δ z ≤ 3 / ‖z‖ := dL_ (by norm_num) hzp hnr
       have h2' : 0 ≤ ‖z‖^2 / rEps δ z^3 := by positivity
       linarith
     rw [aM_, aO_ (o6_ hJ2 _), aO_ hbr_nn]
     calc ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3)
         ≤ ar J Rm ‖z‖ * (3 / ‖z‖) := mD_ har_mono hbr_le hbr_nn (o6_ hJ2 _)
       _ = 3 * (ar J Rm ‖z‖ / ‖z‖) := by ring
   have h2 : |w5_ J Rm (rEps δ z) * (‖z‖^2 / rEps δ z^2)| ≤ (J - 1)⁻¹ / ‖z‖ := by
     rw [aM_, aO_ (by positivity : 0 ≤ ‖z‖^2 / rEps δ z^2)]
     have hq : ‖z‖^2 / rEps δ z^2 ≤ 1 := (div_le_one (pow_pos hrp 2)).mpr hnr2
     have hd : |w5_ J Rm (rEps δ z)| ≤ (J - 1)⁻¹ / ‖z‖ :=
       (o2_ hJ2 hrp).trans (dL_ (inv_nonneg.mpr hJ1.le) hzp hnr)
     exact (mD_ hd hq (by positivity) (by positivity)).trans_eq (mul_one _)
   exact (abs_add_le _ _).trans (aL_ h1 h2)
 have hinv_le : (J - 1)⁻¹ / ‖z‖ ≤ (1 / 3) * (ar J Rm ‖z‖ / ‖z‖) := by
   rw [← mul_div_assoc]
   refine dR_ ?_ hzp.le
   have h3 : (3:ℝ) / (J - 1) ≤ ar J Rm ‖z‖ :=
     (dR_ (by linarith) hJ1.le).trans har_lo
   have heq : (1/3:ℝ) * (3 / (J - 1)) = (J - 1)⁻¹ := by field_simp [hJ1.ne']
   nlinarith
 linarith
lemma f0_ {J₀ J Rm δ : ℝ} (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   {z : R3} (hz : Real.exp (J - J₀) * Rm ≤ ‖z‖) :
   |w2_ J Rm δ z| ≤ (3 * J₀ + 1) / ((J - 1) * ‖z‖) := by
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 have hzp : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
 have hrp : 0 < rEps δ z := y7_ hδ z
 have hnr : ‖z‖ ≤ rEps δ z := s7_ δ z
 have har_hi : ar J Rm (rEps δ z) ≤ J₀ / (J - 1) := h5_ hJ₀ hJ hRm (hz.trans hnr)
 rw [f6_ hJ2 hRm hδ z]
 have hnr2 : ‖z‖^2 ≤ rEps δ z^2 := by rw [g6_]; linarith [qN_ δ]
 have h1 : |ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3)| ≤ 3 * J₀ / ((J - 1) * ‖z‖) := by
   have hbr_nn : 0 ≤ 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 := by
     have hq : ‖z‖^2 / rEps δ z^3 ≤ 1 / rEps δ z := by
       rw [div_le_div_iff₀ (pow_pos hrp 3) hrp]; nlinarith [hnr2]
     have h13 : 1 / rEps δ z ≤ 3 / rEps δ z := dR_ (by norm_num) hrp.le
     linarith
   have hbr_le : 3 / rEps δ z - ‖z‖^2 / rEps δ z^3 ≤ 3 / ‖z‖ := by
     have h1' : 3 / rEps δ z ≤ 3 / ‖z‖ := dL_ (by norm_num) hzp hnr
     have h2' : 0 ≤ ‖z‖^2 / rEps δ z^3 := by positivity
     linarith
   rw [aM_, aO_ (o6_ hJ2 _), aO_ hbr_nn]
   calc ar J Rm (rEps δ z) * (3 / rEps δ z - ‖z‖^2 / rEps δ z^3)
       ≤ (J₀ / (J - 1)) * (3 / ‖z‖) := mD_ har_hi hbr_le hbr_nn (by positivity)
     _ = 3 * J₀ / ((J - 1) * ‖z‖) := by rw [div_mul_div_comm, mul_comm J₀ 3]
 have h2 : |w5_ J Rm (rEps δ z) * (‖z‖^2 / rEps δ z^2)| ≤ 1 / ((J - 1) * ‖z‖) := by
   rw [aM_, aO_ (by positivity : 0 ≤ ‖z‖^2 / rEps δ z^2)]
   have hq : ‖z‖^2 / rEps δ z^2 ≤ 1 := (div_le_one (pow_pos hrp 2)).mpr hnr2
   have hd : |w5_ J Rm (rEps δ z)| ≤ 1 / ((J - 1) * ‖z‖) := by
     have h1' := (o2_ (Rm := Rm) hJ2 hrp).trans (dL_ (inv_nonneg.mpr hJ1.le) hzp hnr)
     exact h1'.trans_eq (by field_simp [hJ1.ne', hzp.ne'])
   exact (mD_ hd hq (by positivity) (by positivity)).trans_eq (mul_one _)
 calc |ar J Rm (rEps δ z) * _ + w5_ J Rm (rEps δ z) * _|
     ≤ _ + _ := abs_add_le _ _
   _ ≤ 3 * J₀ / ((J - 1) * ‖z‖) + 1 / ((J - 1) * ‖z‖) := aL_ h1 h2
   _ = (3 * J₀ + 1) / ((J - 1) * ‖z‖) := by ring
lemma g1_ {δ : ℝ} (hδ : 0 < δ) (y:R3) (f : SC_) :
   ∫ x:R3, ‖f x‖^2 / rEps δ (x - y)^2 ≤
     4 * ∑ k:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2 := by
 let V : Fin 3 -> R3 -> ℝ := λ k x => (x - y).ofLp k / rEps δ (x - y)^2
 have hcd_V : ∀ k:Fin 3, ContDiff ℝ 1 (V k) := λ k => by
   have hsub : ContDiff ℝ 1 (λ x:R3=> x - y) := (contDiff_id.sub contDiff_const)
   have hnum : ContDiff ℝ 1 (λ x:R3=> (x - y).ofLp k) :=
     (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp hsub
   have hden : ContDiff ℝ 1 (λ x:R3=> rEps δ (x - y)^2) :=
     ((x4_ hδ).of_le (by simp) |>.comp hsub).pow 2
   exact hnum.div hden λ x => (pow_pos (y7_ hδ (x - y)) 2).ne'
 have hpd_V : ∀ k:Fin 3, ∀ x:R3,
     pd k (V k) x = 1 / rEps δ (x - y)^2 - 2 * ((x - y).ofLp k)^2 / rEps δ (x - y)^4 := λ k x => by
   have hr_pos : 0 < rEps δ (x - y) := y7_ hδ (x - y)
   have hsub_d : HasFDerivAt (λ w:R3=> w - y) (ContinuousLinearMap.id ℝ R3) x := by
     have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) y x)
     rwa [sub_zero] at h1
   have hnum_d : HasFDerivAt (λ w:R3=> (w - y).ofLp k) (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) x := by
     have h1 := (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hsub_d
     rwa [ContinuousLinearMap.comp_id] at h1
   have hr_d : HasFDerivAt (λ w:R3=> rEps δ (w - y)) (fderiv ℝ (rEps δ) (x - y)) x := by
     have h1 := ((x4_ hδ).differentiable (by simp) (x - y)).hasFDerivAt.comp x hsub_d
     rwa [ContinuousLinearMap.comp_id] at h1
   have hsq_d : HasFDerivAt (λ w:R3=> rEps δ (w - y)^2)
       ((2 * rEps δ (x - y)) • fderiv ℝ (rEps δ) (x - y)) x := by
     have h1 := (hasDerivAt_pow 2 (rEps δ (x - y))).comp_hasFDerivAt x hr_d
     simpa only [Function.comp_def, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one] using h1
   have hinv_d : HasFDerivAt (λ w:R3=> (rEps δ (w - y)^2)⁻¹)
       ((-((rEps δ (x - y)^2)^2)⁻¹) • ((2 * rEps δ (x - y)) • fderiv ℝ (rEps δ) (x - y))) x :=
     (hasDerivAt_inv (pow_pos hr_pos 2).ne').comp_hasFDerivAt x hsq_d
   have hmul_d : HasFDerivAt (λ w:R3=> (w - y).ofLp k * (rEps δ (w - y)^2)⁻¹) _ x := hnum_d.mul hinv_d
   have hV_eq : V k = λ w:R3=> (w - y).ofLp k * (rEps δ (w - y)^2)⁻¹ :=
     funext λ w => div_eq_mul_inv _ _
   change fderiv ℝ (V k) x (e3 k) = _
   rw [hV_eq, hmul_d.fderiv]
   simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
   have hproj : (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) (e3 k) = 1 := by simp [e3]
   have hpd_r : fderiv ℝ (rEps δ) (x - y) (e3 k) = (x - y).ofLp k / rEps δ (x - y) := d1_ hδ k (x - y)
   rw [hproj, hpd_r]
   field_simp [hr_pos.ne']; ring
 have hV_bd : ∀ k:Fin 3, ∀ x:R3, |V k x| ≤ 1 / δ := λ k x => by
   dsimp only [V]
   have hr : 0 < rEps δ (x - y) := y7_ hδ (x - y)
   rw [abs_div, abs_of_pos (pow_pos hr 2)]
   calc |(x - y).ofLp k| / rEps δ (x - y)^2
       ≤ rEps δ (x - y) / rEps δ (x - y)^2 :=
         dR_ (r4_ hδ k _) (qN_ _)
     _ = 1 / rEps δ (x - y) := by field_simp [hr.ne']
     _ ≤ 1 / δ := dL_ zero_le_one hδ (u2_ hδ.le _)
 have hpdV_bd : ∀ k:Fin 3, ∀ x:R3, |pd k (V k) x| ≤ 3 / δ^2 := λ k x => by
   rw [hpd_V k x]
   have hr : 0 < rEps δ (x - y) := y7_ hδ (x - y)
   have h1 : |1 / rEps δ (x - y)^2| ≤ 1 / δ^2 := by
     rw [abs_of_pos (by positivity)]
     exact dL_ zero_le_one (sq_pos_of_pos hδ)
       (pL_ hδ.le (u2_ hδ.le _) 2)
   have h2 : |2 * ((x - y).ofLp k)^2 / rEps δ (x - y)^4| ≤ 2 / δ^2 := by
     rw [aO_ (by positivity)]
     have hc : ((x - y).ofLp k)^2 ≤ rEps δ (x - y)^2 := by
       rw [← sq_abs]; exact pL_ (aN_ _) (r4_ hδ k _) 2
     calc 2 * ((x - y).ofLp k)^2 / rEps δ (x - y)^4
         ≤ 2 * rEps δ (x - y)^2 / rEps δ (x - y)^4 :=
           dR_ (by linarith) (pN_ hr.le 4)
       _ = 2 / rEps δ (x - y)^2 := by field_simp [hr.ne']
       _ ≤ 2 / δ^2 := dL_ (by norm_num) (sq_pos_of_pos hδ)
           (pL_ hδ.le (u2_ hδ.le _) 2)
   calc |1 / rEps δ (x - y)^2 - 2 * ((x - y).ofLp k)^2 / rEps δ (x - y)^4|
       ≤ _ + _ := abs_sub _ _
     _ ≤ 1 / δ^2 + 2 / δ^2 := aL_ h1 h2
     _ = 3 / δ^2 := by ring
 have hibp_k : ∀ k:Fin 3,
     ∫ x:R3, pd k (V k) x * ‖f x‖^2 =
       -2 * ∫ x:R3, V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re := λ k => by
   have hibp := m2_ k (V k) (hcd_V k) (1 / δ) (3 / δ^2)
     (hV_bd k) (hpdV_bd k) f (z5_ f)
   have hre := congr_arg Complex.re hibp
   have hint_L : Integrable (λ x:R3=> (V k x : ℂ) * ((f : C3_) x * (schwartzPdc k (z5_ f) : C3_) x)) volume := by
     have hprod : Integrable (λ x:R3=> ‖f x‖ * ‖(schwartzPdc k (z5_ f) : C3_) x‖) volume :=
       ((f.memLp 2 volume).norm.integrable_sq.add ((schwartzPdc k (z5_ f)).memLp 2 volume).norm.integrable_sq).mono'
         (f.continuous.norm.mul (schwartzPdc k (z5_ f)).continuous.norm).aestronglyMeasurable
         (aF_ λ x => by
           rw [rQ_ (mN_ (nN_ _) (nN_ _))]
           simp only [Pi.add_apply]; nlinarith [qN_ (‖f x‖ - ‖(schwartzPdc k (z5_ f) : C3_) x‖)])
     exact (hprod.const_mul (1 / δ)).mono'
       ((Complex.continuous_ofReal.comp (hcd_V k).continuous).mul (f.continuous.mul (schwartzPdc k (z5_ f)).continuous)).aestronglyMeasurable
       (aF_ λ x => by
         rw [nM_, nM_, cR_, rA_]
         exact mR_ (hV_bd k x) (mN_ (nN_ _) (nN_ _)))
   have hint_R : Integrable (λ x:R3=> ((pd k (V k) x : ℂ) * (f : C3_) x +
       (V k x : ℂ) * (schwartzPdc k f : C3_) x) * (z5_ f : C3_) x) volume := by
     have h1 : Integrable (λ x:R3=> (pd k (V k) x : ℂ) * ((f : C3_) x * (z5_ f : C3_) x)) volume :=
       ((f.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ^2)).mono'
         ((Complex.continuous_ofReal.comp (((hcd_V k).continuous_fderiv (by norm_num)).clm_apply continuous_const)).mul
           (f.continuous.mul (z5_ f).continuous)).aestronglyMeasurable
         (aF_ λ x => by
           rw [nM_, nM_, cR_, rA_, w7_, cC_, <- sq]
           exact mR_ (hpdV_bd k x) (qN_ _))
     have h2 : Integrable (λ x:R3=> (V k x : ℂ) * ((schwartzPdc k f : C3_) x * (z5_ f : C3_) x)) volume := by
       have hprod : Integrable (λ x:R3=> ‖(schwartzPdc k f) x‖ * ‖f x‖) volume :=
         (((schwartzPdc k f).memLp 2 volume).norm.integrable_sq.add (f.memLp 2 volume).norm.integrable_sq).mono'
           ((schwartzPdc k f).continuous.norm.mul f.continuous.norm).aestronglyMeasurable
           (aF_ λ x => by
             rw [rQ_ (mN_ (nN_ _) (nN_ _))]
             simp only [Pi.add_apply]; nlinarith [qN_ (‖(schwartzPdc k f) x‖ - ‖f x‖)])
       exact (hprod.const_mul (1 / δ)).mono'
         ((Complex.continuous_ofReal.comp (hcd_V k).continuous).mul ((schwartzPdc k f).continuous.mul (z5_ f).continuous)).aestronglyMeasurable
         (aF_ λ x => by
           rw [nM_, nM_, cR_, rA_, w7_, cC_]
           exact mR_ (hV_bd k x) (mN_ (nN_ _) (nN_ _)))
     exact (h1.add h2).congr (aF_ λ x => by dsimp only [Pi.add_apply]; ring)
   rw [Complex.neg_re] at hre
   change Complex.reCLM _ = - Complex.reCLM _ at hre
   rw [← Complex.reCLM.integral_comp_comm hint_L, <- Complex.reCLM.integral_comp_comm hint_R] at hre
   have hL_pt : ∀ x:R3, ((V k x : ℂ) * ((f : C3_) x * (schwartzPdc k (z5_ f) : C3_) x)).re =
       V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re := λ x => by
     rw [q2_ k f x, z3_]
     have hconj : ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (f : C3_) x (e3 k))).re =
         (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re := by
       rw [← Complex.conj_re]; simp [mul_comm]
     simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hconj]
   have hR_pt : ∀ x:R3, (((pd k (V k) x : ℂ) * (f : C3_) x + (V k x : ℂ) * (schwartzPdc k f : C3_) x) *
         (z5_ f : C3_) x).re =
       pd k (V k) x * ‖f x‖^2 +
       V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re := λ x => by
     rw [add_mul, Complex.add_re, w7_, z3_, mul_assoc, mul_assoc]
     have hsq : ((f : C3_) x * starRingEnd ℂ ((f : C3_) x)).re = ‖f x‖^2 := by
       rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
     simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq]
   have hi_a : Integrable (λ x:R3=> pd k (V k) x * ‖f x‖^2) volume :=
     ((f.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ^2)).mono'
       ((((hcd_V k).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
       (aF_ λ x => by
         rw [rA_, aM_, aO_ (qN_ ‖f x‖)]
         exact mR_ (hpdV_bd k x) (qN_ _))
   have hi_b : Integrable (λ x:R3=> V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re) volume := by
     have hprod : Integrable (λ x:R3=> ‖(schwartzPdc k f) x‖ * ‖f x‖) volume :=
       (((schwartzPdc k f).memLp 2 volume).norm.integrable_sq.add (f.memLp 2 volume).norm.integrable_sq).mono'
         ((schwartzPdc k f).continuous.norm.mul f.continuous.norm).aestronglyMeasurable
         (aF_ λ x => by
           rw [rQ_ (mN_ (nN_ _) (nN_ _))]
           simp only [Pi.add_apply]; nlinarith [qN_ (‖(schwartzPdc k f) x‖ - ‖f x‖)])
     exact (hprod.const_mul (1 / δ)).mono'
       ((hcd_V k).continuous.mul (Complex.continuous_re.comp ((schwartzPdc k f).continuous.mul (Complex.conjCLE.continuous.comp f.continuous)))).aestronglyMeasurable
       (aF_ λ x => by
         rw [rA_, aM_]
         refine mD_ (hV_bd k x) ?_ (aN_ _) (by positivity)
         exact (cA_ _).trans_eq (by rw [nM_, cC_, <- z3_]))
   simp only [Complex.reCLM_apply] at hre
   simp_rw [hL_pt, hR_pt] at hre
   rw [integral_add hi_a hi_b] at hre
   linarith
 have hi_L : Integrable (λ x:R3=> ‖f x‖^2 / rEps δ (x - y)^2) volume :=
   ((f.memLp 2 volume).norm.integrable_sq.const_mul (1 / δ^2)).mono'
     ((f.continuous.norm.pow 2).div (((x4_ hδ).continuous.comp (continuous_id.sub continuous_const)).pow 2)
       λ x => (pow_pos (y7_ hδ (x - y)) 2).ne').aestronglyMeasurable
     (aF_ λ x => by
       rw [rQ_ (by positivity), div_eq_inv_mul, one_div]
       exact mR_ (inv_anti₀ (sq_pos_of_pos hδ) (pL_ hδ.le (u2_ hδ.le _) 2)) (qN_ _))
 have hi_pd : ∀ k:Fin 3, Integrable (λ x:R3=> pd k (V k) x * ‖f x‖^2) volume := λ k =>
   ((f.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ^2)).mono'
     ((((hcd_V k).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
     (aF_ λ x => by
       rw [rA_, aM_, aO_ (qN_ ‖f x‖)]
       exact mR_ (hpdV_bd k x) (qN_ _))
 have hi_V : ∀ k:Fin 3, Integrable (λ x:R3=> V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re) volume := λ k => by
   have hprod : Integrable (λ x:R3=> ‖(schwartzPdc k f) x‖ * ‖f x‖) volume :=
     (((schwartzPdc k f).memLp 2 volume).norm.integrable_sq.add (f.memLp 2 volume).norm.integrable_sq).mono'
       ((schwartzPdc k f).continuous.norm.mul f.continuous.norm).aestronglyMeasurable
       (aF_ λ x => by
         rw [rQ_ (mN_ (nN_ _) (nN_ _))]
         simp only [Pi.add_apply]; nlinarith [qN_ (‖(schwartzPdc k f) x‖ - ‖f x‖)])
   exact (hprod.const_mul (1 / δ)).mono'
     ((hcd_V k).continuous.mul (Complex.continuous_re.comp ((schwartzPdc k f).continuous.mul (Complex.conjCLE.continuous.comp f.continuous)))).aestronglyMeasurable
     (aF_ λ x => by
       rw [rA_, aM_]
       refine mD_ (hV_bd k x) ?_ (aN_ _) (by positivity)
       exact (cA_ _).trans_eq (by rw [nM_, cC_, <- z3_]))
 have hi_g : ∀ k:Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) volume := λ k => by
   simpa [z3_] using ((schwartzPdc k f).memLp 2 volume).norm.integrable_sq
 have h1 : ∫ x:R3, ‖f x‖^2 / rEps δ (x - y)^2 ≤
     ∑ k:Fin 3, ∫ x:R3, pd k (V k) x * ‖f x‖^2 := by
   rw [← integral_finset_sum Finset.univ λ k _ => hi_pd k]
   refine integral_mono hi_L (integrable_finset_sum Finset.univ λ k _ => hi_pd k) λ x => ?_
   rw [← Finset.sum_mul]
   have hdiv_ge : 1 / rEps δ (x - y)^2 ≤ ∑ k:Fin 3, pd k (V k) x := by
     simp_rw [hpd_V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
       nsmul_eq_mul, <- Finset.sum_div, <- Finset.mul_sum]
     have hnsq : ∑ k:Fin 3, ((x - y).ofLp k)^2 = ‖x - y‖^2 := by
       rw [EuclideanSpace.norm_sq_eq]; simp [rA_, sq_abs]
     rw [hnsq]
     have hr : 0 < rEps δ (x - y) := y7_ hδ (x - y)
     have hle : ‖x - y‖^2 ≤ rEps δ (x - y)^2 := by rw [g6_]; linarith [qN_ δ]
     have hq : 2 * ‖x - y‖^2 / rEps δ (x - y)^4 ≤ 2 / rEps δ (x - y)^2 := by
       rw [div_le_div_iff₀ (pow_pos hr 4) (pow_pos hr 2)]; nlinarith [hle, pow_pos hr 2]
     have h32 : 3 * (1 / rEps δ (x - y)^2) - 2 / rEps δ (x - y)^2 = 1 / rEps δ (x - y)^2 := by ring
     linarith
   calc ‖f x‖^2 / rEps δ (x - y)^2
       = (1 / rEps δ (x - y)^2) * ‖f x‖^2 := by ring
     _ ≤ (∑ k:Fin 3, pd k (V k) x) * ‖f x‖^2 := mR_ hdiv_ge (qN_ _)
 have h2 : ∑ k:Fin 3, ∫ x:R3, pd k (V k) x * ‖f x‖^2 ≤
     (1 / 2) * (∫ x:R3, ‖f x‖^2 / rEps δ (x - y)^2) +
     2 * ∑ k:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2 := by
   simp_rw [hibp_k, <- Finset.mul_sum, <- integral_finset_sum Finset.univ λ k _ => hi_V k,
     <- integral_const_mul, <- integral_finset_sum Finset.univ λ k _ => hi_g k, <- integral_const_mul,
     <- integral_add (hi_L.const_mul _) ((integrable_finset_sum Finset.univ λ k _ => hi_g k).const_mul _)]
   refine integral_mono ((integrable_finset_sum Finset.univ λ k _ => hi_V k).const_mul _)
     ((hi_L.const_mul _).add ((integrable_finset_sum Finset.univ λ k _ => hi_g k).const_mul _)) λ x => ?_
   have hcs : |∑ k:Fin 3, V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re| ≤
       (‖f x‖ / rEps δ (x - y)) * (∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) ^ (1/2:ℝ) := by
     have h1' : |∑ k:Fin 3, V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re| ≤
         (∑ k:Fin 3, |V k x| * ‖fderiv ℝ (f : C3_) x (e3 k)‖) * ‖f x‖ := by
       rw [Finset.sum_mul]
       refine (Finset.abs_sum_le_sum_abs _ _).trans (fL_ λ k _ => ?_)
       rw [aM_, mul_assoc]
       refine mL_ ?_ (aN_ _)
       exact (cA_ _).trans_eq (by rw [nM_, cC_])
     have h2' := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
       (λ k:Fin 3=> |V k x|) (λ k:Fin 3=> ‖fderiv ℝ (f : C3_) x (e3 k)‖)
     have hVsq : ∑ k:Fin 3, |V k x|^2 ≤ 1 / rEps δ (x - y)^2 := by
       have hterm : ∀ k:Fin 3, |V k x|^2 = ((x - y).ofLp k)^2 / rEps δ (x - y)^4 := λ k => by
         dsimp only [V]; rw [sq_abs, div_pow]; ring
       simp_rw [hterm, <- Finset.sum_div]
       have hnsq : ∑ k:Fin 3, ((x - y).ofLp k)^2 = ‖x - y‖^2 := by
         rw [EuclideanSpace.norm_sq_eq]; simp [rA_, sq_abs]
       rw [hnsq]
       have hr : 0 < rEps δ (x - y) := y7_ hδ (x - y)
       have hle : ‖x - y‖^2 ≤ rEps δ (x - y)^2 := by rw [g6_]; linarith [qN_ δ]
       rw [div_le_div_iff₀ (pow_pos hr 4) (pow_pos hr 2)]; nlinarith [hle, pow_pos hr 2]
     have hVsqrt : Real.sqrt (∑ k:Fin 3, |V k x|^2) ≤ 1 / rEps δ (x - y) := by
       calc Real.sqrt (∑ k:Fin 3, |V k x|^2)
           ≤ Real.sqrt (1 / rEps δ (x - y)^2) := Real.sqrt_le_sqrt hVsq
         _ = 1 / rEps δ (x - y) := by
             have hr := y7_ hδ (x - y)
             rw [show (1:ℝ) / rEps δ (x - y)^2 = (1 / rEps δ (x - y))^2 by ring,
               Real.sqrt_sq (by positivity)]
     have hGeq : Real.sqrt (∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) =
         (∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) ^ (1/2:ℝ) := Real.sqrt_eq_rpow _
     rw [hGeq] at h2'
     calc |∑ k:Fin 3, V k x * _|
         ≤ (∑ k:Fin 3, |V k x| * ‖fderiv ℝ (f : C3_) x (e3 k)‖) * ‖f x‖ := h1'
       _ ≤ ((1 / rEps δ (x - y)) * (∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) ^ (1/2:ℝ)) * ‖f x‖ :=
           mR_ (h2'.trans (mR_ hVsqrt (by positivity))) (nN_ _)
       _ = _ := by ring
   set A : ℝ := ‖f x‖ / rEps δ (x - y)
   set B : ℝ := (∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2) ^ (1/2:ℝ)
   have hA2 : A^2 = ‖f x‖^2 / rEps δ (x - y)^2 := by dsimp only [A]; rw [div_pow]
   have hB2 : B^2 = ∑ k:Fin 3, ‖fderiv ℝ (f : C3_) x (e3 k)‖^2 := by
     dsimp only [B]; rw [← rN_ _ 2, <- rM_ (fS_ λ _ _ => qN_ _)]; norm_num
   have hneg : -2 * ∑ k:Fin 3, V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re ≤ 2 * (A * B) := by
     have := neg_le_abs (∑ k:Fin 3, V k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re)
     linarith
   have hamgm : 2 * (A * B) ≤ (1 / 2) * A^2 + 2 * B^2 := by nlinarith [qN_ (A - 2 * B)]
   nlinarith [hneg, hamgm, hA2, hB2]
 linarith
lemma n4_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) : Measurable (la J Rm) :=
 (((measurable_const.mul ((e1_ hJ hRm).measurable.comp continuous_norm.measurable)).sub
  (Measurable.ite (sP_ continuous_norm.measurable measurable_const) measurable_const
   ((measurable_const.mul (Real.smoothTransition.continuous.measurable.comp
    (Real.measurable_log.comp (continuous_norm.measurable.div_const Rm)))).mul
    (Real.smoothTransition.continuous.measurable.comp (measurable_const.sub
     (Real.measurable_log.comp (continuous_norm.measurable.div_const Rm))))))).div
  continuous_norm.measurable)
lemma w3_ {R₀ : ℝ} (hR₀ : 0 < R₀) :
  ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal ((1 / ‖z‖)^2) ≤ ENNReal.ofReal (64 * R₀) := by
 have hlim : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0:R3) R₀)),
   ENNReal.ofReal ((1 / ‖z‖)^2) = liminf (λ n:ℕ=> ENNReal.ofReal ((1 / rEps ((n:ℝ) + 1)⁻¹ z)^2)) atTop := by
  have hne0' : ∀ᵐ z : R3 ∂volume, z ≠ 0 := by rw [ae_iff]; simp only [not_not]; exact measure_singleton (0:R3)
  have hne0 : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0:R3) R₀)), z ≠ 0 := by
   rw [ae_restrict_iff' measurableSet_closedBall]; filter_upwards [hne0'] with z hz _; exact hz
  filter_upwards [hne0] with z hz
  have h1 : Tendsto (λ n:ℕ=> ((n:ℝ) + 1)⁻¹) atTop (𝓝 (0:ℝ)) :=
   tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_t : Tendsto (λ n:ℕ=> rEps ((n:ℝ) + 1)⁻¹ z) atTop (𝓝 ‖z‖) := by
   have hsq : Tendsto (λ n:ℕ=> ‖z‖^2 + (((n:ℝ) + 1)⁻¹)^2) atTop (𝓝 (‖z‖^2 + 0^2)) :=
    tendsto_const_nhds.add (h1.pow 2)
   simpa only [Function.comp_def, rEps, Real.sqrt_sq (nN_ z), zero_pow two_ne_zero, add_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
   (((tendsto_const_nhds.div hr_t (norm_pos_iff.mpr hz).ne').pow 2))).liminf_eq.symm
 rw [lintegral_congr_ae hlim]
 refine (lintegral_liminf_le' λ n => (mO_
  (((continuous_const.div (x4_ (by positivity)).continuous λ z => (y7_ (by positivity) z).ne').pow 2)).measurable).aemeasurable).trans ?_
 refine liminf_le_of_frequently_le' (aF_ λ n => ?_).frequently
 have hεn : (0:ℝ) < ((n:ℝ) + 1)⁻¹ := by positivity
 have hint_n : IntegrableOn (λ z:R3=> (1 / rEps ((n:ℝ) + 1)⁻¹ z)^2) (Metric.closedBall (0:R3) R₀) volume :=
  ((continuous_const.div (x4_ hεn).continuous λ z => (y7_ hεn z).ne').pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
 have heq_n : ∫⁻ z in Metric.closedBall (0:R3) R₀, (ENNReal.ofReal ∘ (((λ _:R3=> (1:ℝ)) / rEps ((n:ℝ) + 1)⁻¹)^2)) z =
   ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal ((1 / rEps ((n:ℝ) + 1)⁻¹ z)^2) :=
  lG_ λ _ => rfl
 rw [heq_n, <- oE_ hint_n (aF_ λ _ => qN_ _)]
 exact oL_ (u6_ hR₀ hεn)
lemma q8_ (f : SC_) :
  (∫ x:R3, ‖f x‖^6) ^ (1/6:ℝ) ≤
   4 * (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) := by
 have h1 : ∫ x:R3, ‖f x‖^6 ≤ 4096 * (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2)^3 :=
  OMA.Energy3D.j0_ f
 have hS : 0 ≤ ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (f : C3_) x (e3 j)‖^2 :=
  fS_ λ _ _ => iN_ λ _ => qN_ _
 have h2 := rL_ (iN_ λ _ => by positivity) h1 (by norm_num : (0:ℝ) ≤ 1 / 6)
 refine h2.trans_eq ?_
 rw [rU_ (by norm_num) (pN_ hS 3),
  show (4096:ℝ) ^ (1/6:ℝ) = 4 by rw [show (4096:ℝ) = 4^6 by norm_num, <- rN_ 4 6, <- rM_ (by norm_num)]; norm_num,
  <- rN_ _ 3, <- rM_ hS, show ((3:ℕ):ℝ) * (1/6:ℝ) = 1 / 2 by norm_num]
private lemma p5_ (a b : ℂ) :
   ‖((‖a‖^4:ℝ) : ℂ) * a - ((‖b‖^4:ℝ) : ℂ) * b‖ ≤
     5 * (‖a‖^4 + ‖b‖^4) * ‖a - b‖ := by
 have hdecomp : ((‖a‖^4:ℝ) : ℂ) * a - ((‖b‖^4:ℝ) : ℂ) * b =
     ((‖a‖^4:ℝ) : ℂ) * (a - b) + (((‖a‖^4 - ‖b‖^4:ℝ) : ℂ)) * b := by push_cast; ring
 rw [hdecomp]
 refine (norm_add_le _ _).trans ?_
 rw [nM_, nM_, cR_, cR_, rQ_ (by positivity), rA_]
 have hfac : |‖a‖^4 - ‖b‖^4| = |‖a‖ - ‖b‖| * (‖a‖^3 + ‖a‖^2 * ‖b‖ + ‖a‖ * ‖b‖^2 + ‖b‖^3) := by
   have h1 : ‖a‖^4 - ‖b‖^4 = (‖a‖ - ‖b‖) * (‖a‖^3 + ‖a‖^2 * ‖b‖ + ‖a‖ * ‖b‖^2 + ‖b‖^3) := by ring
   rw [h1, aM_, abs_of_nonneg (a := ‖a‖^3 + ‖a‖^2 * ‖b‖ + ‖a‖ * ‖b‖^2 + ‖b‖^3) (by have := nN_ a; have := nN_ b; positivity)]
 have hdiff : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
 have h4 : (‖a‖^3 + ‖a‖^2 * ‖b‖ + ‖a‖ * ‖b‖^2 + ‖b‖^3) * ‖b‖ ≤ 4 * (‖a‖^4 + ‖b‖^4) := by
   have ha := nN_ a; have hb := nN_ b
   have h1 : ‖a‖^3 * ‖b‖ ≤ ‖a‖^4 + ‖b‖^4 := by
     rcases le_total ‖a‖ ‖b‖ with h | h
     · have : ‖a‖^3 ≤ ‖b‖^3 := pL_ ha h 3; nlinarith [pN_ ha 4]
     · nlinarith [pN_ hb 4, pN_ ha 3]
   have h2 : ‖a‖^2 * ‖b‖^2 ≤ ‖a‖^4 + ‖b‖^4 := by nlinarith [qN_ (‖a‖^2 - ‖b‖^2)]
   have h3 : ‖a‖ * ‖b‖^3 ≤ ‖a‖^4 + ‖b‖^4 := by
     rcases le_total ‖a‖ ‖b‖ with h | h
     · nlinarith [pN_ ha 4, pN_ hb 3]
     · have : ‖b‖^3 ≤ ‖a‖^3 := pL_ hb h 3; nlinarith [pN_ hb 4]
   nlinarith [pN_ ha 4]
 rw [hfac, mul_assoc]
 have h2 := mD_ hdiff h4 (by positivity) (nN_ _)
 nlinarith [nN_ (a - b), pN_ (nN_ b) 4]
lemma k5_ (a b : ℂ) :
   ‖((‖a + b‖^4:ℝ) : ℂ) * (a + b) - ((‖a‖^4:ℝ) : ℂ) * a - ((‖b‖^4:ℝ) : ℂ) * b‖ ≤
     86 * (‖a‖^4 * ‖b‖ + ‖a‖ * ‖b‖^4) := by
 have ha := nN_ a; have hb := nN_ b
 rcases le_total ‖a‖ ‖b‖ with hab | hba
 · have hsum : ‖a + b‖ ≤ 2 * ‖b‖ := (norm_add_le a b).trans (by linarith)
   have h1 := p5_ (a + b) b; rw [add_sub_cancel_right] at h1
   have hsub : ((‖a + b‖^4:ℝ) : ℂ) * (a + b) - ((‖a‖^4:ℝ) : ℂ) * a - ((‖b‖^4:ℝ) : ℂ) * b =
       (((‖a + b‖^4:ℝ) : ℂ) * (a + b) - ((‖b‖^4:ℝ) : ℂ) * b) - ((‖a‖^4:ℝ) : ℂ) * a := by ring
   rw [hsub]; refine (norm_sub_le _ _).trans ?_
   have ha5 : ‖((‖a‖^4:ℝ) : ℂ) * a‖ ≤ ‖a‖ * ‖b‖^4 := by
     rw [nM_, cR_, rQ_ (by positivity)]
     have h4 : ‖a‖^4 ≤ ‖b‖^4 := pL_ ha hab 4; nlinarith
   have h4 : ‖a + b‖^4 ≤ 16 * ‖b‖^4 := (pL_ (nN_ _) hsum 4).trans_eq (by ring)
   have h1' : 5 * (‖a + b‖^4 + ‖b‖^4) * ‖a‖ ≤ 85 * (‖a‖ * ‖b‖^4) := by nlinarith
   nlinarith [mN_ (pN_ ha 4) hb]
 · have hsum : ‖a + b‖ ≤ 2 * ‖a‖ := (norm_add_le a b).trans (by linarith)
   have h1 := p5_ (a + b) a; rw [add_sub_cancel_left] at h1
   refine (norm_sub_le _ _).trans ?_
   have hb5 : ‖((‖b‖^4:ℝ) : ℂ) * b‖ ≤ ‖a‖^4 * ‖b‖ := by
     rw [nM_, cR_, rQ_ (by positivity)]
     have h4 : ‖b‖^4 ≤ ‖a‖^4 := pL_ hb hba 4; nlinarith
   have h4 : ‖a + b‖^4 ≤ 16 * ‖a‖^4 := (pL_ (nN_ _) hsum 4).trans_eq (by ring)
   have h1' : 5 * (‖a + b‖^4 + ‖a‖^4) * ‖b‖ ≤ 85 * (‖a‖^4 * ‖b‖) := by nlinarith
   nlinarith [mN_ ha (pN_ hb 4)]
lemma m1_ {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι -> Set α) (f : α -> ℝ≥0∞) :
  ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (lintegral_union_le _ _ _).trans (aL_ le_rfl ih)
end OMA.KV_FLIM_H2
namespace OMA.KV_FLIM_H2
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff
noncomputable def g3_ : ℝ :=
 ∑ j:Fin 3, (∫ z:R3, ‖(schwartzPdc j (fourierInv y1_) : C3_) z‖^2) ^ (1/2:ℝ)
lemma o7_ : 0 ≤ g3_ :=
 fS_ λ _ _ => rP_ (iN_ λ _ => qN_ _) _
lemma q0_ {M : ℝ} (hM : 0 < M) (j:Fin 3) (u : SC_) :
   (∫ x:R3, ‖fderiv ℝ (z9_ M hM u : C3_) x (e3 j)‖^6) ^ (1/6:ℝ) ≤
     2 * t5_ (3 / 2) * M * (∫ x:R3, ‖fderiv ℝ (z9_ M hM u : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) := by
 set g : SC_ := schwartzPdc j (z9_ M hM u)
 have h2M : 0 < 2 * M := by positivity
 have hg_repro : g = z9_ (2 * M) h2M g := by
   refine SchwartzMap.ext λ w => ?_
   have hF : ∀ ξ:R3, fourier (g : C3_) ξ = fourier (z9_ (2 * M) h2M g : C3_) ξ := λ ξ => by
     rw [v9_ (2 * M) h2M g ξ]
     dsimp only [g]; rw [y9_, v9_ M hM u ξ]
     by_cases hle : ‖ξ‖ ≤ 2 * M
     · have h1 : ‖(2 * M)⁻¹ • ξ‖ ≤ 1 := by
         rw [norm_smul, rQ_ (inv_nonneg.mpr h2M.le), inv_mul_le_iff₀ h2M, mul_one]; exact hle
       rw [s6_ h1]; simp
     · push Not at hle
       have h2 : 2 ≤ ‖M⁻¹ • ξ‖ := by
         rw [norm_smul, rQ_ (inv_nonneg.mpr hM.le), le_inv_mul_iff₀ hM]; linarith
       rw [v8_ h2]; simp
   have hL := congr_arg (λ h : SC_ => h w) (y5_ g)
   have hR := congr_arg (λ h : SC_ => h w) (y5_ (z9_ (2 * M) h2M g))
   rw [← hL, <- hR, congrFun (sI_ _) w, congrFun (sI_ _) w,
     sF_, sF_]
   exact congr_arg (λ h : C3_ => fourierInv h w) (funext hF)
 set K : C3_ := fourierInv (x1_ (2 * M) h2M : C3_)
 have hK_eq : ∀ z:R3, K z = ((2 * M)^3 : ℂ) * fourierInv (y1_ : C3_) ((2 * M) • z) := λ z => by
   have hsc : (x1_ (2 * M) h2M : C3_) = λ ξ => (y1_ : C3_) ((2 * M)⁻¹ • ξ) := by
     ext ξ; rw [w6_, q6_]
   dsimp only [K]; rw [hsc]; simpa [inv_inv] using v1_ y1_ h2M z
 have hK_32 : (∫ z:R3, ‖K z‖ ^ (3/2:ℝ)) ^ (2/3:ℝ) = 2 * t5_ (3 / 2) * M := by
   have hnorm : (λ z:R3=> ‖K z‖ ^ (3/2:ℝ)) =
       λ z => ‖(((2 * M)^3:ℝ) : ℂ) * fourierInv (y1_ : C3_) ((2 * M) • z)‖ ^ (3/2:ℝ) := by
     ext z; rw [hK_eq z]; norm_cast
   rw [hnorm, y4_ (K := fourierInv (y1_ : C3_)) h2M,
     rU_ (by positivity) (iN_ λ _ => by positivity),
     <- rM_ h2M.le, show (3 * (3/2:ℝ) - 3) * (2/3:ℝ) = 1 by norm_num, r1_]
   have hC : (∫ z:R3, ‖fourierInv (y1_ : C3_) z‖ ^ (3/2:ℝ)) ^ (2/3:ℝ) = t5_ (3 / 2) := by
     unfold t5_; congr 1; norm_num
   rw [hC]; ring
 have hKm : Measurable K := by
   dsimp only [K]; rw [← sI_]; exact (fourierInv (x1_ (2 * M) h2M)).continuous.measurable
 have hK_int : Integrable (λ z:R3=> ‖K z‖ ^ (3/2:ℝ)) volume := by
   simpa [K, sI_] using z1_ (fourierInv (x1_ (2 * M) h2M)) (p := 3 / 2) (by norm_num)
 have hy := x7_ (K := λ z => ENNReal.ofReal ‖K z‖)
   (g := λ z => ENNReal.ofReal ‖g z‖) (p := 2) (q := 6) (r := 3 / 2)
   (by norm_num) (by norm_num) (by norm_num)
   (mO_ hKm.norm)
   (mO_ g.continuous.norm.measurable)
 have hconv : ∀ x:R3, (g : C3_) x = ∫ y:R3, K (x - y) * (g : C3_) y := λ x => by
   conv_lhs => rw [hg_repro]
   exact v3_ (x1_ (2 * M) h2M) g x
 have hLHS : ENNReal.ofReal ((∫ x:R3, ‖g x‖^6) ^ (1/6:ℝ)) ≤
     (∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal ‖K (x - y)‖ * ENNReal.ofReal ‖g y‖) ^ (6:ℝ)) ^ (1/6:ℝ) := by
   have hi6 : Integrable (λ x:R3=> ‖g x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ g (p := 6) (by norm_num)
   rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
     oE_ hi6 (aF_ λ _ => by positivity)]
   refine eP_ (lM_ λ x => ?_) (by norm_num)
   rw [hconv x, <- rN_ _ 6, <- oP2_ (nN_ _) (by norm_num)]
   refine eP_ ?_ (by norm_num)
   refine (w8_ _).trans (lM_ λ y => ?_)
   rw [nM_, oM_ (nN_ _)]
 have hKe : (∫⁻ z:R3, ENNReal.ofReal ‖K z‖ ^ (3/2:ℝ)) ^ (1 / (3/2:ℝ)) =
     ENNReal.ofReal (2 * t5_ (3 / 2) * M) := by
   rw [show (1:ℝ) / (3/2:ℝ) = 2 / 3 by norm_num, <- hK_32,
     <- oP2_ (iN_ λ _ => by positivity) (by norm_num),
     oE_ hK_int (aF_ λ _ => by positivity)]
   congr 1; refine lG_ λ z => oP2_ (nN_ (K z)) (by norm_num)
 have hge : (∫⁻ z:R3, ENNReal.ofReal ‖g z‖ ^ (2:ℝ)) ^ (1/2:ℝ) =
     ENNReal.ofReal ((∫ z:R3, ‖g z‖^2) ^ (1/2:ℝ)) := by
   rw [← oP2_ (iN_ λ _ => qN_ _) (by norm_num),
     oE_ (g.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
   congr 1; refine lG_ λ z => by
     rw [oP2_ (nN_ _) (by norm_num), r2_]
 have htot := hLHS.trans hy
 rw [hKe, hge, <- oM_ (by have := x6_ (3 / 2); positivity)] at htot
 have hreal := (oI_ (by have := x6_ (3 / 2); positivity)).mp htot
 simpa [g, z3_] using hreal
noncomputable def z7_ (J Rm δ:ℝ) (uh : SC_) (k:Fin 3) (x:R3) : ℝ :=
 ∫ y:R3, ‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k
noncomputable def divH (J Rm δ:ℝ) (uh : SC_) (x:R3) : ℝ :=
 ∫ y:R3, ‖uh y‖^2 * w2_ J Rm δ (x - y)
lemma p0_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (k:Fin 3) (x₀:R3) :
  HasFDerivAt (z7_ J Rm δ uh k)
   (∫ y:R3, (‖uh y‖^2) • fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x₀ - y)) x₀ := by
 let h : R3 -> ℝ := λ y => ‖uh y‖^2
 have hh_int : Integrable h volume := (uh.memLp 2 volume).norm.integrable_sq
 have hga_cd := y2_ hJ hRm hδ k
 have hga_fd_cont : Continuous (fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k)) :=
  hga_cd.continuous_fderiv (by norm_num)
 let F : R3 -> R3 -> ℝ := λ x y => h y * (v4_ J Rm δ (x - y)).ofLp k
 let F' : R3 -> R3 -> (R3 →L[ℝ] ℝ) := λ x y => (h y) • fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)
 have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
  aF_ λ x => ((uh.continuous.norm.pow 2).mul
   (hga_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
 have hF_int : Integrable (F x₀) volume :=
  hh_int.norm.mono'
   (((uh.continuous.norm.pow 2).mul (hga_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
   (aF_ λ y => by
    dsimp only [F, h]; rw [rA_, aM_, rQ_ (qN_ _), aO_ (qN_ _)]
    exact mul_le_of_le_one_right (qN_ _) (x0_ hJ hRm hδ k _))
 have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
  ((uh.continuous.norm.pow 2).smul (hga_fd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
 have hbound : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x y‖ ≤ (9 / δ) * ‖h y‖ :=
  aF_ λ y x _ => by
   dsimp only [F']; rw [norm_smul, mul_comm]
   exact mR_ (u8_ hJ hRm hδ k _) (nN_ _)
 have hdiff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, HasFDerivAt (λ x' => F x' y) (F' x y) x :=
  aF_ λ y x _ => by
   have hsub : HasFDerivAt (λ x':R3=> x' - y) (ContinuousLinearMap.id ℝ R3) x := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) y x)
    rwa [sub_zero] at h1
   have hcomp := (hga_cd.differentiable (by norm_num) (x - y)).hasFDerivAt.comp x hsub
   have hmul := hcomp.const_mul (h y)
   have hfd_eq : (h y) • ((fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)).comp (ContinuousLinearMap.id ℝ R3)) = F' x y := by
    ext v; rfl
   rwa [hfd_eq] at hmul
 exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
  hF_meas hF_int hF'_meas hbound (hh_int.norm.const_mul (9 / δ)) hdiff
lemma w0_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   (uh : SC_) (k:Fin 3) : ContDiff ℝ 1 (z7_ J Rm δ uh k) := by
 rw [contDiff_one_iff_fderiv]
 refine ⟨λ x => (p0_ hJ hRm hδ uh k x).differentiableAt, ?_⟩
 have hfd_eq : fderiv ℝ (z7_ J Rm δ uh k) =
     λ x => ∫ y:R3, (‖uh y‖^2) • fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y) := by
   ext x v; rw [(p0_ hJ hRm hδ uh k x).fderiv]
 rw [hfd_eq]
 have hga_fd_cont : Continuous (fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k)) :=
   (y2_ hJ hRm hδ k).continuous_fderiv (by norm_num)
 refine continuous_of_dominated
   (bound := λ y:R3=> (9 / δ) * ‖uh y‖^2) ?_ ?_
   ((uh.memLp 2 volume).norm.integrable_sq.const_mul (9 / δ)) ?_
 · intro x
   exact ((uh.continuous.norm.pow 2).smul (hga_fd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
 · intro x; refine aF_ λ y => ?_
   rw [norm_smul, rQ_ (qN_ _), mul_comm]
   exact mR_ (u8_ hJ hRm hδ k _) (qN_ _)
 · refine aF_ λ y =>
     (continuous_const (y := ‖uh y‖^2)).smul (hga_fd_cont.comp (continuous_id.sub continuous_const))
lemma e9_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (j k:Fin 3) (x:R3) :
  pd j (z7_ J Rm δ uh k) x =
   ∫ y:R3, ‖uh y‖^2 * pd j (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y) := by
 change fderiv ℝ (z7_ J Rm δ uh k) x (e3 j) = _
 rw [(p0_ hJ hRm hδ uh k x).fderiv]
 have hga_fd_cont : Continuous (fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k)) :=
  (y2_ hJ hRm hδ k).continuous_fderiv (by norm_num)
 have hint : Integrable (λ y:R3=> (‖uh y‖^2) • fderiv ℝ (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)) volume :=
  ((uh.memLp 2 volume).norm.integrable_sq.const_mul (9 / δ)).mono'
   (((uh.continuous.norm.pow 2).smul (hga_fd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
   (aF_ λ y => by
    rw [norm_smul, rQ_ (qN_ _), mul_comm]
    exact mR_ (u8_ hJ hRm hδ k _) (qN_ _))
 rw [ContinuousLinearMap.integral_apply hint (e3 j)]
 rfl
lemma o4_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (x:R3) :
  ∑ k:Fin 3, pd k (z7_ J Rm δ uh k) x = divH J Rm δ uh x := by
 simp_rw [e9_ hJ hRm hδ uh]
 have hi : ∀ k:Fin 3, Integrable (λ y:R3=> ‖uh y‖^2 * pd k (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)) volume := λ k =>
  ((uh.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ)).mono'
   (((uh.continuous.norm.pow 2).mul ((((y2_ hJ hRm hδ k).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
   (aF_ λ y => by
    rw [rA_, aM_, aO_ (qN_ _), mul_comm]
    exact mR_
     ((t2_ hJ hRm hδ k k _).trans (dL_ (by norm_num) hδ (u2_ hδ.le _))) (qN_ _))
 rw [← integral_finset_sum Finset.univ λ k _ => hi k]
 refine iG_ (aF_ λ y => ?_)
 dsimp only; rw [← Finset.mul_sum]; rfl
lemma p2_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (k:Fin 3) (x:R3) :
  |z7_ J Rm δ uh k x| ≤ ∫ y in Metric.closedBall x (Real.exp J * Rm), ‖uh y‖^2 := by
 set R : ℝ := Real.exp J * Rm
 have hzero : ∀ y ∉ Metric.closedBall x R, ‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k = 0 := λ y hy => by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
  have hgt : R ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact hy.le
  rw [h3_ hJ hRm hgt]; simp
 unfold z7_
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
 have habs : |∫ y in Metric.closedBall x R, ‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k| ≤
   ∫ y in Metric.closedBall x R, |‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k| := by
  simpa only [rA_] using norm_integral_le_integral_norm
   (μ := volume.restrict (Metric.closedBall x R)) (λ y:R3=> ‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k)
 refine habs.trans ?_
 have hiL : IntegrableOn (λ y:R3=> |‖uh y‖^2 * (v4_ J Rm δ (x - y)).ofLp k|) (Metric.closedBall x R) volume :=
  ((uh.memLp 2 volume).norm.integrable_sq.integrableOn).mono'
   (((uh.continuous.norm.pow 2).mul ((y2_ hJ hRm hδ k).continuous.comp (continuous_const.sub continuous_id))).abs).aestronglyMeasurable
   (aF_ λ y => by
    rw [rQ_ (aN_ _), aM_, aO_ (qN_ _)]
    exact mul_le_of_le_one_right (qN_ _) (x0_ hJ hRm hδ k _))
 refine setIntegral_mono_on hiL (uh.memLp 2 volume).norm.integrable_sq.integrableOn measurableSet_closedBall λ y _ => ?_
 rw [aM_, aO_ (qN_ _)]
 exact mul_le_of_le_one_right (qN_ _) (x0_ hJ hRm hδ k _)
lemma v7_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (k:Fin 3) (x:R3) :
  |z7_ J Rm δ uh k x| ≤ ∫ y:R3, ‖uh y‖^2 :=
 (p2_ hJ hRm hδ uh k x).trans
  (setIntegral_le_integral (uh.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _))
lemma f5_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (k:Fin 3) (x:R3) :
  |z7_ J Rm δ uh k x| ≤ (2 * (Real.exp J * Rm)) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) := by
 set R : ℝ := Real.exp J * Rm
 have hR : 0 < R := by positivity
 refine (p2_ hJ hRm hδ uh k x).trans ?_
 have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
 have hcs := lH_ (volume.restrict (Metric.closedBall x R)) h22
  (aemeasurable_const : AEMeasurable (λ _:R3=> (1 : ℝ≥0∞)) _)
  (mO_ (uh.continuous.norm.measurable.pow_const 2)).aemeasurable
 simp only [Pi.mul_apply, Function.comp_apply] at hcs
 have hvol_eq : volume (Metric.closedBall x R) = volume (Metric.closedBall (0:R3) R) := by
  have h1 : Metric.closedBall x R = (λ z:R3=> z + (-x)) ⁻¹' Metric.closedBall (0:R3) R := by
   ext z; simp only [Metric.mem_closedBall, Set.mem_preimage, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
  rw [h1, measure_preimage_add_right]
 have hvol_le : volume (Metric.closedBall x R) ≤ ENNReal.ofReal ((2 * R)^3) := by
  rw [hvol_eq, <- ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  exact oL_ (q7_ hR.le)
 have h4i : Integrable (λ y:R3=> ‖uh y‖^4) volume := by
  simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
 have hL : ENNReal.ofReal (∫ y in Metric.closedBall x R, ‖uh y‖^2) ≤
   ENNReal.ofReal ((2 * R) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by
  rw [oE_ (uh.memLp 2 volume).norm.integrable_sq.integrableOn
   (aF_ λ _ => qN_ _)]
  have heq1 : ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (‖uh y‖^2) =
    ∫⁻ y in Metric.closedBall x R, (1 : ℝ≥0∞) * ENNReal.ofReal (‖uh y‖^2) :=
   lG_ λ _ => (one_mul _).symm
  rw [heq1]
  refine hcs.trans ?_
  have hA : (∫⁻ _y in Metric.closedBall x R, (1 : ℝ≥0∞) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
    ENNReal.ofReal ((2 * R) ^ (3/2:ℝ)) := by
   simp only [ENNReal.one_rpow, setLIntegral_const, one_mul]
   refine (eP_ hvol_le (by norm_num)).trans_eq ?_
   rw [oP2_ (by positivity) (by norm_num),
    <- rN_ (2 * R) 3, <- rM_ (by positivity)]
   congr 2; norm_num
  have hB : (∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (‖uh y‖^2) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
    ENNReal.ofReal ((∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by
   refine (eP_ (setLIntegral_le_lintegral _ _) (by norm_num)).trans_eq ?_
   have heq4 : ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2) ^ (2:ℝ) =
     ENNReal.ofReal (∫ y:R3, ‖uh y‖^4) := by
    rw [oE_ h4i (aF_ λ _ => by positivity)]
    refine lG_ λ y => by
     rw [oP2_ (qN_ _) (by norm_num), r2_]; congr 1; ring
   rw [heq4, oP2_ (iN_ λ _ => by positivity) (by norm_num)]
  exact (mE_ hA hB).trans_eq (oM_ (by positivity)).symm
 exact (oI_ (by positivity)).mp hL
lemma o9_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (j k:Fin 3) (x:R3) :
  |pd j (z7_ J Rm δ uh k) x| ≤ (3 / δ) * ∫ y:R3, ‖uh y‖^2 := by
 rw [e9_ hJ hRm hδ uh j k x, <- integral_const_mul]
 have habs : |∫ y:R3, ‖uh y‖^2 * pd j (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)| ≤
   ∫ y:R3, |‖uh y‖^2 * pd j (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)| := by
  simpa only [rA_] using norm_integral_le_integral_norm
   (μ := volume) (λ y:R3=> ‖uh y‖^2 * pd j (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y))
 refine habs.trans ?_
 have hiL : Integrable (λ y:R3=> |‖uh y‖^2 * pd j (λ w:R3=> (v4_ J Rm δ w).ofLp k) (x - y)|) volume :=
  ((uh.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ)).mono'
   (((uh.continuous.norm.pow 2).mul ((((y2_ hJ hRm hδ k).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp (continuous_const.sub continuous_id))).abs).aestronglyMeasurable
   (aF_ λ y => by
    rw [rQ_ (aN_ _), aM_, aO_ (qN_ _), mul_comm]
    exact mR_
     ((t2_ hJ hRm hδ j k _).trans (dL_ (by norm_num) hδ (u2_ hδ.le _))) (qN_ _))
 refine integral_mono hiL ((uh.memLp 2 volume).norm.integrable_sq.const_mul (3 / δ)) λ y => ?_
 rw [aM_, aO_ (qN_ _), mul_comm]
 exact mR_
  ((t2_ hJ hRm hδ j k _).trans (dL_ (by norm_num) hδ (u2_ hδ.le _))) (qN_ _)
lemma i6_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   (uh : SC_) (x:R3) :
   |divH J Rm δ uh x| ≤
     32 * (Real.exp J * Rm) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) := by
 set R : ℝ := Real.exp J * Rm
 have hR : 0 < R := by positivity
 have hzero : ∀ y ∉ Metric.closedBall x R, ‖uh y‖^2 * w2_ J Rm δ (x - y) = 0 := λ y hy => by
   rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
   rw [s1_ hJ hRm hδ (by rw [norm_sub_rev]; exact hy.le), mul_zero]
 unfold divH
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
 have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
 have hL : ENNReal.ofReal |∫ y in Metric.closedBall x R, ‖uh y‖^2 * w2_ J Rm δ (x - y)| ≤
     ENNReal.ofReal (32 * R ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by
   have hpt : ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal |‖uh y‖^2 * w2_ J Rm δ (x - y)| ≤
       ENNReal.ofReal 4 * ∫⁻ y in Metric.closedBall x R,
         ENNReal.ofReal (1 / rEps δ (x - y)) * ENNReal.ofReal (‖uh y‖^2) := by
     rw [← lC_ _ _ oT_]
     refine setLIntegral_mono' measurableSet_closedBall λ y _ => ?_
     have hrp : 0 < rEps δ (x - y) := y7_ hδ (x - y)
     rw [← oM_ (by positivity), <- oM_ (by norm_num)]
     refine oL_ ?_
     rw [aM_, aO_ (qN_ _)]
     calc ‖uh y‖^2 * |w2_ J Rm δ (x - y)|
         ≤ ‖uh y‖^2 * (4 / rEps δ (x - y)) := mL_ (l6_ hJ hRm hδ _) (qN_ _)
       _ = 4 * (1 / rEps δ (x - y) * ‖uh y‖^2) := by ring
   have hcs := lH_ (volume.restrict (Metric.closedBall x R)) h22
     (mO_ ((continuous_const (y := (1:ℝ))).div
       ((x4_ hδ).continuous.comp ((continuous_const (y := x)).sub continuous_id)) λ y => (y7_ hδ _).ne').measurable).aemeasurable
     (mO_ (uh.continuous.norm.pow 2).measurable).aemeasurable
   simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hcs
   have hA : (∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (1 / rEps δ (x - y)) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (8 * R ^ (1/2:ℝ)) := by
     have hchg : ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (1 / rEps δ (x - y)) ^ (2:ℝ) =
         ∫⁻ z in Metric.closedBall (0:R3) R, ENNReal.ofReal ((1 / rEps δ z)^2) := by
       have hmp : MeasurePreserving (λ y:R3=> x - y) volume volume :=
         Measure.measurePreserving_sub_left volume x
       have hpre : Metric.closedBall x R = (λ y:R3=> x - y) ⁻¹' Metric.closedBall (0:R3) R := by
         ext y; simp only [Metric.mem_closedBall, Set.mem_preimage, dist_eq_norm, sub_zero, norm_sub_rev]
       rw [hpre]
       have heq := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
         (λ z:R3=> ENNReal.ofReal ((1 / rEps δ z)^2)) (Metric.closedBall (0:R3) R)
       refine (lG_ λ y => ?_).trans heq
       rw [oP2_ (div_nonneg zero_le_one (y7_ hδ _).le) (by norm_num), r2_]
     rw [hchg]
     have hint : IntegrableOn (λ z:R3=> (1 / rEps δ z)^2) (Metric.closedBall (0:R3) R) volume :=
       ((continuous_const.div (x4_ hδ).continuous λ z => (y7_ hδ z).ne').pow 2).continuousOn.integrableOn_compact
         (isCompact_closedBall 0 R)
     rw [← oE_ hint (aF_ λ _ => qN_ _),
       oP2_ (sN_ measurableSet_closedBall λ _ _ => qN_ _) (by norm_num)]
     refine oL_ ?_
     have hbd := u6_ hR hδ
     have hpow := rL_ (sN_ measurableSet_closedBall λ _ _ => qN_ _) hbd (by norm_num : (0:ℝ) ≤ 1 / 2)
     refine hpow.trans_eq ?_
     rw [rU_ (by norm_num) hR.le,
       show (64:ℝ) ^ (1/2:ℝ) = 8 by rw [show (64:ℝ) = 8^2 by norm_num, <- rN_ 8 2, <- rM_ (by norm_num)]; norm_num]
   have hB : (∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (‖uh y‖^2) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal ((∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by
     have h4i : Integrable (λ y:R3=> ‖uh y‖^4) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
     refine (eP_ (setLIntegral_le_lintegral _ _) (by norm_num)).trans_eq ?_
     have heq4 : ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2) ^ (2:ℝ) =
         ENNReal.ofReal (∫ y:R3, ‖uh y‖^4) := by
       rw [oE_ h4i (aF_ λ _ => by positivity)]
       refine lG_ λ y => by
         rw [oP2_ (qN_ _) (by norm_num), r2_]; congr 1; ring
     rw [heq4, oP2_ (iN_ λ _ => by positivity) (by norm_num)]
   calc ENNReal.ofReal |∫ y in Metric.closedBall x R, _|
       ≤ ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal |_| := z6_ _
     _ ≤ ENNReal.ofReal 4 * _ := hpt
     _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (8 * R ^ (1/2:ℝ)) * ENNReal.ofReal ((∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ))) :=
         mE_ le_rfl (hcs.trans (mE_ hA hB))
     _ = _ := by
         rw [← oM_ (by positivity), <- oM_ (by norm_num : (0:ℝ) ≤ 4)]
         congr 1; ring
 exact (oI_ (by positivity)).mp hL
noncomputable def pBr (f g : SC_) (k:Fin 3) (x:R3) : ℝ :=
 (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((g : C3_) x) -
  fderiv ℝ (g : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re
lemma f4_ (v : SC_) (k:Fin 3) (x:R3) :
   pBr (z0_ v) v k x =
     (2/3:ℝ) * ((schwartzPdc k (y3_ (z0_ v) (z5_ v)) : C3_) x).re := by
 have hv_d : DifferentiableAt ℝ (v : C3_) x := (v.smooth 2).differentiable (by norm_num) x
 have hvc_d : DifferentiableAt ℝ (λ y => starRingEnd ℂ ((v : C3_) y)) x :=
   Complex.conjCLE.differentiableAt.comp x hv_d
 have hsq_d : DifferentiableAt ℝ (λ y => (v : C3_) y * starRingEnd ℂ ((v : C3_) y)) x := hv_d.mul hvc_d
 have h4_d : DifferentiableAt ℝ (λ y => ((v : C3_) y * starRingEnd ℂ ((v : C3_) y))^2) x := hsq_d.pow 2
 have hq_eq : (z0_ v : C3_) = λ y => ((v : C3_) y * starRingEnd ℂ ((v : C3_) y))^2 * (v : C3_) y := by
   ext y; rw [x2_, Complex.mul_conj, Complex.normSq_eq_norm_sq, <- Complex.ofReal_pow]; congr 2; ring
 have hfd_c : fderiv ℝ (λ y => starRingEnd ℂ ((v : C3_) y)) x (e3 k) =
     starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) := by
   have hcomp := (Complex.conjCLE.hasFDerivAt.comp x hv_d.hasFDerivAt).fderiv
   change fderiv ℝ (Complex.conjCLE ∘ (v : C3_)) x (e3 k) = _; rw [hcomp]; rfl
 have hfd_sq : fderiv ℝ (λ y => (v : C3_) y * starRingEnd ℂ ((v : C3_) y)) x (e3 k) =
     (v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
     starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k) := by
   have hmul := (hv_d.hasFDerivAt.mul hvc_d.hasFDerivAt).fderiv
   change fderiv ℝ ((v : C3_) * λ y => starRingEnd ℂ ((v : C3_) y)) x (e3 k) = _
   rw [hmul]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hfd_c]
 have hfd_4 : fderiv ℝ (λ y => ((v : C3_) y * starRingEnd ℂ ((v : C3_) y))^2) x (e3 k) =
     2 * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x)) *
       ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
        starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k)) := by
   have hpow := (hasDerivAt_pow 2 ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))).comp_hasFDerivAt x hsq_d.hasFDerivAt
   change fderiv ℝ ((λ z : ℂ => z^2) ∘ λ y => (v : C3_) y * starRingEnd ℂ ((v : C3_) y)) x (e3 k) = _
   rw [hpow.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat, pow_one, hfd_sq]; ring
 have hfd_q : fderiv ℝ (z0_ v : C3_) x (e3 k) =
     ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))^2 * fderiv ℝ (v : C3_) x (e3 k) +
     (v : C3_) x * (2 * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x)) *
       ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
        starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k))) := by
   rw [hq_eq]
   have h5 := (h4_d.hasFDerivAt.mul hv_d.hasFDerivAt).fderiv
   change fderiv ℝ ((λ y => ((v : C3_) y * starRingEnd ℂ ((v : C3_) y))^2) * (v : C3_)) x (e3 k) = _
   rw [h5]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hfd_4]
 have h6_eq : (y3_ (z0_ v) (z5_ v) : C3_) =
     λ y => ((v : C3_) y * starRingEnd ℂ ((v : C3_) y))^3 := by
   ext y; rw [x3_, hq_eq, w7_]; ring
 have hfd_6 : (schwartzPdc k (y3_ (z0_ v) (z5_ v)) : C3_) x =
     3 * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))^2 *
       ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
        starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k)) := by
   rw [z3_, h6_eq]
   have hpow := (hasDerivAt_pow 3 ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))).comp_hasFDerivAt x hsq_d.hasFDerivAt
   change fderiv ℝ ((λ z : ℂ => z^3) ∘ λ y => (v : C3_) y * starRingEnd ℂ ((v : C3_) y)) x (e3 k) = _
   rw [hpow.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat, hfd_sq]
 have hLHS : fderiv ℝ (z0_ v : C3_) x (e3 k) * starRingEnd ℂ ((v : C3_) x) -
     fderiv ℝ (v : C3_) x (e3 k) * starRingEnd ℂ ((z0_ v : C3_) x) =
     2 * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))^2 *
       ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
        starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k)) := by
   rw [hfd_q, hq_eq]
   simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
   ring
 unfold pBr
 rw [hLHS, hfd_6]
 have hsc : (2 : ℂ) * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))^2 *
     ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
      starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k)) =
     ((2/3:ℝ) : ℂ) * (3 * ((v : C3_) x * starRingEnd ℂ ((v : C3_) x))^2 *
       ((v : C3_) x * starRingEnd ℂ (fderiv ℝ (v : C3_) x (e3 k)) +
        starRingEnd ℂ ((v : C3_) x) * fderiv ℝ (v : C3_) x (e3 k))) := by
   push_cast; ring
 rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
lemma p6_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   (uh f : SC_) :
   ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((schwartzPdc k f : C3_) x).re =
     - ∫ x:R3, divH J Rm δ uh x * ((f : C3_) x).re := by
 have hk : ∀ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((schwartzPdc k f : C3_) x).re =
     - ∫ x:R3, pd k (z7_ J Rm δ uh k) x * ((f : C3_) x).re := λ k => by
   have hB : ∃ B:ℝ, ∀ x:R3, |z7_ J Rm δ uh k x| ≤ B ∧ |pd k (z7_ J Rm δ uh k) x| ≤ B :=
     ⟨max 1 (3 / δ) * ∫ y:R3, ‖uh y‖^2, λ x =>
       ⟨(v7_ hJ hRm hδ uh k x).trans (le_mul_of_one_le_left (iN_ λ _ => qN_ _) (lML_ _ _)),
        (o9_ hJ hRm hδ uh k k x).trans (mR_ (le_max_right _ _) (iN_ λ _ => qN_ _))⟩⟩
   have hibp := congr_arg Complex.re (q9_ k (z7_ J Rm δ uh k) (w0_ hJ hRm hδ uh k) hB f)
   have hI2 := ∫ y:R3, ‖uh y‖^2
   have hiL : Integrable (λ x:R3=> (z7_ J Rm δ uh k x : ℂ) * (schwartzPdc k f : C3_) x) volume :=
     ((schwartzPdc k f).integrable.norm.const_mul (∫ y:R3, ‖uh y‖^2)).mono'
       ((Complex.continuous_ofReal.comp (w0_ hJ hRm hδ uh k).continuous).mul (schwartzPdc k f).continuous).aestronglyMeasurable
       (aF_ λ x => by
         rw [nM_, cR_, rA_]
         exact mR_ (v7_ hJ hRm hδ uh k x) (nN_ _))
   have hiR : Integrable (λ x:R3=> (pd k (z7_ J Rm δ uh k) x : ℂ) * (f : C3_) x) volume :=
     (f.integrable.norm.const_mul ((3 / δ) * ∫ y:R3, ‖uh y‖^2)).mono'
       ((Complex.continuous_ofReal.comp (((w0_ hJ hRm hδ uh k).continuous_fderiv (by norm_num)).clm_apply continuous_const)).mul f.continuous).aestronglyMeasurable
       (aF_ λ x => by
         rw [nM_, cR_, rA_]
         exact mR_ (o9_ hJ hRm hδ uh k k x) (nN_ _))
   rw [Complex.neg_re] at hibp
   change Complex.reCLM _ = - Complex.reCLM _ at hibp
   rw [← Complex.reCLM.integral_comp_comm hiL, <- Complex.reCLM.integral_comp_comm hiR] at hibp
   simpa [Complex.reCLM_apply, Complex.mul_re] using hibp
 have hi_pd : ∀ k:Fin 3, Integrable (λ x:R3=> pd k (z7_ J Rm δ uh k) x * ((f : C3_) x).re) volume := λ k =>
   (f.integrable.norm.const_mul ((3 / δ) * ∫ y:R3, ‖uh y‖^2)).mono'
     (((((w0_ hJ hRm hδ uh k).continuous_fderiv (by norm_num)).clm_apply continuous_const)).mul
       (Complex.continuous_re.comp f.continuous)).aestronglyMeasurable
     (aF_ λ x => by
       rw [rA_, aM_]
       exact mD_ (o9_ hJ hRm hδ uh k k x) (cA_ _) (aN_ _) (by positivity))
 simp_rw [hk, Finset.sum_neg_distrib, <- integral_finset_sum Finset.univ λ k _ => hi_pd k]
 congr 1; refine iG_ (aF_ λ x => ?_)
 dsimp only; rw [← Finset.sum_mul, o4_ hJ hRm hδ uh x]
lemma l3_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh f g : SC_) :
  ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr f g k x =
   - (∫ x:R3, divH J Rm δ uh x * ((f : C3_) x * starRingEnd ℂ ((g : C3_) x)).re) -
   2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re := by
 have hpt : ∀ k:Fin 3, ∀ x:R3,
   pBr f g k x = ((schwartzPdc k (y3_ f (z5_ g)) : C3_) x).re -
    2 * ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re := λ k x => by
  have hprod : (schwartzPdc k (y3_ f (z5_ g)) : C3_) x =
    (schwartzPdc k f : C3_) x * (z5_ g : C3_) x +
    (f : C3_) x * (schwartzPdc k (z5_ g) : C3_) x := by
   have hfun : (y3_ f (z5_ g) : C3_) = (f : C3_) * (z5_ g : C3_) := funext (x3_ _ _)
   change fderiv ℝ (y3_ f (z5_ g) : C3_) x (e3 k) = _
   rw [hfun, (((f.smooth 2).differentiable (by norm_num) x).hasFDerivAt.mul
    (((z5_ g).smooth 2).differentiable (by norm_num) x).hasFDerivAt).fderiv]
   simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
   rw [z3_, z3_]; ring
  rw [hprod, Complex.add_re, z3_, w7_, q2_, z3_]
  have hconj : ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re =
    (fderiv ℝ (g : C3_) x (e3 k) * starRingEnd ℂ ((f : C3_) x)).re := by
   rw [← Complex.conj_re]; simp [mul_comm]
  unfold pBr; rw [Complex.sub_re, <- hconj]; ring
 have hi1 : ∀ k:Fin 3, Integrable (λ x:R3=> z7_ J Rm δ uh k x * ((schwartzPdc k (y3_ f (z5_ g)) : C3_) x).re) volume := λ k =>
  ((schwartzPdc k (y3_ f (z5_ g))).integrable.norm.const_mul (∫ y:R3, ‖uh y‖^2)).mono'
   ((w0_ hJ hRm hδ uh k).continuous.mul (Complex.continuous_re.comp (schwartzPdc k (y3_ f (z5_ g))).continuous)).aestronglyMeasurable
   (aF_ λ x => by
    rw [rA_, aM_]
    exact mD_ (v7_ hJ hRm hδ uh k x) (cA_ _) (aN_ _) (iN_ λ _ => qN_ _))
 have hi2 : ∀ k:Fin 3, Integrable (λ x:R3=> z7_ J Rm δ uh k x * ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re) volume := λ k => by
  have hprod : Integrable (λ x:R3=> ‖f x‖ * ‖(schwartzPdc k g) x‖) volume :=
   ((f.memLp 2 volume).norm.integrable_sq.add ((schwartzPdc k g).memLp 2 volume).norm.integrable_sq).mono'
    (f.continuous.norm.mul (schwartzPdc k g).continuous.norm).aestronglyMeasurable
    (aF_ λ x => by
     rw [rQ_ (mN_ (nN_ _) (nN_ _))]
     simp only [Pi.add_apply]; nlinarith [qN_ (‖f x‖ - ‖(schwartzPdc k g) x‖)])
  exact (hprod.const_mul (∫ y:R3, ‖uh y‖^2)).mono'
   ((w0_ hJ hRm hδ uh k).continuous.mul
    (Complex.continuous_re.comp (f.continuous.mul (Complex.conjCLE.continuous.comp (schwartzPdc k g).continuous)))).aestronglyMeasurable
   (aF_ λ x => by
    rw [rA_, aM_]
    refine mD_ (v7_ hJ hRm hδ uh k x) ?_ (aN_ _) (iN_ λ _ => qN_ _)
    exact (cA_ _).trans_eq (by rw [nM_, cC_, <- z3_]))
 have hsplit : ∀ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr f g k x =
   (∫ x:R3, z7_ J Rm δ uh k x * ((schwartzPdc k (y3_ f (z5_ g)) : C3_) x).re) -
   2 * (∫ x:R3, z7_ J Rm δ uh k x * ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re) := λ k => by
  have heq : (λ x:R3=> z7_ J Rm δ uh k x * pBr f g k x) =
    λ x => z7_ J Rm δ uh k x * ((schwartzPdc k (y3_ f (z5_ g)) : C3_) x).re -
     2 * (z7_ J Rm δ uh k x * ((f : C3_) x * starRingEnd ℂ (fderiv ℝ (g : C3_) x (e3 k))).re) := by
   ext x; rw [hpt k x]; ring
  rw [heq, integral_sub (hi1 k) ((hi2 k).const_mul 2), integral_const_mul]
 simp_rw [hsplit, Finset.sum_sub_distrib, <- Finset.mul_sum]
 rw [p6_ hJ hRm hδ uh (y3_ f (z5_ g))]
 congr 1; congr 1; refine iG_ (aF_ λ x => ?_)
 dsimp only; rw [x3_, w7_]
lemma g7_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh f g : SC_) :
  ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr f g k x =
   (∫ x:R3, divH J Rm δ uh x * ((f : C3_) x * starRingEnd ℂ ((g : C3_) x)).re) +
   2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((g : C3_) x)).re := by
 have hanti : ∀ k:Fin 3, ∀ x:R3, pBr f g k x = - pBr g f k x := λ k x => by
  unfold pBr; rw [← Complex.neg_re]; congr 1; ring
 have hL : ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr f g k x =
   -(∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr g f k x) := by
  rw [← Finset.sum_neg_distrib]
  refine fC_ rfl λ k _ => ?_
  rw [← integral_neg]; refine iG_ (aF_ λ x => by dsimp only; rw [hanti k x]; ring)
 rw [hL, l3_ hJ hRm hδ uh g f]
 have heq1 : (∫ x:R3, divH J Rm δ uh x * ((g : C3_) x * starRingEnd ℂ ((f : C3_) x)).re) =
   ∫ x:R3, divH J Rm δ uh x * ((f : C3_) x * starRingEnd ℂ ((g : C3_) x)).re :=
  iG_ (aF_ λ x => by
   dsimp only; congr 1; rw [← Complex.conj_re]; simp [mul_comm])
 have heq2 : ∀ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((g : C3_) x * starRingEnd ℂ (fderiv ℝ (f : C3_) x (e3 k))).re =
   ∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (f : C3_) x (e3 k) * starRingEnd ℂ ((g : C3_) x)).re := λ k =>
  iG_ (aF_ λ x => by
   dsimp only; congr 1; rw [← Complex.conj_re]; simp [mul_comm])
 rw [heq1]; simp_rw [heq2]; ring
lemma k6_ {J Rm δ M : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) (hM : 0 < M)
  (u : SC_) :
  let uh := z2_ M hM u
  let ul := z9_ M hM u
  let efS := z2_ M hM (z0_ u) - z0_ uh
  ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr efS uh k x =
   -(2/3:ℝ) * (∫ x:R3, divH J Rm δ uh x * (‖u x‖^6 - ‖uh x‖^6)) +
   (∫ x:R3, divH J Rm δ uh x * ((z0_ u : C3_) x * starRingEnd ℂ ((ul : C3_) x)).re) +
   2 * (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re) -
   (∫ x:R3, divH J Rm δ uh x * ((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re) -
   2 * (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re) := by
 intro uh ul efS
 have hpBr_int : ∀ f g : SC_, ∀ k:Fin 3,
   Integrable (λ x:R3=> z7_ J Rm δ uh k x * pBr f g k x) volume := λ f g k => by
  have h1 : Integrable (λ x:R3=> ‖(schwartzPdc k f) x‖ * ‖g x‖) volume :=
   (((schwartzPdc k f).memLp 2 volume).norm.integrable_sq.add (g.memLp 2 volume).norm.integrable_sq).mono'
    ((schwartzPdc k f).continuous.norm.mul g.continuous.norm).aestronglyMeasurable
    (aF_ λ x => by
     rw [rQ_ (mN_ (nN_ _) (nN_ _))]
     simp only [Pi.add_apply]; nlinarith [qN_ (‖(schwartzPdc k f) x‖ - ‖g x‖)])
  have h2 : Integrable (λ x:R3=> ‖(schwartzPdc k g) x‖ * ‖f x‖) volume :=
   (((schwartzPdc k g).memLp 2 volume).norm.integrable_sq.add (f.memLp 2 volume).norm.integrable_sq).mono'
    ((schwartzPdc k g).continuous.norm.mul f.continuous.norm).aestronglyMeasurable
    (aF_ λ x => by
     rw [rQ_ (mN_ (nN_ _) (nN_ _))]
     simp only [Pi.add_apply]; nlinarith [qN_ (‖(schwartzPdc k g) x‖ - ‖f x‖)])
  exact ((h1.add h2).const_mul (∫ y:R3, ‖uh y‖^2)).mono'
   ((w0_ hJ hRm hδ uh k).continuous.mul
    (Complex.continuous_re.comp (((schwartzPdc k f).continuous.mul (Complex.conjCLE.continuous.comp g.continuous)).sub
     ((schwartzPdc k g).continuous.mul (Complex.conjCLE.continuous.comp f.continuous))))).aestronglyMeasurable
   (aF_ λ x => by
    rw [rA_, aM_]
    refine mD_ (v7_ hJ hRm hδ uh k x) ?_ (aN_ _) (iN_ λ _ => qN_ _)
    refine (cA_ _).trans ((norm_sub_le _ _).trans ?_)
    simp only [nM_, cC_, <- z3_, Pi.add_apply]; exact le_rfl)
 have hsplit_pt : ∀ k:Fin 3, ∀ x:R3,
   pBr efS uh k x = pBr (z0_ u) u k x - pBr (z0_ uh) uh k x -
    pBr (z0_ u) ul k x - pBr (z9_ M hM (z0_ u)) uh k x := λ k x => by
  have hef_eq : efS = z0_ u - z9_ M hM (z0_ u) - z0_ uh := rfl
  have huh_eq : uh = u - ul := rfl
  have hfd_sub : ∀ a b : SC_, fderiv ℝ ((a - b : SC_) : C3_) x (e3 k) =
    fderiv ℝ (a : C3_) x (e3 k) - fderiv ℝ (b : C3_) x (e3 k) := λ a b => by
   have heq : ((a - b : SC_) : C3_) = (a : C3_) - (b : C3_) := funext λ y => SchwartzMap.sub_apply a b y
   rw [heq, (((a.smooth 2).differentiable (by norm_num) x).hasFDerivAt.sub
    ((b.smooth 2).differentiable (by norm_num) x).hasFDerivAt).fderiv]; rfl
  unfold pBr
  rw [hef_eq, hfd_sub, hfd_sub]
  simp only [SchwartzMap.sub_apply, map_sub]
  have hfd_uh : fderiv ℝ (uh : C3_) x (e3 k) = fderiv ℝ (u : C3_) x (e3 k) - fderiv ℝ (ul : C3_) x (e3 k) := hfd_sub u ul
  have hv_uh : (uh : C3_) x = (u : C3_) x - (ul : C3_) x := SchwartzMap.sub_apply u ul x
  simp only [← Complex.sub_re]
  congr 1
  rw [hfd_uh, hv_uh, map_sub]
  ring
 have hsum_split : ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr efS uh k x =
   (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z0_ u) u k x) -
   (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z0_ uh) uh k x) -
   (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z0_ u) ul k x) -
   (∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z9_ M hM (z0_ u)) uh k x) := by
  simp_rw [← Finset.sum_sub_distrib]
  refine fC_ rfl λ k _ => ?_
  have i1 := hpBr_int (z0_ u) u k
  have i2 := hpBr_int (z0_ uh) uh k
  have i3 := hpBr_int (z0_ u) ul k
  have i4 := hpBr_int (z9_ M hM (z0_ u)) uh k
  have j12 : Integrable (λ x:R3=> z7_ J Rm δ uh k x * pBr (z0_ u) u k x -
    z7_ J Rm δ uh k x * pBr (z0_ uh) uh k x) volume := i1.sub i2
  have j123 : Integrable (λ x:R3=> (z7_ J Rm δ uh k x * pBr (z0_ u) u k x -
    z7_ J Rm δ uh k x * pBr (z0_ uh) uh k x) -
    z7_ J Rm δ uh k x * pBr (z0_ u) ul k x) volume := j12.sub i3
  rw [← integral_sub i1 i2, <- integral_sub j12 i3, <- integral_sub j123 i4]
  refine iG_ (aF_ λ x => by dsimp only; rw [hsplit_pt k x]; ring)
 have hself : ∀ v : SC_,
   ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z0_ v) v k x =
    -(2/3:ℝ) * ∫ x:R3, divH J Rm δ uh x * ‖v x‖^6 := λ v => by
  have h1 : ∀ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr (z0_ v) v k x =
    (2/3:ℝ) * ∫ x:R3, z7_ J Rm δ uh k x * ((schwartzPdc k (y3_ (z0_ v) (z5_ v)) : C3_) x).re := λ k => by
   rw [← integral_const_mul]
   refine iG_ (aF_ λ x => by dsimp only; rw [f4_ v k x]; ring)
  simp_rw [h1, <- Finset.mul_sum, p6_ hJ hRm hδ uh (y3_ (z0_ v) (z5_ v))]
  rw [mul_neg, <- neg_mul]
  congr 1; refine iG_ (aF_ λ x => ?_)
  dsimp only; congr 1
  rw [x3_, x2_, w7_, mul_assoc, Complex.mul_conj,
   Complex.normSq_eq_norm_sq, <- Complex.ofReal_mul, Complex.ofReal_re]; ring
 have hi6_div : ∀ v : SC_, Integrable (λ x:R3=> divH J Rm δ uh x * ‖v x‖^6) volume := λ v => by
  have hi6 : Integrable (λ x:R3=> ‖v x‖^6) volume := by
   simpa [Real.rpow_ofNat] using z1_ v (p := 6) (by norm_num)
  set hC := 32 * (Real.exp J * Rm) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)
  have hcont_d : Continuous (divH J Rm δ uh) := by
   have heq : divH J Rm δ uh = λ x => ∑ k:Fin 3, pd k (z7_ J Rm δ uh k) x :=
    funext λ x => (o4_ hJ hRm hδ uh x).symm
   rw [heq]
   exact continuous_finset_sum Finset.univ λ k _ =>
    ((w0_ hJ hRm hδ uh k).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hi6.const_mul hC).mono' (hcont_d.mul (v.continuous.norm.pow 6)).aestronglyMeasurable
   (aF_ λ x => by
    rw [rA_, aM_, aO_ (pN_ (nN_ _) 6)]
    exact mR_ (i6_ hJ hRm hδ uh x) (pN_ (nN_ _) 6))
 rw [hsum_split, hself u, hself uh, l3_ hJ hRm hδ uh (z0_ u) ul,
  g7_ hJ hRm hδ uh (z9_ M hM (z0_ u)) uh]
 have hsub6 : (∫ x:R3, divH J Rm δ uh x * (‖u x‖^6 - ‖uh x‖^6)) =
   (∫ x:R3, divH J Rm δ uh x * ‖u x‖^6) - (∫ x:R3, divH J Rm δ uh x * ‖uh x‖^6) := by
  rw [← integral_sub (hi6_div u) (hi6_div uh)]
  exact iG_ (aF_ λ x => by ring)
 rw [hsub6]; ring
end OMA.KV_FLIM_H2
namespace OMA.KV_FLIM_H2
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff
noncomputable def j9_ : ℝ :=
 ∑ j:Fin 3, ∫ z:R3, ‖(schwartzPdc j (fourierInv y1_) : C3_) z‖
lemma q4_ : 0 ≤ j9_ :=
 fS_ λ _ _ => iN_ λ _ => nN_ _
lemma u9_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
   (uh : SC_) (x:R3) :
   ∫ y:R3, ‖uh y‖^2 * |w2_ J Rm δ (x - y)| ≤
     8 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (uh : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) *
       (∫ y in Metric.closedBall x (Real.exp J * Rm), ‖uh y‖^2) ^ (1/2:ℝ) := by
 set R : ℝ := Real.exp J * Rm
 have hzero : ∀ y ∉ Metric.closedBall x R, ‖uh y‖^2 * |w2_ J Rm δ (x - y)| = 0 := λ y hy => by
   rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
   rw [s1_ hJ hRm hδ (by rw [norm_sub_rev]; exact hy.le), abs_zero, mul_zero]
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
 have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
 have hL : ENNReal.ofReal (∫ y in Metric.closedBall x R, ‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
     ENNReal.ofReal (8 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (uh : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) *
       (∫ y in Metric.closedBall x R, ‖uh y‖^2) ^ (1/2:ℝ)) := by
   have hpt : ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
       ENNReal.ofReal 4 * ∫⁻ y in Metric.closedBall x R,
         ENNReal.ofReal (‖uh y‖ / rEps δ (y - x)) * ENNReal.ofReal ‖uh y‖ := by
     rw [← lC_ _ _ oT_]
     refine setLIntegral_mono' measurableSet_closedBall λ y _ => ?_
     have hrp : 0 < rEps δ (y - x) := y7_ hδ (y - x)
     rw [← oM_ (by positivity), <- oM_ (by norm_num)]
     refine oL_ ?_
     have hsym : rEps δ (x - y) = rEps δ (y - x) := by unfold rEps; rw [norm_sub_rev]
     calc ‖uh y‖^2 * |w2_ J Rm δ (x - y)|
         ≤ ‖uh y‖^2 * (4 / rEps δ (x - y)) := mL_ (l6_ hJ hRm hδ _) (qN_ _)
       _ = 4 * (‖uh y‖ / rEps δ (y - x) * ‖uh y‖) := by rw [hsym]; ring
   have hcs := lH_ (volume.restrict (Metric.closedBall x R)) h22
     (mO_ (uh.continuous.norm.div
       ((x4_ hδ).continuous.comp (continuous_id.sub (continuous_const (y := x)))) λ y => (y7_ hδ _).ne').measurable).aemeasurable
     (mO_ uh.continuous.norm.measurable).aemeasurable
   simp only [Pi.mul_apply, Function.comp_apply] at hcs
   have hA : (∫⁻ y in Metric.closedBall x R, ENNReal.ofReal (‖uh y‖ / rEps δ (y - x)) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (2 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (uh : C3_) y (e3 j)‖^2) ^ (1/2:ℝ)) := by
     refine (eP_ (setLIntegral_le_lintegral _ _) (by norm_num)).trans ?_
     have hi_h : Integrable (λ y:R3=> ‖uh y‖^2 / rEps δ (y - x)^2) volume :=
       ((uh.memLp 2 volume).norm.integrable_sq.const_mul (1 / δ^2)).mono'
         ((uh.continuous.norm.pow 2).div (((x4_ hδ).continuous.comp (continuous_id.sub continuous_const)).pow 2)
           λ y => (pow_pos (y7_ hδ _) 2).ne').aestronglyMeasurable
         (aF_ λ y => by
           rw [rQ_ (by positivity), div_eq_inv_mul, one_div]
           exact mR_ (inv_anti₀ (sq_pos_of_pos hδ) (pL_ hδ.le (u2_ hδ.le _) 2)) (qN_ _))
     have heq : ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖ / rEps δ (y - x)) ^ (2:ℝ) =
         ENNReal.ofReal (∫ y:R3, ‖uh y‖^2 / rEps δ (y - x)^2) := by
       rw [oE_ hi_h (aF_ λ _ => by positivity)]
       refine lG_ λ y => by
         rw [oP2_ (div_nonneg (nN_ _) (y7_ hδ _).le) (by norm_num), r2_, div_pow]
     rw [heq, oP2_ (iN_ λ _ => by positivity) (by norm_num)]
     refine oL_ ?_
     have hh := g1_ hδ x uh
     have hpow := rL_ (iN_ λ _ => by positivity) hh (by norm_num : (0:ℝ) ≤ 1 / 2)
     refine hpow.trans_eq ?_
     rw [rU_ (by norm_num) (fS_ λ _ _ => iN_ λ _ => qN_ _),
       show (4:ℝ) ^ (1/2:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, <- rN_ 2 2, <- rM_ (by norm_num)]; norm_num]
   have hB : (∫⁻ y in Metric.closedBall x R, ENNReal.ofReal ‖uh y‖ ^ (2:ℝ)) ^ (1/2:ℝ) =
       ENNReal.ofReal ((∫ y in Metric.closedBall x R, ‖uh y‖^2) ^ (1/2:ℝ)) := by
     rw [← oP2_ (sN_ measurableSet_closedBall λ _ _ => qN_ _) (by norm_num),
       oE_ (uh.memLp 2 volume).norm.integrable_sq.integrableOn (aF_ λ _ => qN_ _)]
     congr 1; refine lG_ λ y => by
       rw [oP2_ (nN_ _) (by norm_num), r2_]
   calc ENNReal.ofReal (∫ y in Metric.closedBall x R, _)
       ≤ ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal _ := y8_ λ _ => by positivity
     _ ≤ ENNReal.ofReal 4 * _ := hpt
     _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (2 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (uh : C3_) y (e3 j)‖^2) ^ (1/2:ℝ)) *
           ENNReal.ofReal ((∫ y in Metric.closedBall x R, ‖uh y‖^2) ^ (1/2:ℝ))) :=
         mE_ le_rfl (hcs.trans (mE_ hA hB.le))
     _ = _ := by
         rw [← oM_ (by positivity), <- oM_ (by norm_num : (0:ℝ) ≤ 4)]
         congr 1; ring
 exact (oI_ (by positivity)).mp hL
lemma f1_ {J Rm δ : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ)
  (uh : SC_) (x:R3) :
  |divH J Rm δ uh x| ≤
   8 * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (uh : C3_) y (e3 j)‖^2) ^ (1/2:ℝ) *
    (∫ y in Metric.closedBall x (Real.exp J * Rm), ‖uh y‖^2) ^ (1/2:ℝ) := by
 unfold divH
 have h1 : |∫ y:R3, ‖uh y‖^2 * w2_ J Rm δ (x - y)| ≤
   ∫ y:R3, ‖uh y‖^2 * |w2_ J Rm δ (x - y)| :=
  (abs_integral_le_integral_abs).trans_eq (iG_ (aF_ λ y => by
   dsimp only; rw [aM_, aO_ (qN_ _)]))
 exact h1.trans (u9_ hJ hRm hδ uh x)
lemma g0_ (uh ul : SC_) :
   ∫ x:R3, ‖uh x‖^4 * ‖ul x‖ ≤
     (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) *
     (∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ) *
     (∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ) := by
 have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
 have h32_3 : (3/2:ℝ).HolderConjugate 3 := rH_.mpr ⟨by norm_num, by norm_num⟩
 have h1 := lH_ volume h22
   (mO_ (uh.continuous.norm.pow 2).measurable).aemeasurable
   (mO_ ((uh.continuous.norm.pow 2).mul ul.continuous.norm).measurable).aemeasurable
 have h2 := lH_ volume h32_3
   (mO_ (uh.continuous.norm.pow 4).measurable).aemeasurable
   (mO_ (ul.continuous.norm.pow 2).measurable).aemeasurable
 simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at h1 h2
 have hi4 : Integrable (λ x:R3=> ‖uh x‖^4) volume := by
   simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
 have hi6h : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
   simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
 have hi6l : Integrable (λ x:R3=> ‖ul x‖^6) volume := by
   simpa [Real.rpow_ofNat] using z1_ ul (p := 6) (by norm_num)
 have hL : ENNReal.ofReal (∫ x:R3, ‖uh x‖^4 * ‖ul x‖) ≤
     ENNReal.ofReal ((∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) *
       (∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ) *
       (∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ)) := by
   have heqL : ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^4 * ‖ul x‖) =
       ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) * ENNReal.ofReal (‖uh x‖^2 * ‖ul x‖) :=
     lG_ λ x => by rw [← oM_ (qN_ _)]; congr 1; ring
   have hA : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) ^ (2:ℝ)) ^ (1/2:ℝ) =
       ENNReal.ofReal ((∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ)) := by
     rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
       oE_ hi4 (aF_ λ _ => by positivity)]
     congr 1; refine lG_ λ x => by
       rw [oP2_ (qN_ _) (by norm_num), r2_]; congr 1; ring
   have hB : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2 * ‖ul x‖) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal ((∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ) * (∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ)) := by
     have hsq : ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2 * ‖ul x‖) ^ (2:ℝ) =
         ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^4) * ENNReal.ofReal (‖ul x‖^2) :=
       lG_ λ x => by
         rw [oP2_ (by positivity) (by norm_num), r2_,
           <- oM_ (by positivity)]; congr 1; ring
     rw [hsq]
     refine (eP_ h2 (by norm_num)).trans_eq ?_
     have he1 : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^4) ^ (3/2:ℝ)) ^ (1 / (3/2:ℝ)) =
         ENNReal.ofReal ((∫ x:R3, ‖uh x‖^6) ^ (2/3:ℝ)) := by
       rw [show (1:ℝ) / (3/2:ℝ) = 2 / 3 by norm_num,
         <- oP2_ (iN_ λ _ => by positivity) (by norm_num),
         oE_ hi6h (aF_ λ _ => by positivity)]
       congr 1; refine lG_ λ x => by
         rw [oP2_ (by positivity) (by norm_num), <- rN_ _ 4,
           <- rM_ (nN_ _), show ((4:ℕ):ℝ) * (3/2:ℝ) = ((6:ℕ):ℝ) by norm_num, rN_]
     have he2 : (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^2) ^ (3:ℝ)) ^ (1/3:ℝ) =
         ENNReal.ofReal ((∫ x:R3, ‖ul x‖^6) ^ (1/3:ℝ)) := by
       rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
         oE_ hi6l (aF_ λ _ => by positivity)]
       congr 1; refine lG_ λ x => by
         rw [oP2_ (qN_ _) (by norm_num), <- rN_ _ 2,
           <- rM_ (nN_ _), show ((2:ℕ):ℝ) * 3 = ((6:ℕ):ℝ) by norm_num, rN_]
     rw [he1, he2, eM_ _ _ (by norm_num),
       oP2_ (by positivity) (by norm_num),
       oP2_ (by positivity) (by norm_num),
       <- rM_ (iN_ λ _ => by positivity), show (2/3:ℝ) * (1/2:ℝ) = 1 / 3 by norm_num,
       <- rM_ (iN_ λ _ => by positivity), show (1/3:ℝ) * (1/2:ℝ) = 1 / 6 by norm_num,
       <- oM_ (by positivity)]
   calc ENNReal.ofReal (∫ x:R3, _)
       ≤ ∫⁻ x:R3, ENNReal.ofReal _ := y8_ λ _ => by positivity
     _ = _ := heqL
     _ ≤ _ := h1
     _ ≤ _ := by
         rw [hA]; refine (mE_ le_rfl hB).trans_eq ?_
         rw [← oM_ (by positivity)]; congr 1; ring
 exact (oI_ (by positivity)).mp hL
lemma j5_ {U_inf : ℝ} (hU : 0 ≤ U_inf) (uh ul : SC_)
   (hUl_inf : ∀ x:R3, ‖ul x‖ ≤ U_inf) :
   (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
     ENNReal.ofReal (U_inf^2 * (∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ) *
       (∫ x:R3, ‖ul x‖^6) ^ (1/3:ℝ)) := by
 have h3_32 : (3:ℝ).HolderConjugate (3 / 2) := rH_.mpr ⟨by norm_num, by norm_num⟩
 have hi6h : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
   simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
 have hi6l : Integrable (λ x:R3=> ‖ul x‖^6) volume := by
   simpa [Real.rpow_ofNat] using z1_ ul (p := 6) (by norm_num)
 have hstep : ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ) ≤
     ENNReal.ofReal (U_inf^4) * ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) * ENNReal.ofReal (‖ul x‖^4) := by
   rw [← lC_ _ _ oT_]
   refine lM_ λ x => ?_
   rw [oP2_ (by positivity) (by norm_num), r2_,
     <- oM_ (qN_ _), <- oM_ (by positivity)]
   refine oL_ ?_
   have h4 : ‖ul x‖^4 ≤ U_inf^4 := pL_ (nN_ _) (hUl_inf x) 4
   calc (‖uh x‖ * ‖ul x‖^4)^2
       = ‖ul x‖^4 * (‖uh x‖^2 * ‖ul x‖^4) := by ring
     _ ≤ U_inf^4 * (‖uh x‖^2 * ‖ul x‖^4) := mR_ h4 (by positivity)
 have hho := lH_ volume h3_32
   (mO_ (uh.continuous.norm.pow 2).measurable).aemeasurable
   (mO_ (ul.continuous.norm.pow 4).measurable).aemeasurable
 simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hho
 have he1 : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) ^ (3:ℝ)) ^ (1/3:ℝ) =
     ENNReal.ofReal ((∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ)) := by
   rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
     oE_ hi6h (aF_ λ _ => by positivity)]
   congr 1; refine lG_ λ x => by
     rw [oP2_ (qN_ _) (by norm_num), <- rN_ _ 2,
       <- rM_ (nN_ _), show ((2:ℕ):ℝ) * 3 = ((6:ℕ):ℝ) by norm_num, rN_]
 have he2 : (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^4) ^ (3/2:ℝ)) ^ (1 / (3/2:ℝ)) =
     ENNReal.ofReal ((∫ x:R3, ‖ul x‖^6) ^ (2/3:ℝ)) := by
   rw [show (1:ℝ) / (3/2:ℝ) = 2 / 3 by norm_num,
     <- oP2_ (iN_ λ _ => by positivity) (by norm_num),
     oE_ hi6l (aF_ λ _ => by positivity)]
   congr 1; refine lG_ λ x => by
     rw [oP2_ (by positivity) (by norm_num), <- rN_ _ 4,
       <- rM_ (nN_ _), show ((4:ℕ):ℝ) * (3/2:ℝ) = ((6:ℕ):ℝ) by norm_num, rN_]
 rw [he1, he2] at hho
 refine (eP_ (hstep.trans (mE_ le_rfl hho)) (by norm_num)).trans_eq ?_
 rw [eM_ _ _ (by norm_num), eM_ _ _ (by norm_num),
   oP2_ (by positivity) (by norm_num),
   oP2_ (by positivity) (by norm_num),
   oP2_ (by positivity) (by norm_num),
   <- rN_ U_inf 4, <- rM_ hU, show ((4:ℕ):ℝ) * (1/2:ℝ) = ((2:ℕ):ℝ) by norm_num, rN_,
   <- rM_ (iN_ λ _ => by positivity), show (1/3:ℝ) * (1/2:ℝ) = 1 / 6 by norm_num,
   <- rM_ (iN_ λ _ => by positivity), show (2/3:ℝ) * (1/2:ℝ) = 1 / 3 by norm_num,
   <- oM_ (by positivity), <- oM_ (by positivity)]
 congr 1; ring
set_option maxHeartbeats 1200000 in
private lemma h0_ {J₀ J Rm δ E M ε η U_inf D_M : ℝ}
   {L_tail : ℕ} {ρ_seq : ℕ -> ℝ} {D_seq : ℕ -> ℝ}
   (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) (hδM : δ ≤ M⁻¹)
   (hE : 0 < E) (hM : 0 < M) (hRm_eq : Real.exp J * Rm = M⁻¹)
   (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
   (hU : 0 ≤ U_inf) (hDM_nn : 0 ≤ D_M)
   (hL_cov : M⁻¹ ≤ (2:ℝ) ^ L_tail * (Real.exp (J - J₀) * Rm))
   (hρ_eq : ∀ m < L_tail, ρ_seq m = min M⁻¹ ((2:ℝ) ^ (m + 1) * (Real.exp (J - J₀) * Rm)))
   (hD_nn : ∀ m < L_tail, 0 ≤ D_seq m)
   (u : SC_)
   (hUl_inf : ∀ x:R3, ‖(z9_ M hM u) x‖ ≤ U_inf)
   (hD_bd : ∀ m < L_tail, ∀ x:R3, ∫ y in Metric.closedBall x (ρ_seq m), ‖(z2_ M hM u) y‖^2 ≤ D_seq m)
   (hJ2 : 2 ≤ J) (hJ1 : 0 < J - 1)
   (hgrad_ul : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z9_ M hM u : C3_) x (e3 j)‖^2 ≤ η^2)
   (huh_L2_sq : ∫ x:R3, ‖(z2_ M hM u) x‖^2 ≤ η^2 * M ^ (-2:ℤ))
   (huh_L6_6 : ∫ x:R3, ‖(z2_ M hM u) x‖^6 ≤ 4096 * (3 * E)^3)
   (huh_L4_le : ∫ x:R3, ‖(z2_ M hM u) x‖^4 ≤ 64 * (3 * E) ^ (3/2:ℝ) * η * M⁻¹)
   (hamgm_UD : η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) ≤ (1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M))
   (hdivH_hardy : ∀ x:R3, ∫ y:R3, ‖(z2_ M hM u) y‖^2 * |w2_ J Rm δ (x - y)| ≤ 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) :
   let uh := z2_ M hM u
   let ul := z9_ M hM u
   let BI_t := ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ Real.exp (J - J₀) * Rm},
     (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2
   let T1 := -(2/3:ℝ) * ∫ x:R3, divH J Rm δ uh x * (‖u x‖^6 - ‖uh x‖^6)
   let T2a := ∫ x:R3, divH J Rm δ uh x * ((z0_ u : C3_) x * starRingEnd ℂ ((ul : C3_) x)).re
   |T1| + |T2a| ≤
     75 * ε * BI_t +
     819200 * (3 * E)^3 * ε * (J₀ / (J - 1)) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) +
     (12800 * (3 * E)^2 + 3200) * (ε⁻¹ * η^2 * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) := by
 intro uh ul BI_t T1 T2a
 have hpt_12 : ∀ x:R3, (2/3:ℝ) * |‖u x‖^6 - ‖uh x‖^6| ≤
     68 * ‖uh x‖^5 * ‖ul x‖ + 64 * ‖ul x‖^6 ∧
     |((z0_ u : C3_) x * starRingEnd ℂ ((ul : C3_) x)).re| ≤
     16 * ‖uh x‖^5 * ‖ul x‖ + 16 * ‖ul x‖^6 := λ x => by
   have hu_eq : (u : C3_) x = (uh : C3_) x + (ul : C3_) x := (p3_ hM u x).symm.trans (add_comm _ _)
   have hnu : ‖u x‖ ≤ ‖uh x‖ + ‖ul x‖ := by rw [hu_eq]; exact norm_add_le _ _
   have hdiff_n : |‖u x‖ - ‖uh x‖| ≤ ‖ul x‖ := by
     rw [hu_eq]; simpa [add_sub_cancel_left] using abs_norm_sub_norm_le ((uh : C3_) x + (ul : C3_) x) ((uh : C3_) x)
   have h5 : ‖u x‖^5 ≤ 16 * ‖uh x‖^5 + 16 * ‖ul x‖^5 := by
     have ha : 0 ≤ ‖uh x‖ := nN_ _
     have hb : 0 ≤ ‖ul x‖ := nN_ _
     have h1 : ‖u x‖^5 ≤ (‖uh x‖ + ‖ul x‖)^5 := pL_ (nN_ _) hnu 5
     have h2 : (‖uh x‖ + ‖ul x‖)^5 ≤ (2 * max ‖uh x‖ ‖ul x‖)^5 :=
       pL_ (by positivity) (by linarith [lML_ ‖uh x‖ ‖ul x‖, le_max_right ‖uh x‖ ‖ul x‖]) 5
     have h3 : (2 * max ‖uh x‖ ‖ul x‖)^5 ≤ 32 * (‖uh x‖^5 + ‖ul x‖^5) := by
       rw [mul_pow]; norm_num
       rcases le_total ‖uh x‖ ‖ul x‖ with h | h
       · rw [max_eq_right h]; nlinarith [pN_ ha 5]
       · rw [max_eq_left h]; nlinarith [pN_ hb 5]
     have hconv5 : (‖uh x‖ + ‖ul x‖)^5 ≤ 16 * (‖uh x‖^5 + ‖ul x‖^5) := by
       set a := ‖uh x‖; set b := ‖ul x‖
       have hsq : 0 ≤ (a - b)^2 * (15 * a^3 + 25 * a^2 * b + 25 * a * b^2 + 15 * b^3) := by positivity
       linarith
     linarith
   constructor
   · have hfac : ‖u x‖^6 - ‖uh x‖^6 =
         (‖u x‖ - ‖uh x‖) *
         (‖u x‖^5 + ‖u x‖^4 * ‖uh x‖ +
          ‖u x‖^3 * ‖uh x‖^2 + ‖u x‖^2 * ‖uh x‖^3 +
          ‖u x‖ * ‖uh x‖^4 + ‖uh x‖^5) := by ring
     have hsum5 : ‖u x‖^5 + ‖u x‖^4 * ‖uh x‖ +
         ‖u x‖^3 * ‖uh x‖^2 + ‖u x‖^2 * ‖uh x‖^3 +
         ‖u x‖ * ‖uh x‖^4 + ‖uh x‖^5 ≤
         6 * (‖u x‖^5 + ‖uh x‖^5) := by
       set a := ‖u x‖; set b := ‖uh x‖
       have ha' : 0 ≤ a := nN_ _
       have hb' : 0 ≤ b := nN_ _
       rcases le_total a b with h | h
       · have h1 : a^4 * b ≤ b^5 := (mR_ (pL_ ha' h 4) hb').trans_eq (by ring)
         have h2 : a^3 * b^2 ≤ b^5 := (mR_ (pL_ ha' h 3) (qN_ b)).trans_eq (by ring)
         have h3 : a^2 * b^3 ≤ b^5 := (mR_ (pL_ ha' h 2) (pN_ hb' 3)).trans_eq (by ring)
         have h4 : a * b^4 ≤ b^5 := (mR_ h (pN_ hb' 4)).trans_eq (by ring)
         have h5' : a^5 ≤ b^5 := pL_ ha' h 5
         linarith only [h1, h2, h3, h4, h5', pN_ ha' 5]
       · have h1 : a^4 * b ≤ a^5 := (mL_ h (pN_ ha' 4)).trans_eq (by ring)
         have h2 : a^3 * b^2 ≤ a^5 := (mL_ (pL_ hb' h 2) (pN_ ha' 3)).trans_eq (by ring)
         have h3 : a^2 * b^3 ≤ a^5 := (mL_ (pL_ hb' h 3) (qN_ a)).trans_eq (by ring)
         have h4 : a * b^4 ≤ a^5 := (mL_ (pL_ hb' h 4) ha').trans_eq (by ring)
         have h5' : b^5 ≤ a^5 := pL_ hb' h 5
         linarith only [h1, h2, h3, h4, h5', pN_ hb' 5]
     have hsum5_nn : 0 ≤ ‖u x‖^5 + ‖u x‖^4 * ‖uh x‖ +
         ‖u x‖^3 * ‖uh x‖^2 + ‖u x‖^2 * ‖uh x‖^3 +
         ‖u x‖ * ‖uh x‖^4 + ‖uh x‖^5 := by
       have ha' : 0 ≤ ‖u x‖ := nN_ _
       have hb' : 0 ≤ ‖uh x‖ := nN_ _
       positivity
     rw [hfac, aM_, aO_ hsum5_nn]
     have h6_bound : 6 * (‖u x‖^5 + ‖uh x‖^5) ≤
         102 * ‖uh x‖^5 + 96 * ‖ul x‖^5 := by linarith only [h5]
     have hmul := mD_ hdiff_n (hsum5.trans h6_bound) hsum5_nn (nN_ _)
     calc (2/3:ℝ) * (|‖u x‖ - ‖uh x‖| * _)
         ≤ (2/3:ℝ) * (‖ul x‖ * (102 * ‖uh x‖^5 + 96 * ‖ul x‖^5)) :=
           mL_ hmul (by norm_num)
       _ = 68 * ‖uh x‖^5 * ‖ul x‖ + 64 * ‖ul x‖^6 := by ring
   · refine (cA_ _).trans ?_
     rw [nM_, x2_, nM_, cR_, rQ_ (by positivity), cC_,
       show ‖u x‖^4 * ‖u x‖ = ‖u x‖^5 by ring]
     nlinarith [nN_ ((ul : C3_) x)]
 have hPieceA : ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
     ENNReal.ofReal (‖ul x‖^6) ≤ ENNReal.ofReal (32 * η^4 * M ^ (-3:ℤ) * U_inf^4) := by
   have hm_in : Measurable (λ p : R3 × R3 => ENNReal.ofReal (‖uh p.2‖^2 * |w2_ J Rm δ (p.1 - p.2)|) *
       ENNReal.ofReal (‖ul p.1‖^6)) :=
     (mO_ (((uh.continuous.norm.pow 2).comp continuous_snd).mul
       ((n7_ hJ2 hRm hδ).abs.comp (continuous_fst.sub continuous_snd))).measurable).mul
       (mO_ ((ul.continuous.norm.pow 6).comp continuous_fst).measurable)
   have hrew : ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
         ENNReal.ofReal (‖ul x‖^6) =
       ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2) *
         ∫⁻ x:R3, ENNReal.ofReal (|w2_ J Rm δ (x - y)| * ‖ul x‖^6) := by
     have h1 : ∀ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
           ENNReal.ofReal (‖ul x‖^6) =
         ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) *
           ENNReal.ofReal (‖ul x‖^6) := λ x => (lintegral_mul_const' _ _ oT_).symm
     simp_rw [h1]
     rw [lintegral_lintegral_swap hm_in.aemeasurable]
     refine lG_ λ y => ?_
     rw [← lC_ _ _ oT_]
     refine lG_ λ x => ?_
     rw [oM_ (qN_ _), oM_ (aN_ _), mul_assoc]
   rw [hrew]
   have hinner : ∀ y:R3, ∫⁻ x:R3, ENNReal.ofReal (|w2_ J Rm δ (x - y)| * ‖ul x‖^6) ≤
       ENNReal.ofReal (32 * η^2 * M⁻¹ * U_inf^4) := λ y => by
     have hpt_x : ∀ x:R3, |w2_ J Rm δ (x - y)| * ‖ul x‖^6 ≤
         (8 * M⁻¹ * U_inf^4) * (‖ul x‖^2 / rEps δ (x - y)^2) := λ x => by
       by_cases hle : ‖x - y‖ ≤ M⁻¹
       · have hr_le : rEps δ (x - y) ≤ 2 * M⁻¹ := by
           have hsq : rEps δ (x - y)^2 ≤ (2 * M⁻¹)^2 := by
             rw [g6_]
             have h1 : ‖x - y‖^2 ≤ (M⁻¹)^2 := pL_ (nN_ _) hle 2
             have h2 : δ^2 ≤ (M⁻¹)^2 := pL_ hδ.le hδM 2
             nlinarith
           nlinarith [y7_ hδ (x - y), show 0 < 2 * M⁻¹ by positivity]
         have h4 : ‖ul x‖^4 ≤ U_inf^4 := pL_ (nN_ _) (hUl_inf x) 4
         have hrp : 0 < rEps δ (x - y) := y7_ hδ (x - y)
         calc |w2_ J Rm δ (x - y)| * ‖ul x‖^6
             ≤ (4 / rEps δ (x - y)) * (U_inf^4 * ‖ul x‖^2) := by
               refine mD_ (l6_ hJ2 hRm hδ _) ?_ (by positivity) (by positivity)
               calc ‖ul x‖^6 = ‖ul x‖^4 * ‖ul x‖^2 := by ring
                 _ ≤ U_inf^4 * ‖ul x‖^2 := mR_ h4 (qN_ _)
           _ = 4 * rEps δ (x - y) * U_inf^4 * (‖ul x‖^2 / rEps δ (x - y)^2) := by field_simp [hrp.ne']
           _ ≤ 4 * (2 * M⁻¹) * U_inf^4 * (‖ul x‖^2 / rEps δ (x - y)^2) := by
               refine mR_ (mR_ (by linarith) (by positivity)) (by positivity)
           _ = _ := by ring
       · push Not at hle
         rw [s1_ hJ2 hRm hδ (by rw [hRm_eq]; exact hle.le), abs_zero, zero_mul]; positivity
     have hi_h : Integrable (λ x:R3=> ‖ul x‖^2 / rEps δ (x - y)^2) volume :=
       ((ul.memLp 2 volume).norm.integrable_sq.const_mul (1 / δ^2)).mono'
         ((ul.continuous.norm.pow 2).div (((x4_ hδ).continuous.comp (continuous_id.sub continuous_const)).pow 2)
           λ x => (pow_pos (y7_ hδ _) 2).ne').aestronglyMeasurable
         (aF_ λ x => by
           rw [rQ_ (by positivity), div_eq_inv_mul, one_div]
           exact mR_ (inv_anti₀ (sq_pos_of_pos hδ) (pL_ hδ.le (u2_ hδ.le _) 2)) (qN_ _))
     calc ∫⁻ x:R3, ENNReal.ofReal (|w2_ J Rm δ (x - y)| * ‖ul x‖^6)
         ≤ ∫⁻ x:R3, ENNReal.ofReal ((8 * M⁻¹ * U_inf^4) * (‖ul x‖^2 / rEps δ (x - y)^2)) :=
           lM_ λ x => oL_ (hpt_x x)
       _ = ENNReal.ofReal ((8 * M⁻¹ * U_inf^4) * ∫ x:R3, ‖ul x‖^2 / rEps δ (x - y)^2) := by
           rw [← oE_ (hi_h.const_mul _) (aF_ λ _ => by positivity), integral_const_mul]
       _ ≤ ENNReal.ofReal (32 * η^2 * M⁻¹ * U_inf^4) := by
           refine oL_ ?_
           have hh := (g1_ hδ y ul).trans (mL_ hgrad_ul (by norm_num))
           nlinarith [show 0 ≤ 8 * M⁻¹ * U_inf^4 by positivity]
   calc ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2) * ∫⁻ x:R3, ENNReal.ofReal (|w2_ J Rm δ (x - y)| * ‖ul x‖^6)
       ≤ ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2) * ENNReal.ofReal (32 * η^2 * M⁻¹ * U_inf^4) :=
         lM_ λ y => mE_ le_rfl (hinner y)
     _ = ENNReal.ofReal (∫ y:R3, ‖uh y‖^2) * ENNReal.ofReal (32 * η^2 * M⁻¹ * U_inf^4) := by
         rw [lintegral_mul_const' _ _ oT_,
           oE_ (uh.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
     _ ≤ ENNReal.ofReal (η^2 * M ^ (-2:ℤ)) * ENNReal.ofReal (32 * η^2 * M⁻¹ * U_inf^4) :=
         mE_ (oL_ huh_L2_sq) le_rfl
     _ = ENNReal.ofReal (32 * η^4 * M ^ (-3:ℤ) * U_inf^4) := by
         rw [← oM_ (by positivity)]; congr 1
         have hM3 : M ^ (-2:ℤ) * M⁻¹ = M ^ (-3:ℤ) := by
           rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl, show (-3:ℤ) = -((3:ℕ):ℤ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
           field_simp [hM.ne']
         calc η^2 * M ^ (-2:ℤ) * (32 * η^2 * M⁻¹ * U_inf^4)
             = 32 * η^4 * (M ^ (-2:ℤ) * M⁻¹) * U_inf^4 := by ring
           _ = _ := by rw [hM3]
 have hPieceB1 : ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
     ENNReal.ofReal ((1 / (2 * ε)) * ‖uh x‖^4 * ‖ul x‖^2) ≤
     ENNReal.ofReal (128 * (3 * E)^2 * (ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 + ε⁻¹ * η^2 * M * D_M)) := by
   have hi4 : Integrable (λ x:R3=> ‖uh x‖^4) volume := by
     simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
   have hpt_y : ∀ x:R3, ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
       ENNReal.ofReal (8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) := λ x => by
     have hi_y : Integrable (λ y:R3=> ‖uh y‖^2 * |w2_ J Rm δ (x - y)|) volume :=
       ((uh.memLp 2 volume).norm.integrable_sq.const_mul (4 / δ)).mono'
         ((uh.continuous.norm.pow 2).mul ((n7_ hJ2 hRm hδ).abs.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
         (aF_ λ y => by
           rw [rQ_ (by positivity), mul_comm]
           exact mR_ ((l6_ hJ2 hRm hδ _).trans (dL_ (by norm_num) hδ (u2_ hδ.le _))) (qN_ _))
     rw [← oE_ hi_y (aF_ λ _ => by positivity)]
     exact oL_ (hdivH_hardy x)
   calc ∫⁻ x:R3, _
       ≤ ∫⁻ x:R3, ENNReal.ofReal (8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) *
           ENNReal.ofReal ((1 / (2 * ε)) * U_inf^2 * ‖uh x‖^4) := by
         refine lM_ λ x => mE_ (hpt_y x) (oL_ ?_)
         have h2 : ‖ul x‖^2 ≤ U_inf^2 := pL_ (nN_ _) (hUl_inf x) 2
         calc (1 / (2 * ε)) * ‖uh x‖^4 * ‖ul x‖^2
             ≤ (1 / (2 * ε)) * ‖uh x‖^4 * U_inf^2 := mL_ h2 (by positivity)
           _ = _ := by ring
     _ = ENNReal.ofReal (8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) *
           ENNReal.ofReal ((1 / (2 * ε)) * U_inf^2 * ∫ x:R3, ‖uh x‖^4) := by
         rw [lC_ _ _ oT_,
           <- oE_ (hi4.const_mul _) (aF_ λ _ => by positivity), integral_const_mul]
     _ ≤ ENNReal.ofReal (128 * (3 * E)^2 * (ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 + ε⁻¹ * η^2 * M * D_M)) := by
         rw [← oM_ (by positivity)]
         refine oL_ ?_
         have hE2 : (3 * E) ^ (1/2:ℝ) * (3 * E) ^ (3/2:ℝ) = (3 * E)^2 := by
           rw [← rD_ (by positivity)]; norm_num
         calc 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ) * ((1 / (2 * ε)) * U_inf^2 * ∫ x:R3, ‖uh x‖^4)
             ≤ 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ) * ((1 / (2 * ε)) * U_inf^2 * (64 * (3 * E) ^ (3/2:ℝ) * η * M⁻¹)) :=
               mL_ (mL_ huh_L4_le (by positivity)) (by positivity)
           _ = 256 * ((3 * E) ^ (1/2:ℝ) * (3 * E) ^ (3/2:ℝ)) * ε⁻¹ * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by
               field_simp [hε.ne']; ring
           _ = 256 * (3 * E)^2 * ε⁻¹ * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by rw [hE2]
           _ ≤ 256 * (3 * E)^2 * ε⁻¹ * ((1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) :=
               mL_ hamgm_UD (by positivity)
           _ = _ := by ring
 have hPieceB2 : ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
     ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) ≤
     ENNReal.ofReal ((3 / 4:ℝ) * ε * BI_t +
       8192 * (3 * E)^3 * ε * (J₀ / (J - 1)) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m)) := by
   set R₀ : ℝ := Real.exp (J - J₀) * Rm
   have hR₀_pos : 0 < R₀ := by positivity
   have hsplit_y : ∀ x:R3, ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
       (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (2 * la J Rm (x - y) * ‖uh y‖^2)) +
       ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) := λ x => by
     have hS1_m : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} := sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
     have hS2_m : MeasurableSet {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹} :=
       (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
         (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const)
     have hcov : ∀ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
         Set.indicator {y : R3 | ‖x - y‖ ≤ R₀} (λ y => ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) y +
         Set.indicator {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹} (λ y => ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) y := λ y => by
       by_cases h1 : ‖x - y‖ ≤ R₀
       · rw [Set.indicator_of_mem (show y ∈ {y : R3 | ‖x - y‖ ≤ R₀} from h1)]; exact le_self_add
       · push Not at h1
         by_cases h2 : ‖x - y‖ ≤ M⁻¹
         · rw [Set.indicator_of_mem (show y ∈ {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹} from ⟨h1, h2⟩)]; exact le_add_self
         · push Not at h2
           rw [s1_ hJ2 hRm hδ (by rw [hRm_eq]; exact h2.le), abs_zero, mul_zero, ENNReal.ofReal_zero]; exact bot_le
     have hfm : Measurable (λ y:R3=> ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) :=
       mO_ ((uh.continuous.norm.pow 2).mul ((n7_ hJ2 hRm hδ).abs.comp (continuous_const.sub continuous_id))).measurable
     have hsp : ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
         (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) +
         (∫⁻ y in {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹}, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) := by
       calc ∫⁻ y:R3, _
           ≤ ∫⁻ y:R3, (Set.indicator {y : R3 | ‖x - y‖ ≤ R₀} _ y + Set.indicator {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹} _ y) :=
             lM_ hcov
         _ = _ := by rw [lintegral_add_left (hfm.indicator hS1_m), lintegral_indicator hS1_m, lintegral_indicator hS2_m]
     refine hsp.trans (aL_ ?_ ?_)
     ·
       have hae : ∀ᵐ y ∂(volume.restrict {y : R3 | ‖x - y‖ ≤ R₀}), y ∈ {y : R3 | ‖x - y‖ ≤ R₀} ∧ y ≠ x := by
         have h1 : ∀ᵐ y ∂(volume.restrict {y : R3 | ‖x - y‖ ≤ R₀}), y ∈ {y : R3 | ‖x - y‖ ≤ R₀} := ae_restrict_mem hS1_m
         have h2 : ∀ᵐ y ∂(volume.restrict {y : R3 | ‖x - y‖ ≤ R₀}), y ≠ x := by
           have hne : ∀ᵐ y : R3 ∂volume, y ≠ x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton x
           rw [ae_restrict_iff' hS1_m]; filter_upwards [hne] with y hy _; exact hy
         exact h1.and h2
       refine lintegral_mono_ae ?_
       filter_upwards [hae] with y ⟨hy1, hyx⟩
       refine oL_ ?_
       have hle2 := f9_ hJ₀ hJ hRm hδ (sub_ne_zero.mpr hyx.symm) hy1
       calc ‖uh y‖^2 * |w2_ J Rm δ (x - y)|
           ≤ ‖uh y‖^2 * (2 * la J Rm (x - y)) := mL_ hle2 (qN_ _)
         _ = 2 * la J Rm (x - y) * ‖uh y‖^2 := by ring
     ·
       let A : ℕ -> Set R3 := λ m => {y : R3 | (2:ℝ) ^ m * R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ ρ_seq m}
       have hsub_ann : {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹} ⊆ ⋃ m ∈ Finset.range L_tail, A m := by
         intro y ⟨hlo, hhi⟩
         have hex : ∃ m : ℕ, ‖x - y‖ ≤ (2:ℝ) ^ (m + 1) * R₀ := ⟨L_tail, by
           have : (2:ℝ) ^ L_tail * R₀ ≤ (2:ℝ) ^ (L_tail + 1) * R₀ := by
             rw [pow_succ]; nlinarith [show (0:ℝ) < (2:ℝ) ^ L_tail * R₀ by positivity]
           linarith⟩
         classical
         let m := Nat.find hex
         have hm_le : ‖x - y‖ ≤ (2:ℝ) ^ (m + 1) * R₀ := Nat.find_spec hex
         have hm_lt : m < L_tail := by
           by_contra hge; push Not at hge
           rcases eq_or_lt_of_le hge with h_eq | hgt
           · have h0 : L_tail = 0 ∨ 0 < L_tail := Nat.eq_zero_or_pos L_tail
             rcases h0 with hL0 | hLp
             · rw [hL0] at hL_cov; simp only [pow_zero, one_mul] at hL_cov; linarith
             · have hmin := Nat.find_min hex (show L_tail - 1 < m by rw [← h_eq]; exact Nat.sub_lt hLp Nat.one_pos)
               push Not at hmin
               have heq : L_tail - 1 + 1 = L_tail := Nat.sub_add_cancel hLp
               rw [heq] at hmin; linarith
           · have h0 : L_tail = 0 ∨ 0 < L_tail := Nat.eq_zero_or_pos L_tail
             rcases h0 with hL0 | hLp
             · rw [hL0] at hL_cov; simp only [pow_zero, one_mul] at hL_cov; linarith
             · have hmin := Nat.find_min hex (show L_tail - 1 < m by omega)
               push Not at hmin
               have heq : L_tail - 1 + 1 = L_tail := Nat.sub_add_cancel hLp
               rw [heq] at hmin; linarith
         have hm_lo : (2:ℝ) ^ m * R₀ < ‖x - y‖ := by
           rcases hm_eq : m with _ | k
           · simpa using hlo
           · have hmin := Nat.find_min hex (show k < Nat.find hex by change k < m; omega)
             push Not at hmin; exact hmin
         refine Set.mem_iUnion₂.mpr ⟨m, fI_.mpr hm_lt, hm_lo, ?_⟩
         rw [hρ_eq m hm_lt]; exact le_min hhi hm_le
       calc ∫⁻ y in {y : R3 | R₀ < ‖x - y‖ ∧ ‖x - y‖ ≤ M⁻¹}, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)
           ≤ ∫⁻ y in ⋃ m ∈ Finset.range L_tail, A m, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) :=
             lintegral_mono_set hsub_ann
         _ ≤ ∑ m ∈ Finset.range L_tail, ∫⁻ y in A m, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) :=
             m1_ _ _ _
         _ ≤ ∑ m ∈ Finset.range L_tail, ENNReal.ofReal ((4 * J₀ / (J - 1)) * ((2 / ρ_seq m) * D_seq m)) := by
             refine fL_ λ m hm => ?_
             have hm_lt : m < L_tail := fI_.mp hm
             have hρ_pos : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
             have hρ_le : ρ_seq m ≤ (2:ℝ) ^ (m + 1) * R₀ := by rw [hρ_eq m hm_lt]; exact min_le_right _ _
             have hA_m : MeasurableSet (A m) :=
               (measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
                 (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const)
             have hpt_m : ∀ y ∈ A m, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) ≤
                 ENNReal.ofReal ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) * ENNReal.ofReal (‖uh y‖^2) := λ y hy => by
               rw [← oM_ (by positivity)]
               refine oL_ ?_
               have hgeR₀ : R₀ ≤ ‖x - y‖ := by
                 have h1 : (1:ℝ) ≤ (2:ℝ) ^ m := one_le_pow₀ (by norm_num)
                 nlinarith [hy.1]
               have htail := f0_ hJ₀ hJ hRm hδ hgeR₀
               have h34 : (3 * J₀ + 1) / ((J - 1) * ‖x - y‖) ≤ (4 * J₀ / (J - 1)) * (2 / ρ_seq m) := by
                 have hnr_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hR₀_pos hgeR₀
                 have h2ρ : ρ_seq m ≤ 2 * ‖x - y‖ := by
                   have h2m : (2:ℝ) ^ (m + 1) * R₀ = 2 * ((2:ℝ) ^ m * R₀) := by rw [pow_succ]; ring
                   linarith [hy.1, hρ_le]
                 have hinv : 1 / ‖x - y‖ ≤ 2 / ρ_seq m := by
                   rw [div_le_div_iff₀ hnr_pos hρ_pos]; linarith
                 calc (3 * J₀ + 1) / ((J - 1) * ‖x - y‖)
                     = ((3 * J₀ + 1) / (J - 1)) * (1 / ‖x - y‖) := by rw [div_mul_div_comm, mul_one]
                   _ ≤ (4 * J₀ / (J - 1)) * (2 / ρ_seq m) :=
                       mD_ (dR_ (by linarith) hJ1.le) hinv (by positivity) (by positivity)
               calc ‖uh y‖^2 * |w2_ J Rm δ (x - y)|
                   ≤ ‖uh y‖^2 * ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) :=
                     mL_ (htail.trans h34) (qN_ _)
                 _ = _ := mul_comm _ _
             calc ∫⁻ y in A m, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)
                 ≤ ∫⁻ y in A m, ENNReal.ofReal ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) * ENNReal.ofReal (‖uh y‖^2) :=
                   setLIntegral_mono' hA_m hpt_m
               _ = ENNReal.ofReal ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) * ∫⁻ y in A m, ENNReal.ofReal (‖uh y‖^2) :=
                   lC_ _ _ oT_
               _ ≤ ENNReal.ofReal ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) * ∫⁻ y in Metric.closedBall x (ρ_seq m), ENNReal.ofReal (‖uh y‖^2) :=
                   mE_ le_rfl (lintegral_mono_set λ y hy => by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hy.2)
               _ ≤ ENNReal.ofReal ((4 * J₀ / (J - 1)) * (2 / ρ_seq m)) * ENNReal.ofReal (D_seq m) := by
                   rw [← oE_ (uh.memLp 2 volume).norm.integrable_sq.integrableOn (aF_ λ _ => qN_ _)]
                   exact mE_ le_rfl (oL_ (hD_bd m hm_lt x))
               _ = _ := by rw [← oM_ (by positivity)]; congr 1; ring
         _ = ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) := by
             rw [← ENNReal.ofReal_sum_of_nonneg (λ m hm => by
               have hm_lt := fI_.mp hm
               have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
               have := hD_nn m hm_lt; positivity), <- Finset.mul_sum]
   have hi6 : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
   have hBI_part : ∫⁻ x:R3, (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (2 * la J Rm (x - y) * ‖uh y‖^2)) *
       ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) ≤ ENNReal.ofReal ((3 / 4:ℝ) * ε * BI_t) := by
     have hBI_inner_int : ∀ x:R3, IntegrableOn (λ y:R3=> (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2)
         {y : R3 | ‖x - y‖ ≤ R₀} volume := λ x => by
       obtain ⟨C_u, hCu⟩ := uh.decay' 0 0
       have hCu_bd : ∀ y:R3, ‖uh y‖ ≤ max C_u 0 := λ y => by
         have h1 : ‖uh.toFun y‖ ≤ C_u := by simpa [norm_iteratedFDeriv_zero] using hCu y
         exact h1.trans (lML_ _ _)
       have hinv1 : IntegrableOn (λ y:R3=> 1 / ‖x - y‖) {y : R3 | ‖x - y‖ ≤ R₀} volume := by
         have h1_le : ∀ y ∈ {y : R3 | ‖x - y‖ ≤ R₀}, 1 / ‖x - y‖ ≤ 1 + (1 / ‖x - y‖)^2 := λ y _ => by
           nlinarith [qN_ (1 / ‖x - y‖ - 1)]
         have hlt : ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (1 / ‖x - y‖) < ⊤ := by
           have hball : {y : R3 | ‖x - y‖ ≤ R₀} = Metric.closedBall x R₀ := by
             ext y; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
           rw [hball]
           have hchg : ∫⁻ y in Metric.closedBall x R₀, ENNReal.ofReal (1 / ‖x - y‖) =
               ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖) := by
             have hmp : MeasurePreserving (λ y:R3=> x - y) volume volume := Measure.measurePreserving_sub_left volume x
             have hpre : Metric.closedBall x R₀ = (λ y:R3=> x - y) ⁻¹' Metric.closedBall (0:R3) R₀ := by
               ext y; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
             rw [hpre]
             exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
               (λ z:R3=> ENNReal.ofReal (1 / ‖z‖)) (Metric.closedBall (0:R3) R₀)
           rw [hchg]
           have hfat := w3_ hR₀_pos
           have hle1 : ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖) ≤
               volume (Metric.closedBall (0:R3) R₀) + ENNReal.ofReal (64 * R₀) := by
             calc ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖)
                 ≤ ∫⁻ z in Metric.closedBall (0:R3) R₀, ((1 : ℝ≥0∞) + ENNReal.ofReal ((1 / ‖z‖)^2)) := by
                   refine lM_ λ z => ?_
                   rw [← ENNReal.ofReal_one, <- oA_ zero_le_one (qN_ _)]
                   exact oL_ (by nlinarith [qN_ (1 / ‖z‖ - 1)])
               _ = volume (Metric.closedBall (0:R3) R₀) + ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal ((1 / ‖z‖)^2) := by
                   rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
               _ ≤ _ := aL_ le_rfl hfat
           exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, ENNReal.ofReal_lt_top⟩)
         exact ⟨(measurable_const.div (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable,
           (hasFiniteIntegral_iff_ofReal (aF_ λ _ => by positivity)).mpr hlt⟩
       have hla_m : Measurable (la J Rm) := n4_ hJ2 hRm
       have hdom : IntegrableOn (λ y:R3=> ((8 / 3:ℝ) * ‖uh x‖^6 * (max C_u 0)^2) * (1 / ‖x - y‖))
           {y : R3 | ‖x - y‖ ≤ R₀} volume := hinv1.const_mul _
       refine hdom.mono'
         ((((measurable_const.mul (hla_m.comp (continuous_const.sub continuous_id).measurable)).mul measurable_const).mul
           (uh.continuous.norm.pow 2).measurable).aestronglyMeasurable) ?_
       filter_upwards [ae_restrict_mem (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const)] with y hy
       have hnn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
       have har1 : ar J Rm ‖x - y‖ ≤ 1 := m5_ hJ2 hRm _
       have hla_le : la J Rm (x - y) ≤ 2 / ‖x - y‖ := by
         unfold la
         refine dR_ ?_ (nN_ _)
         have hsub_nn : 0 ≤ (if ‖x - y‖ ≤ Rm then (0:ℝ) else
             (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖x - y‖ / Rm)) *
               Real.smoothTransition (J - Real.log (‖x - y‖ / Rm))) := by
           split_ifs
           · exact le_rfl
           · exact mN_ (mN_ (inv_nonneg.mpr hJ1.le) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
         linarith
       rw [rQ_ (by positivity)]
       have hCy : ‖uh y‖^2 ≤ (max C_u 0)^2 := pL_ (nN_ _) (hCu_bd y) 2
       calc (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2
           ≤ (4/3:ℝ) * (2 / ‖x - y‖) * ‖uh x‖^6 * (max C_u 0)^2 := by
             refine mD_ (mR_ (mL_ hla_le (by norm_num)) (by positivity))
               hCy (qN_ _) (by positivity)
         _ = _ := by ring
     have hBI_outer_int : Integrable (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
         (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2) volume := by
       obtain ⟨C_u, hCu⟩ := uh.decay' 0 0
       have hCu_bd : ∀ y:R3, ‖uh y‖ ≤ max C_u 0 := λ y =>
         (show ‖uh.toFun y‖ ≤ C_u by simpa [norm_iteratedFDeriv_zero] using hCu y).trans (lML_ _ _)
       have hinv0 : IntegrableOn (λ z:R3=> 1 / ‖z‖) (Metric.closedBall (0:R3) R₀) volume := by
         have hlt : ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖) < ⊤ := by
           have hfat := w3_ hR₀_pos
           have hle1 : ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖) ≤
               volume (Metric.closedBall (0:R3) R₀) + ENNReal.ofReal (64 * R₀) := by
             calc ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal (1 / ‖z‖)
                 ≤ ∫⁻ z in Metric.closedBall (0:R3) R₀, ((1 : ℝ≥0∞) + ENNReal.ofReal ((1 / ‖z‖)^2)) := by
                   refine lM_ λ z => ?_
                   rw [← ENNReal.ofReal_one, <- oA_ zero_le_one (qN_ _)]
                   exact oL_ (by nlinarith [qN_ (1 / ‖z‖ - 1)])
               _ = volume (Metric.closedBall (0:R3) R₀) + ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal ((1 / ‖z‖)^2) := by
                   rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
               _ ≤ _ := aL_ le_rfl hfat
           exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, ENNReal.ofReal_lt_top⟩)
         exact ⟨(measurable_const.div continuous_norm.measurable).aestronglyMeasurable,
           (hasFiniteIntegral_iff_ofReal (aF_ λ _ => by positivity)).mpr hlt⟩
       have hla_m : Measurable (la J Rm) := n4_ hJ2 hRm
       have hmeas_out : StronglyMeasurable (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
           (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2) := by
         have heq : (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
             (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2) =
             λ x:R3=> ∫ y:R3, Set.indicator {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀}
               (λ p : R3 × R3 => (4/3:ℝ) * la J Rm (p.1 - p.2) * ‖uh p.1‖^6 * ‖uh p.2‖^2) (x, y) := by
           ext x
           have hS1 : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} :=
             sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
           rw [← integral_indicator hS1]
           refine iG_ (aF_ λ y => ?_)
           dsimp only
           by_cases h : ‖x - y‖ ≤ R₀
           · rw [Set.indicator_of_mem (show y ∈ {y : R3 | ‖x - y‖ ≤ R₀} from h), Set.indicator_of_mem (show (x, y) ∈ {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀} from h)]
           · rw [Set.indicator_of_notMem (show y ∉ {y : R3 | ‖x - y‖ ≤ R₀} from h), Set.indicator_of_notMem (show (x, y) ∉ {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀} from h)]
         rw [heq]
         have hsm : StronglyMeasurable (Set.indicator {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀}
             (λ p : R3 × R3 => (4/3:ℝ) * la J Rm (p.1 - p.2) * ‖uh p.1‖^6 * ‖uh p.2‖^2)) :=
           (((measurable_const.mul (hla_m.comp (continuous_fst.sub continuous_snd).measurable)).mul
             ((uh.continuous.norm.pow 6).comp continuous_fst).measurable).mul
             ((uh.continuous.norm.pow 2).comp continuous_snd).measurable).indicator
             (sP_ (continuous_fst.sub continuous_snd).norm.measurable measurable_const) |>.stronglyMeasurable
         exact hsm.integral_prod_right'
       set I0 := ∫ z in Metric.closedBall (0:R3) R₀, 1 / ‖z‖
       refine (hi6.const_mul ((8 / 3:ℝ) * (max C_u 0)^2 * I0)).mono' hmeas_out.aestronglyMeasurable
         (aF_ λ x => ?_)
       have hnn_int : 0 ≤ ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
           (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2 :=
         sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
           have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
           positivity
       rw [rQ_ hnn_int]
       have hinvx : IntegrableOn (λ y:R3=> 1 / ‖x - y‖) {y : R3 | ‖x - y‖ ≤ R₀} volume ∧
           ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, 1 / ‖x - y‖ = I0 := by
         have hmp : MeasurePreserving (λ y:R3=> x - y) volume volume := Measure.measurePreserving_sub_left volume x
         have hpre : {y : R3 | ‖x - y‖ ≤ R₀} = (λ y:R3=> x - y) ⁻¹' Metric.closedBall (0:R3) R₀ := by
           ext y; simp [Metric.mem_closedBall, dist_zero_right]
         rw [hpre]
         constructor
         · exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hinv0
         · exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding (λ z => 1 / ‖z‖) (Metric.closedBall (0:R3) R₀)
       have hbd_y := setIntegral_mono_on (hBI_inner_int x) (hinvx.1.const_mul ((8 / 3:ℝ) * (max C_u 0)^2 * ‖uh x‖^6))
         (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
           have har1 : ar J Rm ‖x - y‖ ≤ 1 := m5_ hJ2 hRm _
           have hla_le : la J Rm (x - y) ≤ 2 / ‖x - y‖ := by
             unfold la; refine dR_ ?_ (nN_ _)
             have hsub_nn : 0 ≤ (if ‖x - y‖ ≤ Rm then (0:ℝ) else
                 (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖x - y‖ / Rm)) *
                   Real.smoothTransition (J - Real.log (‖x - y‖ / Rm))) := by
               split_ifs; · exact le_rfl
               · exact mN_ (mN_ (inv_nonneg.mpr hJ1.le) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
             linarith
           have hCy : ‖uh y‖^2 ≤ (max C_u 0)^2 := pL_ (nN_ _) (hCu_bd y) 2
           calc (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2
               ≤ (4/3:ℝ) * (2 / ‖x - y‖) * ‖uh x‖^6 * (max C_u 0)^2 := by
                 refine mD_ (mR_ (mL_ hla_le (by norm_num)) (by positivity))
                   hCy (qN_ _) (by positivity)
             _ = _ := by ring
       refine hbd_y.trans_eq ?_
       rw [integral_const_mul, hinvx.2]; ring
     have hinner_eq : ∀ x:R3, (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (2 * la J Rm (x - y) * ‖uh y‖^2)) *
         ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) =
         ENNReal.ofReal ((3 / 4:ℝ) * ε * ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
           (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2) := λ x => by
       have hS1 : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} :=
         sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
       rw [← integral_const_mul, oE_ ((hBI_inner_int x).const_mul _)]
       · rw [← lintegral_mul_const' _ _ oT_]
         refine setLIntegral_congr_fun hS1 λ y hy => ?_
         have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
         rw [← oM_ (by positivity)]; congr 1; ring
       · exact Eventually.mono (ae_restrict_mem hS1) λ y hy => by
           have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
           positivity
     simp_rw [hinner_eq]
     rw [← oE_ (hBI_outer_int.const_mul _), integral_const_mul]
     refine aF_ λ x => mN_ (by positivity)
       (sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
         have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
         positivity)
   have hB2_split : ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
       ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) ≤
       (∫⁻ x:R3, (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (2 * la J Rm (x - y) * ‖uh y‖^2)) *
         ENNReal.ofReal ((ε / 2) * ‖uh x‖^6)) +
       ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) *
         ∫⁻ x:R3, ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) := by
     have hm_b2 : Measurable (λ x:R3=> ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) *
         ENNReal.ofReal ((ε / 2) * ‖uh x‖^6)) :=
       measurable_const.mul (mO_ (continuous_const.mul (uh.continuous.norm.pow 6)).measurable)
     calc ∫⁻ x:R3, _
         ≤ ∫⁻ x:R3, ((∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (2 * la J Rm (x - y) * ‖uh y‖^2)) *
             ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) +
           ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) *
             ENNReal.ofReal ((ε / 2) * ‖uh x‖^6)) := by
           refine lM_ λ x => ?_
           rw [← add_mul]; exact mE_ (hsplit_y x) le_rfl
       _ = _ := by rw [lintegral_add_right _ hm_b2, lC_ _ _ oT_]
   have htail_x : ENNReal.ofReal ((4 * J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) *
       ∫⁻ x:R3, ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) ≤
       ENNReal.ofReal (8192 * (3 * E)^3 * ε * (J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) := by
     rw [← oE_ (hi6.const_mul _) (aF_ λ _ => by positivity),
       integral_const_mul, <- oM_ (by
         have hS_nn : 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m := fS_ λ m hm => by
           have hm_lt := fI_.mp hm
           have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
           have := hD_nn m hm_lt; positivity
         positivity)]
     refine oL_ ?_
     have hS_nn : 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m := fS_ λ m hm => by
       have hm_lt := fI_.mp hm
       have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
       have := hD_nn m hm_lt; positivity
     calc (4 * J₀ / (J - 1)) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) * ((ε / 2) * ∫ x:R3, ‖uh x‖^6)
         ≤ (4 * J₀ / (J - 1)) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) * ((ε / 2) * (4096 * (3 * E)^3)) :=
           mL_ (mL_ huh_L6_6 (by positivity)) (by positivity)
       _ = _ := by ring
   have hBI_nn : 0 ≤ BI_t := iN_ λ x =>
     sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
       have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
       positivity
   have hS_nn : 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m := fS_ λ m hm => by
     have hm_lt := fI_.mp hm
     have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
     have := hD_nn m hm_lt; positivity
   refine (hB2_split.trans (aL_ hBI_part htail_x)).trans_eq ?_
   rw [← oA_ (by positivity) (by positivity)]
 have hL12 : ENNReal.ofReal (|T1| + |T2a|) ≤
     ENNReal.ofReal (75 * ε * BI_t +
       819200 * (3 * E)^3 * ε * (J₀ / (J - 1)) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) +
       (12800 * (3 * E)^2 + 3200) * (ε⁻¹ * η^2 * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4)) := by
   have hdiv_le : ∀ x:R3, ENNReal.ofReal |divH J Rm δ uh x| ≤
       ∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|) := λ x => by
     unfold divH
     refine (z6_ _).trans (lM_ λ y => ?_)
     rw [aM_, aO_ (qN_ _)]
   have hT1_e : ENNReal.ofReal |T1| ≤ ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
       ENNReal.ofReal (68 * ‖uh x‖^5 * ‖ul x‖ + 64 * ‖ul x‖^6) := by
     dsimp only [T1]
     rw [aM_, abs_neg, aO_ (by norm_num : (0:ℝ) ≤ 2 / 3), oM_ (by norm_num)]
     refine (mE_ le_rfl (z6_ _)).trans ?_
     rw [← lC_ _ _ oT_]
     refine lM_ λ x => ?_
     rw [aM_, <- oM_ (by norm_num : (0:ℝ) ≤ 2 / 3),
       show (2/3:ℝ) * (|divH J Rm δ uh x| * |‖u x‖^6 - ‖uh x‖^6|) =
         |divH J Rm δ uh x| * ((2/3:ℝ) * |‖u x‖^6 - ‖uh x‖^6|) by ring,
       oM_ (aN_ _)]
     exact mE_ (hdiv_le x) (oL_ (hpt_12 x).1)
   have hT2a_e : ENNReal.ofReal |T2a| ≤ ∫⁻ x:R3, (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
       ENNReal.ofReal (16 * ‖uh x‖^5 * ‖ul x‖ + 16 * ‖ul x‖^6) := by
     dsimp only [T2a]
     refine (z6_ _).trans (lM_ λ x => ?_)
     rw [aM_, oM_ (aN_ _)]
     exact mE_ (hdiv_le x) (oL_ (hpt_12 x).2)
   have hm_A : Measurable (λ x:R3=> (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
       ENNReal.ofReal (‖ul x‖^6)) :=
     ((mO_ (((uh.continuous.norm.pow 2).comp continuous_snd).mul
       ((n7_ hJ2 hRm hδ).abs.comp (continuous_fst.sub continuous_snd))).measurable).lintegral_prod_right').mul
       (mO_ (ul.continuous.norm.pow 6).measurable)
   have hm_B1 : Measurable (λ x:R3=> (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
       ENNReal.ofReal ((1 / (2 * ε)) * ‖uh x‖^4 * ‖ul x‖^2)) :=
     ((mO_ (((uh.continuous.norm.pow 2).comp continuous_snd).mul
       ((n7_ hJ2 hRm hδ).abs.comp (continuous_fst.sub continuous_snd))).measurable).lintegral_prod_right').mul
       (mO_ ((continuous_const.mul (uh.continuous.norm.pow 4)).mul (ul.continuous.norm.pow 2)).measurable)
   have hcomb_pt : ∀ x:R3,
       (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
         ENNReal.ofReal (68 * ‖uh x‖^5 * ‖ul x‖ + 64 * ‖ul x‖^6) +
       (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
         ENNReal.ofReal (16 * ‖uh x‖^5 * ‖ul x‖ + 16 * ‖ul x‖^6) ≤
       ENNReal.ofReal 100 * ((∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
           ENNReal.ofReal ((ε / 2) * ‖uh x‖^6) +
         (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
           ENNReal.ofReal ((1 / (2 * ε)) * ‖uh x‖^4 * ‖ul x‖^2) +
         (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
           ENNReal.ofReal (‖ul x‖^6)) := λ x => by
     rw [← mul_add, <- mul_add, <- mul_add, mul_left_comm (ENNReal.ofReal 100)]
     refine mE_ le_rfl ?_
     rw [← oA_ (by positivity) (by positivity), <- oA_ (by positivity) (by positivity),
       <- oA_ (by positivity) (by positivity), <- oM_ (by norm_num : (0:ℝ) ≤ 100)]
     refine oL_ ?_
     have hamgm_x : ‖uh x‖^5 * ‖ul x‖ ≤
         (ε / 2) * ‖uh x‖^6 + (1 / (2 * ε)) * ‖uh x‖^4 * ‖ul x‖^2 := by
       have hsq : 0 ≤ (ε * ‖uh x‖^3 - ‖uh x‖^2 * ‖ul x‖)^2 := qN_ _
       have h1 : 2 * ε * (‖uh x‖^5 * ‖ul x‖) ≤
           ε^2 * ‖uh x‖^6 + ‖uh x‖^4 * ‖ul x‖^2 := by nlinarith
       have h2ε : 0 < 2 * ε := by positivity
       calc ‖uh x‖^5 * ‖ul x‖
           = (2 * ε * (‖uh x‖^5 * ‖ul x‖)) / (2 * ε) := by field_simp [hε.ne']
         _ ≤ (ε^2 * ‖uh x‖^6 + ‖uh x‖^4 * ‖ul x‖^2) / (2 * ε) :=
             dR_ h1 h2ε.le
         _ = _ := by field_simp [hε.ne']
     nlinarith [pN_ (nN_ ((uh : C3_) x)) 5, nN_ ((ul : C3_) x),
       pN_ (nN_ ((ul : C3_) x)) 6]
   have hBI_nn : 0 ≤ BI_t := iN_ λ x =>
     sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
       have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
       positivity
   have hS_nn : 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m := fS_ λ m hm => by
     have hm_lt := fI_.mp hm
     have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
     have := hD_nn m hm_lt; positivity
   have hsum_step : ENNReal.ofReal (|T1| + |T2a|) ≤
       ENNReal.ofReal 100 * (ENNReal.ofReal ((3 / 4:ℝ) * ε * BI_t +
         8192 * (3 * E)^3 * ε * (J₀ / (J - 1)) * ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) +
         ENNReal.ofReal (128 * (3 * E)^2 * (ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 + ε⁻¹ * η^2 * M * D_M)) +
         ENNReal.ofReal (32 * η^4 * M ^ (-3:ℤ) * U_inf^4)) := by
     rw [oA_ (aN_ _) (aN_ _)]
     refine (aL_ hT1_e hT2a_e).trans ?_
     have hm_1 : Measurable (λ x:R3=> (∫⁻ y:R3, ENNReal.ofReal (‖uh y‖^2 * |w2_ J Rm δ (x - y)|)) *
         ENNReal.ofReal (68 * ‖uh x‖^5 * ‖ul x‖ + 64 * ‖ul x‖^6)) :=
       ((mO_ (((uh.continuous.norm.pow 2).comp continuous_snd).mul
         ((n7_ hJ2 hRm hδ).abs.comp (continuous_fst.sub continuous_snd))).measurable).lintegral_prod_right').mul
         (mO_ (((continuous_const.mul (uh.continuous.norm.pow 5)).mul ul.continuous.norm).add
           (continuous_const.mul (ul.continuous.norm.pow 6))).measurable)
     rw [← lintegral_add_left hm_1]
     refine (lM_ hcomb_pt).trans ?_
     rw [lC_ _ _ oT_, lintegral_add_right _ hm_A, lintegral_add_right _ hm_B1]
     exact mE_ le_rfl (aL_ (aL_ hPieceB2 hPieceB1) hPieceA)
   refine hsum_step.trans ?_
   rw [← oA_ (by positivity) (by positivity), <- oA_ (by positivity) (by positivity),
     <- oM_ (by norm_num : (0:ℝ) ≤ 100)]
   refine oL_ ?_
   have hη4 : η^4 ≤ 1 := by
     have h1 : η^4 ≤ 1^4 := pL_ hη.le hη1 4
     simpa using h1
   have h1ε : (1:ℝ) ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
   have hA_le : 32 * η^4 * M ^ (-3:ℤ) * U_inf^4 ≤ 32 * (ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) := by
     have h1 : η^4 ≤ ε⁻¹ := hη4.trans h1ε
     have : 0 ≤ 32 * (M ^ (-3:ℤ) * U_inf^4) := by positivity
     nlinarith
   have hpos_MD : 0 ≤ ε⁻¹ * η^2 * M * D_M := by positivity
   linarith only [hA_le, hpos_MD]
 have hBI_nn : 0 ≤ BI_t := iN_ λ x =>
   sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
     have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
     positivity
 have hS_nn : 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m := fS_ λ m hm => by
   have hm_lt := fI_.mp hm
   have hρp : 0 < ρ_seq m := by rw [hρ_eq m hm_lt]; exact lt_min (by positivity) (by positivity)
   have := hD_nn m hm_lt; positivity
 exact (oI_ (by positivity)).mp hL12
set_option maxHeartbeats 800000 in
private lemma f3_ {J Rm δ E M η U_inf D_M : ℝ}
   (hRm : 0 < Rm) (hδ : 0 < δ) (hE : 0 < E) (hM : 0 < M)
   (hη : 0 < η) (hη1 : η ≤ 1) (hU : 0 ≤ U_inf) (hDM_nn : 0 ≤ D_M)
   (u : SC_)
   (hUl_inf : ∀ x:R3, ‖(z9_ M hM u) x‖ ≤ U_inf)
   (hJ2 : 2 ≤ J)
   (hgrad_ul : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z9_ M hM u : C3_) x (e3 j)‖^2 ≤ η^2)
   (huh_L6 : (∫ x:R3, ‖(z2_ M hM u) x‖^6) ^ (1/6:ℝ) ≤ 4 * (3 * E) ^ (1/2:ℝ))
   (hul_L6_3 : (∫ x:R3, ‖(z9_ M hM u) x‖^6) ^ (1/2:ℝ) ≤ 64 * η^3)
   (hamgm_UD : η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) ≤ (1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M))
   (hH_DM : ∀ k:Fin 3, ∀ x:R3, |z7_ J Rm δ (z2_ M hM u) k x| ≤ D_M)
   (hH_L2_DM : ∀ k:Fin 3, ∀ x:R3, |z7_ J Rm δ (z2_ M hM u) k x| ≤ η * M⁻¹ * D_M ^ (1/2:ℝ)) :
   let uh := z2_ M hM u
   let ul := z9_ M hM u
   let T2b := 2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re
   |T2b| ≤
     196608 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (η * M * D_M) +
     3072 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := by
 intro uh ul T2b
 have hpt_u5 : ∀ x:R3, ‖(z0_ u) x‖ ≤
     16 * ‖uh x‖^5 + 16 * ‖ul x‖^5 := λ x => by
   rw [x2_, nM_, cR_, rQ_ (by positivity)]
   have hu_eq : (u : C3_) x = (uh : C3_) x + (ul : C3_) x := (p3_ hM u x).symm.trans (add_comm _ _)
   have hnu : ‖u x‖ ≤ ‖uh x‖ + ‖ul x‖ := by rw [hu_eq]; exact norm_add_le _ _
   have h5 : ‖u x‖^5 ≤ (‖uh x‖ + ‖ul x‖)^5 := pL_ (nN_ _) hnu 5
   set a := ‖uh x‖; set b := ‖ul x‖
   have hsq : 0 ≤ (a - b)^2 * (15 * a^3 + 25 * a^2 * b + 25 * a * b^2 + 15 * b^3) := by positivity
   calc ‖u x‖^4 * ‖u x‖ = ‖u x‖^5 := by ring
     _ ≤ _ := by linarith
 have hk_bd : ∀ k:Fin 3,
     |∫ x:R3, z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re| ≤
     32768 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (η * M * D_M) +
     512 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := λ k => by
   have hgrad_ulk : (∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 k)‖^2) ^ (1/2:ℝ) ≤ η := by
     have h1 : ∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 k)‖^2 ≤ η^2 :=
       (Finset.single_le_sum (f := λ j:Fin 3=> ∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 j)‖^2)
         (λ _ _ => iN_ λ _ => qN_ _) (mU_ k)).trans hgrad_ul
     have h2 := rL_ (iN_ λ _ => qN_ _) h1 (by norm_num : (0:ℝ) ≤ 1 / 2)
     rwa [← rN_ η 2, <- rM_ hη.le, show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at h2
   have hpart1 : ∫⁻ x:R3, ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖)) ≤
       ENNReal.ofReal (32768 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (η * M * D_M)) := by
     have h65_6 : (6 / 5:ℝ).HolderConjugate 6 := rH_.mpr ⟨by norm_num, by norm_num⟩
     have hho := lH_ volume h65_6
       (mO_ (uh.continuous.norm.pow 5).measurable).aemeasurable
       (mO_ (schwartzPdc k ul).continuous.norm.measurable).aemeasurable
     simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hho
     have hi6h : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
     have hi6d : Integrable (λ x:R3=> ‖(schwartzPdc k ul) x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ (schwartzPdc k ul) (p := 6) (by norm_num)
     have hA : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^5) ^ (6 / 5:ℝ)) ^ (1 / (6 / 5:ℝ)) ≤
         ENNReal.ofReal (1024 * (3 * E) ^ (5/2:ℝ)) := by
       rw [show (1:ℝ) / (6 / 5:ℝ) = 5 / 6 by norm_num,
         show (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^5) ^ (6 / 5:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖uh x‖^6) by
           rw [oE_ hi6h (aF_ λ _ => by positivity)]
           exact lG_ λ x => by
             rw [oP2_ (by positivity) (by norm_num), <- rN_ _ 5,
               <- rM_ (nN_ _), show ((5:ℕ):ℝ) * (6 / 5:ℝ) = ((6:ℕ):ℝ) by norm_num, rN_],
         oP2_ (iN_ λ _ => by positivity) (by norm_num)]
       refine oL_ ?_
       have h5 := pL_ (rP_ (iN_ λ _ => by positivity) _) huh_L6 5
       rw [← rN_ ((∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ)) 5,
         <- rM_ (iN_ λ _ => by positivity), show (1/6:ℝ) * ((5:ℕ):ℝ) = 5 / 6 by norm_num,
         mul_pow, <- rN_ ((3 * E) ^ (1/2:ℝ)) 5, <- rM_ (by positivity),
         show (1/2:ℝ) * ((5:ℕ):ℝ) = 5 / 2 by norm_num] at h5
       linarith
     have hB : (∫⁻ x:R3, ENNReal.ofReal ‖(schwartzPdc k ul) x‖ ^ (6:ℝ)) ^ (1/6:ℝ) ≤
         ENNReal.ofReal (2 * t5_ (3 / 2) * M * η) := by
       rw [show (∫⁻ x:R3, ENNReal.ofReal ‖(schwartzPdc k ul) x‖ ^ (6:ℝ)) =
           ENNReal.ofReal (∫ x:R3, ‖(schwartzPdc k ul) x‖^6) by
           rw [oE_ hi6d (aF_ λ _ => by positivity)]
           exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), Real.rpow_ofNat],
         oP2_ (iN_ λ _ => by positivity) (by norm_num)]
       refine oL_ ?_
       have hb := q0_ hM k u
       have hCnn := x6_ (3 / 2)
       exact hb.trans (mL_ hgrad_ulk (by positivity))
     calc ∫⁻ x:R3, ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖))
         ≤ ∫⁻ x:R3, ENNReal.ofReal (16 * D_M) * (ENNReal.ofReal (‖uh x‖^5) * ENNReal.ofReal ‖(schwartzPdc k ul) x‖) := by
           refine lM_ λ x => ?_
           rw [← oM_ (by positivity), <- oM_ (by positivity)]
           refine oL_ ?_
           change |z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖) ≤ _
           have hH := hH_DM k x
           calc |z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖)
               ≤ D_M * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖) :=
                 mR_ hH (by positivity)
             _ = _ := by rw [z3_]; ring
       _ = ENNReal.ofReal (16 * D_M) * ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^5) * ENNReal.ofReal ‖(schwartzPdc k ul) x‖ :=
           lC_ _ _ oT_
       _ ≤ ENNReal.ofReal (16 * D_M) * (ENNReal.ofReal (1024 * (3 * E) ^ (5/2:ℝ)) * ENNReal.ofReal (2 * t5_ (3 / 2) * M * η)) :=
           mE_ le_rfl (hho.trans (mE_ hA hB))
       _ = _ := by
           have hCnn := x6_ (3 / 2)
           rw [← oM_ (by positivity), <- oM_ (by positivity)]; congr 1; ring
   have hpart2 : ∫⁻ x:R3, ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖ul x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖)) ≤
       ENNReal.ofReal (512 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
     have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
     have hcs := lH_ volume h22
       (mO_ (ul.continuous.norm.pow 3).measurable).aemeasurable
       (mO_ (schwartzPdc k ul).continuous.norm.measurable).aemeasurable
     simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hcs
     have hi6l : Integrable (λ x:R3=> ‖ul x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ ul (p := 6) (by norm_num)
     have hA : (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^3) ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal (64 * η^3) := by
       rw [show (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^3) ^ (2:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖ul x‖^6) by
           rw [oE_ hi6l (aF_ λ _ => by positivity)]
           exact lG_ λ x => by rw [oP2_ (by positivity) (by norm_num), r2_]; congr 1; ring,
         oP2_ (iN_ λ _ => by positivity) (by norm_num)]
       exact oL_ hul_L6_3
     have hB : (∫⁻ x:R3, ENNReal.ofReal ‖(schwartzPdc k ul) x‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal η := by
       rw [show (∫⁻ x:R3, ENNReal.ofReal ‖(schwartzPdc k ul) x‖ ^ (2:ℝ)) =
           ENNReal.ofReal (∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 k)‖^2) by
           rw [oE_ (by simpa only [z3_] using ((schwartzPdc k ul).memLp 2 volume).norm.integrable_sq) (aF_ λ _ => qN_ _)]
           exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), r2_, z3_],
         oP2_ (iN_ λ _ => qN_ _) (by norm_num)]
       exact oL_ hgrad_ulk
     calc ∫⁻ x:R3, ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖ul x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖))
         ≤ ∫⁻ x:R3, ENNReal.ofReal (16 * η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) *
             (ENNReal.ofReal (‖ul x‖^3) * ENNReal.ofReal ‖(schwartzPdc k ul) x‖) := by
           refine lM_ λ x => ?_
           rw [← oM_ (by positivity), <- oM_ (by positivity)]
           refine oL_ ?_
           change |z7_ J Rm δ uh k x| * (16 * ‖ul x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖) ≤ _
           have hH := hH_L2_DM k x
           have h2 : ‖ul x‖^2 ≤ U_inf^2 := pL_ (nN_ _) (hUl_inf x) 2
           calc |z7_ J Rm δ uh k x| * (16 * ‖ul x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖)
               ≤ (η * M⁻¹ * D_M ^ (1/2:ℝ)) * (16 * (U_inf^2 * ‖ul x‖^3) * ‖fderiv ℝ (ul : C3_) x (e3 k)‖) := by
                 refine mD_ hH (mR_ (mL_ ?_ (by norm_num)) (nN_ _)) (by positivity) (by positivity)
                 calc ‖ul x‖^5 = ‖ul x‖^2 * ‖ul x‖^3 := by ring
                   _ ≤ U_inf^2 * ‖ul x‖^3 := mR_ h2 (by positivity)
             _ = _ := by rw [z3_]; ring
       _ = ENNReal.ofReal (16 * η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) *
             ∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^3) * ENNReal.ofReal ‖(schwartzPdc k ul) x‖ :=
           lC_ _ _ oT_
       _ ≤ ENNReal.ofReal (16 * η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) * (ENNReal.ofReal (64 * η^3) * ENNReal.ofReal η) :=
           mE_ le_rfl (hcs.trans (mE_ hA hB))
       _ ≤ ENNReal.ofReal (512 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
           rw [← oM_ (by positivity), <- oM_ (by positivity)]
           refine oL_ ?_
           have hη4 : η^4 ≤ 1 := by simpa using pL_ hη.le hη1 4
           calc 16 * η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) * (64 * η^3 * η)
               = 1024 * η^4 * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by ring
             _ ≤ 1024 * 1 * ((1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
                 refine mD_ (by linarith) hamgm_UD (by positivity) (by positivity)
             _ = _ := by ring
   have hL : ENNReal.ofReal |∫ x:R3, z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re| ≤
       ENNReal.ofReal (32768 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (η * M * D_M) +
         512 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
     have hm1 : Measurable (λ x:R3=> ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖))) :=
       mO_ (((w0_ hJ2 hRm hδ uh k).continuous.abs).mul
         ((continuous_const.mul (uh.continuous.norm.pow 5)).mul (schwartzPdc k ul).continuous.norm)).measurable
     calc ENNReal.ofReal |∫ x:R3, _|
         ≤ ∫⁻ x:R3, ENNReal.ofReal |z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re| :=
           z6_ _
       _ ≤ ∫⁻ x:R3, (ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖uh x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖)) +
             ENNReal.ofReal (|z7_ J Rm δ uh k x| * (16 * ‖ul x‖^5 * ‖fderiv ℝ (ul : C3_) x (e3 k)‖))) := by
           refine lM_ λ x => ?_
           rw [← oA_ (by positivity) (by positivity)]
           refine oL_ ?_
           rw [aM_]
           have hre : |((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re| ≤
               ‖(z0_ u) x‖ * ‖fderiv ℝ (ul : C3_) x (e3 k)‖ := by
             refine (cA_ _).trans_eq ?_
             rw [nM_, cC_]
           have h1 := hpt_u5 x
           calc |z7_ J Rm δ uh k x| * |((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re|
               ≤ |z7_ J Rm δ uh k x| * ((16 * ‖uh x‖^5 + 16 * ‖ul x‖^5) * ‖fderiv ℝ (ul : C3_) x (e3 k)‖) :=
                 mL_ (hre.trans (mR_ h1 (nN_ _))) (aN_ _)
             _ = _ := by ring
       _ = _ := lintegral_add_left hm1 _
       _ ≤ _ := by
           have hCnn := x6_ (3 / 2)
           exact (aL_ hpart1 hpart2).trans_eq (oA_ (by positivity) (by positivity)).symm
   have hCnn := x6_ (3 / 2)
   exact (oI_ (by positivity)).mp hL
 dsimp only [T2b]
 rw [aM_, aO_ (by norm_num : (0:ℝ) ≤ 2)]
 have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (fL_ λ k _ => hk_bd k)
 simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
 linarith
set_option maxHeartbeats 1200000 in
private lemma i1_ {J Rm δ E M η U_inf D_M : ℝ}
   (hRm : 0 < Rm) (hδ : 0 < δ) (hE : 0 < E) (hM : 0 < M) (hRm_eq : Real.exp J * Rm = M⁻¹)
   (hη : 0 < η) (hη1 : η ≤ 1) (hU : 0 ≤ U_inf) (hDM_nn : 0 ≤ D_M)
   (u : SC_)
   (hUl_inf : ∀ x:R3, ‖(z9_ M hM u) x‖ ≤ U_inf)
   (hJ2 : 2 ≤ J)
   (huh_L2 : (∫ x:R3, ‖(z2_ M hM u) x‖^2) ^ (1/2:ℝ) ≤ η * M⁻¹)
   (huh_L6 : (∫ x:R3, ‖(z2_ M hM u) x‖^6) ^ (1/6:ℝ) ≤ 4 * (3 * E) ^ (1/2:ℝ))
   (hul_L6 : (∫ x:R3, ‖(z9_ M hM u) x‖^6) ^ (1/6:ℝ) ≤ 4 * η)
   (huh_L6_3 : (∫ x:R3, ‖(z2_ M hM u) x‖^6) ^ (1/2:ℝ) ≤ 64 * (3 * E) ^ (3/2:ℝ))
   (huh_L6_2 : (∫ x:R3, ‖(z2_ M hM u) x‖^6) ^ (1/3:ℝ) ≤ 16 * (3 * E))
   (hul_L6_3 : (∫ x:R3, ‖(z9_ M hM u) x‖^6) ^ (1/2:ℝ) ≤ 64 * η^3)
   (hul_L6_2 : (∫ x:R3, ‖(z9_ M hM u) x‖^6) ^ (1/3:ℝ) ≤ 16 * η^2)
   (hamgm_UD : η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) ≤ (1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M))
   (hdivH_hardy' : ∀ x:R3, |divH J Rm δ (z2_ M hM u) x| ≤ 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ))
   (hH_L2_DM : ∀ k:Fin 3, ∀ x:R3, |z7_ J Rm δ (z2_ M hM u) k x| ≤ η * M⁻¹ * D_M ^ (1/2:ℝ)) :
   let uh := z2_ M hM u
   let T3a := ∫ x:R3, divH J Rm δ uh x * ((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re
   let T3b := 2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re
   |T3a| ≤
     32 * t5_ 2 * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
     4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) *
       (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) ∧
   |T3b| ≤
     6 * (2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
     3 * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := by
 intro uh T3a T3b
 set ul := z9_ M hM u
 let g1 : R3 -> ℝ := λ x => ‖uh x‖^5 + 86 * ‖uh x‖^4 * ‖ul x‖
 let g2 : R3 -> ℝ := λ x => 86 * ‖uh x‖ * ‖ul x‖^4 + ‖ul x‖^5
 have hg1_m : Measurable g1 :=
   ((uh.continuous.norm.pow 5).add ((continuous_const.mul (uh.continuous.norm.pow 4)).mul ul.continuous.norm)).measurable
 have hg2_m : Measurable g2 :=
   (((continuous_const.mul uh.continuous.norm).mul (ul.continuous.norm.pow 4)).add (ul.continuous.norm.pow 5)).measurable
 have hg1_nn : ∀ x, 0 ≤ g1 x := λ x => by dsimp only [g1]; positivity
 have hg2_nn : ∀ x, 0 ≤ g2 x := λ x => by dsimp only [g2]; positivity
 have hsplit_u5 : ∀ x:R3, ‖(z0_ u) x‖ ≤ g1 x + g2 x := λ x => by
   dsimp only [g1, g2]
   have hu_eq : (u : C3_) x = (uh : C3_) x + (ul : C3_) x := (p3_ hM u x).symm.trans (add_comm _ _)
   have hmix := k5_ ((uh : C3_) x) ((ul : C3_) x)
   have hrew : (z0_ u : C3_) x =
       ((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x +
       ((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x +
       (((‖uh x + (ul : C3_) x‖^4:ℝ) : ℂ) * ((uh : C3_) x + (ul : C3_) x) -
        ((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x -
        ((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x) := by
     rw [x2_, hu_eq]; ring
   rw [hrew]
   have h1 := norm_add_le (((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x + ((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x)
     (((‖uh x + (ul : C3_) x‖^4:ℝ) : ℂ) * ((uh : C3_) x + (ul : C3_) x) -
       ((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x - ((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x)
   have h2 := norm_add_le (((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x) (((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x)
   have h3 : ‖((‖uh x‖^4:ℝ) : ℂ) * (uh : C3_) x‖ = ‖uh x‖^5 := by
     rw [nM_, cR_, rQ_ (by positivity)]; ring
   have h4 : ‖((‖ul x‖^4:ℝ) : ℂ) * (ul : C3_) x‖ = ‖ul x‖^5 := by
     rw [nM_, cR_, rQ_ (by positivity)]; ring
   linarith
 have hg1_i : Integrable g1 volume := by
   have hi5 : Integrable (λ x:R3=> ‖uh x‖^5) volume := by
     simpa [Real.rpow_ofNat] using z1_ uh (p := 5) (by norm_num)
   have hi41 : Integrable (λ x:R3=> ‖uh x‖^4 * ‖ul x‖) volume := by
     obtain ⟨C_l, hCl⟩ := ul.decay' 0 0
     have hi4 : Integrable (λ x:R3=> ‖uh x‖^4) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
     refine (hi4.const_mul (max C_l 0)).mono' ((uh.continuous.norm.pow 4).mul ul.continuous.norm).aestronglyMeasurable
       (aF_ λ x => ?_)
     rw [rQ_ (by positivity), mul_comm]
     have h1 : ‖ul.toFun x‖ ≤ C_l := by simpa [norm_iteratedFDeriv_zero] using hCl x
     exact mR_ (h1.trans (lML_ _ _)) (by positivity)
   exact hi5.add (by simpa [mul_assoc] using hi41.const_mul 86)
 have hg1_L1_le : ∫ x:R3, g1 x ≤
     (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) := by
   have hi5 : Integrable (λ x:R3=> ‖uh x‖^5) volume := by
     simpa [Real.rpow_ofNat] using z1_ uh (p := 5) (by norm_num)
   have hi41 : Integrable (λ x:R3=> ‖uh x‖^4 * ‖ul x‖) volume := by
     obtain ⟨C_l, hCl⟩ := ul.decay' 0 0
     have hi4 : Integrable (λ x:R3=> ‖uh x‖^4) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
     refine (hi4.const_mul (max C_l 0)).mono' ((uh.continuous.norm.pow 4).mul ul.continuous.norm).aestronglyMeasurable
       (aF_ λ x => ?_)
     rw [rQ_ (by positivity), mul_comm]
     exact mR_ ((show ‖ul.toFun x‖ ≤ C_l by simpa [norm_iteratedFDeriv_zero] using hCl x).trans (lML_ _ _)) (by positivity)
   have hadd : ∫ x:R3, g1 x = (∫ x:R3, ‖uh x‖^5) + 86 * ∫ x:R3, ‖uh x‖^4 * ‖ul x‖ := by
     dsimp only [g1]
     rw [integral_add hi5 (by simpa [mul_assoc] using hi41.const_mul 86)]
     congr 1; simpa [mul_assoc] using integral_const_mul (86:ℝ) (λ x:R3=> ‖uh x‖^4 * ‖ul x‖)
   rw [hadd]
   have h5_le : ∫ x:R3, ‖uh x‖^5 ≤
       64 * (3 * E) ^ (3/2:ℝ) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) := by
     have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
     have hcs := lH_ volume h22
       (mO_ (uh.continuous.norm.pow 2).measurable).aemeasurable
       (mO_ (uh.continuous.norm.pow 3).measurable).aemeasurable
     simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hcs
     have hi4 : Integrable (λ x:R3=> ‖uh x‖^4) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 4) (by norm_num)
     have hi6 : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
     have hL : ENNReal.ofReal (∫ x:R3, ‖uh x‖^5) ≤
         ENNReal.ofReal (64 * (3 * E) ^ (3/2:ℝ) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ)) := by
       rw [oE_ hi5 (aF_ λ _ => by positivity)]
       have heq : ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^5) =
           ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) * ENNReal.ofReal (‖uh x‖^3) :=
         lG_ λ x => by rw [← oM_ (qN_ _)]; congr 1; ring
       rw [heq]
       refine hcs.trans ?_
       have hA : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^2) ^ (2:ℝ)) ^ (1/2:ℝ) =
           ENNReal.ofReal ((∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ)) := by
         rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
           oE_ hi4 (aF_ λ _ => by positivity)]
         congr 1; exact lG_ λ x => by rw [oP2_ (qN_ _) (by norm_num), r2_]; congr 1; ring
       have hB : (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^3) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
           ENNReal.ofReal (64 * (3 * E) ^ (3/2:ℝ)) := by
         rw [show (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖^3) ^ (2:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖uh x‖^6) by
           rw [oE_ hi6 (aF_ λ _ => by positivity)]
           exact lG_ λ x => by rw [oP2_ (by positivity) (by norm_num), r2_]; congr 1; ring,
           oP2_ (iN_ λ _ => by positivity) (by norm_num)]
         exact oL_ huh_L6_3
       rw [hA]
       refine (mE_ le_rfl hB).trans_eq ?_
       rw [← oM_ (by positivity)]; congr 1; ring
     exact (oI_ (by positivity)).mp hL
   have h41_le : ∫ x:R3, ‖uh x‖^4 * ‖ul x‖ ≤
       64 * (3 * E) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) := by
     refine (g0_ uh ul).trans ?_
     calc (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) * (∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ) * (∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ)
         ≤ (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) * (16 * (3 * E)) * (4 * η) := by
           refine mD_ (mL_ huh_L6_2 (by positivity)) hul_L6 (by positivity) (by positivity)
       _ ≤ (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) * (16 * (3 * E)) * 4 := by
           have : 0 ≤ (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ) * (16 * (3 * E)) := by positivity
           nlinarith
       _ = _ := by ring
   linarith
 have hg2_L2_le : (∫⁻ x:R3, ENNReal.ofReal (g2 x) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
     ENNReal.ofReal ((5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * U_inf^2) := by
   have hmink : (∫⁻ x:R3, ENNReal.ofReal (g2 x) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       (∫⁻ x:R3, ENNReal.ofReal (86 * ‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ)) ^ (1/2:ℝ) +
       (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^5) ^ (2:ℝ)) ^ (1/2:ℝ) := by
     have hadd := ENNReal.lintegral_Lp_add_le (μ := volume)
       (mO_ (((continuous_const (y := (86:ℝ))).mul uh.continuous.norm).mul (ul.continuous.norm.pow 4)).measurable).aemeasurable
       (mO_ (ul.continuous.norm.pow 5).measurable).aemeasurable
       (by norm_num : (1:ℝ) ≤ 2)
     simp only [Pi.add_apply, Function.comp_apply, Pi.mul_apply, Pi.pow_apply, one_div] at hadd ⊢
     refine (le_of_eq ?_).trans hadd
     congr 1; exact lG_ λ x => by dsimp only [g2]; rw [oA_ (by positivity) (by positivity)]
   have h1 : (∫⁻ x:R3, ENNReal.ofReal (86 * ‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (5504 * (3 * E) ^ (1/2:ℝ) * η^2 * U_inf^2) := by
     have hpull : (∫⁻ x:R3, ENNReal.ofReal (86 * ‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ)) ^ (1/2:ℝ) =
         ENNReal.ofReal 86 * (∫⁻ x:R3, ENNReal.ofReal (‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ)) ^ (1/2:ℝ) := by
       have h1 : ∫⁻ x:R3, ENNReal.ofReal (86 * ‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ) =
           ENNReal.ofReal 86 ^ (2:ℝ) * ∫⁻ x:R3, ENNReal.ofReal (‖uh x‖ * ‖ul x‖^4) ^ (2:ℝ) := by
         rw [← lC_ _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) oT_)]
         exact lG_ λ x => by
           rw [mul_assoc, oM_ (by norm_num), eM_ _ _ (by norm_num)]
       rw [h1, eM_ _ _ (by norm_num), <- eR2_, show (2:ℝ) * (1/2:ℝ) = 1 by norm_num, ENNReal.rpow_one]
     rw [hpull]
     refine (mE_ le_rfl (j5_ hU uh ul hUl_inf)).trans ?_
     rw [← oM_ (by norm_num : (0:ℝ) ≤ 86)]
     refine oL_ ?_
     calc 86 * (U_inf^2 * (∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ) * (∫ x:R3, ‖ul x‖^6) ^ (1/3:ℝ))
         ≤ 86 * (U_inf^2 * (4 * (3 * E) ^ (1/2:ℝ)) * (16 * η^2)) := by
           refine mL_ (mD_ (mL_ huh_L6 (qN_ _)) hul_L6_2 (by positivity) (by positivity)) (by norm_num)
       _ = _ := by ring
   have h2 : (∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^5) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (64 * η^2 * U_inf^2) := by
     have hi6l : Integrable (λ x:R3=> ‖ul x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ ul (p := 6) (by norm_num)
     have hstep : ∫⁻ x:R3, ENNReal.ofReal (‖ul x‖^5) ^ (2:ℝ) ≤
         ENNReal.ofReal (U_inf^4 * ∫ x:R3, ‖ul x‖^6) := by
       rw [← integral_const_mul, oE_ (hi6l.const_mul _) (aF_ λ _ => by positivity)]
       refine lM_ λ x => ?_
       rw [oP2_ (by positivity) (by norm_num), r2_]
       refine oL_ ?_
       have h4 : ‖ul x‖^4 ≤ U_inf^4 := pL_ (nN_ _) (hUl_inf x) 4
       calc (‖ul x‖^5)^2 = ‖ul x‖^4 * ‖ul x‖^6 := by ring
         _ ≤ U_inf^4 * ‖ul x‖^6 := mR_ h4 (by positivity)
     refine (eP_ hstep (by norm_num)).trans ?_
     rw [oP2_ (by positivity) (by norm_num)]
     refine oL_ ?_
     rw [rU_ (by positivity) (iN_ λ _ => by positivity),
       <- rN_ U_inf 4, <- rM_ hU, show ((4:ℕ):ℝ) * (1/2:ℝ) = ((2:ℕ):ℝ) by norm_num, rN_]
     have hη32 : η^3 ≤ η^2 := by nlinarith [qN_ η]
     calc U_inf^2 * (∫ x:R3, ‖ul x‖^6) ^ (1/2:ℝ)
         ≤ U_inf^2 * (64 * η^3) := mL_ hul_L6_3 (qN_ _)
       _ ≤ U_inf^2 * (64 * η^2) := mL_ (by linarith) (qN_ _)
       _ = _ := by ring
   refine (hmink.trans (aL_ h1 h2)).trans_eq ?_
   rw [← oA_ (by positivity) (by positivity)]; congr 1; ring
 have hT3a : |T3a| ≤
     32 * t5_ 2 * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
     4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) *
       (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := by
   let KM : C3_ := λ z => fourierInv (x1_ M hM : C3_) z
   have hKM_eq : ∀ z:R3, KM z = ((M^3:ℝ) : ℂ) * (fourierInv y1_ : C3_) (M • z) := λ z => by
     change fourierInv (x1_ M hM : C3_) z = _
     have hsc : (x1_ M hM : C3_) = λ ξ => (y1_ : C3_) (M⁻¹ • ξ) := by
       ext ξ; rw [w6_, q6_]
     rw [hsc]; simpa [inv_inv, sI_] using v1_ y1_ hM z
   have hKM_cont : Continuous KM := by
     rw [show KM = λ z => ((M^3:ℝ) : ℂ) * (fourierInv y1_ : C3_) (M • z) from funext hKM_eq]
     exact continuous_const.mul ((fourierInv y1_).continuous.comp (continuous_const_smul M))
   let F1 : R3 -> ℝ≥0∞ := λ x => ∫⁻ y:R3, ENNReal.ofReal ‖KM (x - y)‖ * ENNReal.ofReal (g1 y)
   let F2 : R3 -> ℝ≥0∞ := λ x => ∫⁻ y:R3, ENNReal.ofReal ‖KM (x - y)‖ * ENNReal.ofReal (g2 y)
   have hF1_m : Measurable F1 :=
     (mO_ (hKM_cont.norm.comp (continuous_fst.sub continuous_snd)).measurable |>.mul
       (mO_ (hg1_m.comp measurable_snd))).lintegral_prod_right'
   have hF2_m : Measurable F2 :=
     (mO_ (hKM_cont.norm.comp (continuous_fst.sub continuous_snd)).measurable |>.mul
       (mO_ (hg2_m.comp measurable_snd))).lintegral_prod_right'
   have hF1_L2 : (∫⁻ x:R3, F1 x ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (t5_ 2 * M ^ (3/2:ℝ) * ((64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ))) := by
     have hy1 := x7_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := λ z => ENNReal.ofReal (g1 z))
       (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num)
       (mO_ hKM_cont.norm.measurable)
       (mO_ hg1_m)
     have hKM_L2 : (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (2:ℝ)) ^ (1/2:ℝ) = ENNReal.ofReal (t5_ 2 * M ^ (3/2:ℝ)) := by
       have hK2 : Integrable (λ z:R3=> ‖KM z‖ ^ (2:ℝ)) volume := by
         have heq : (λ z:R3=> ‖KM z‖ ^ (2:ℝ)) = λ z => M^6 * ‖(fourierInv y1_) (M • z)‖^2 := by
           ext z; rw [hKM_eq z, r2_, nM_, cR_, rQ_ (by positivity : 0 ≤ M^3)]; ring
         rw [heq]; exact ((((fourierInv y1_).memLp 2 volume).norm.integrable_sq).comp_smul hM.ne').const_mul _
       have hint_eq : ∫ z:R3, ‖KM z‖ ^ (2:ℝ) = M ^ (3 * (2:ℝ) - 3) * ∫ z:R3, ‖(fourierInv y1_) z‖ ^ (2:ℝ) := by
         have h1 : (λ z:R3=> ‖KM z‖ ^ (2:ℝ)) = λ z => ‖((M^3:ℝ) : ℂ) * (fourierInv y1_ : C3_) (M • z)‖ ^ (2:ℝ) := by
           ext z; rw [hKM_eq z]
         rw [h1]; exact y4_ (K := (fourierInv y1_ : C3_)) hM
       rw [show (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (2:ℝ)) = ENNReal.ofReal (∫ z:R3, ‖KM z‖ ^ (2:ℝ)) by
         rw [oE_ hK2 (aF_ λ _ => by positivity)]
         exact lG_ λ z => oP2_ (nN_ _) (by norm_num),
         oP2_ (iN_ λ _ => by positivity) (by norm_num), hint_eq,
         rU_ (by positivity) (iN_ λ _ => by positivity), <- rM_ hM.le]
       congr 1; unfold t5_
       rw [show (3 * (2:ℝ) - 3) * (1/2:ℝ) = 3 / 2 by norm_num, mul_comm]
       simp only [sI_]
     have hg1_e : (∫⁻ z:R3, ENNReal.ofReal (g1 z) ^ (1:ℝ)) ^ (1 / (1:ℝ)) = ENNReal.ofReal (∫ z:R3, g1 z) := by
       simp only [ENNReal.rpow_one, div_one]; exact (oE_ hg1_i (aF_ hg1_nn)).symm
     refine hy1.trans ?_; rw [hKM_L2, hg1_e]
     exact (mE_ le_rfl (oL_ hg1_L1_le)).trans_eq (oM_ (by have := x6_ 2; positivity)).symm
   have hF2_L2 : (∫⁻ x:R3, F2 x ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (C_Kφ * ((5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * U_inf^2)) := by
     have hy2 := x7_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := λ z => ENNReal.ofReal (g2 z))
       (p := 2) (q := 2) (r := 1) (by norm_num) le_rfl (by norm_num)
       (mO_ hKM_cont.norm.measurable)
       (mO_ hg2_m)
     have hKM_L1 : (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (1:ℝ)) ^ (1 / (1:ℝ)) = ENNReal.ofReal C_Kφ := by
       simp only [ENNReal.rpow_one, div_one]
       have hK1 : Integrable (λ z:R3=> ‖KM z‖) volume := by
         have heq : (λ z:R3=> ‖KM z‖) = λ z => M^3 * ‖(fourierInv y1_) (M • z)‖ := by
           ext z; rw [hKM_eq z, nM_, cR_, rQ_ (by positivity : 0 ≤ M^3)]
         rw [heq]; exact ((fourierInv y1_).integrable.norm.comp_smul hM.ne').const_mul _
       rw [← oE_ hK1 (aF_ λ _ => nN_ _)]
       congr 1
       have h1 : ∫ z:R3, ‖KM z‖ = ∫ z:R3, ‖((M^3:ℝ) : ℂ) * (fourierInv y1_ : C3_) (M • z)‖ ^ (1:ℝ) :=
         iG_ (aF_ λ z => by dsimp only; rw [r1_, hKM_eq z])
       rw [h1, y4_ (K := (fourierInv y1_ : C3_)) hM]
       simp only [mul_one, sub_self, Real.rpow_zero, one_mul, r1_, sI_]; rfl
     refine hy2.trans ?_; rw [hKM_L1]
     exact (mE_ le_rfl hg2_L2_le).trans_eq (oM_ u3_).symm
   have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
   have huh_eL2 : (∫⁻ x:R3, ENNReal.ofReal ‖uh x‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal (η * M⁻¹) := by
     rw [show (∫⁻ x:R3, ENNReal.ofReal ‖uh x‖ ^ (2:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖uh x‖^2) by
       rw [oE_ (uh.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
       exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), r2_],
       oP2_ (iN_ λ _ => qN_ _) (by norm_num)]
     exact oL_ huh_L2
   have hpt_P : ∀ x:R3, ENNReal.ofReal ‖(z9_ M hM (z0_ u) : C3_) x‖ ≤ F1 x + F2 x := λ x => by
     change ENNReal.ofReal ‖(y6_ (x1_ M hM) (z0_ u) : C3_) x‖ ≤ _
     rw [v3_ (x1_ M hM) (z0_ u) x]
     refine (w8_ _).trans ?_
     refine (lM_ λ y => ?_).trans_eq
       (lintegral_add_left ((mO_ (hKM_cont.norm.comp (continuous_const.sub continuous_id)).measurable).mul
         (mO_ hg1_m)) _)
     dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
     rw [nM_, oM_ (nN_ _), <- mul_add, <- oA_ (hg1_nn y) (hg2_nn y)]
     exact mE_ le_rfl (oL_ (hsplit_u5 y))
   have hL : ENNReal.ofReal |T3a| ≤
       ENNReal.ofReal (32 * t5_ 2 * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
         4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
     dsimp only [T3a]
     have hm1 : Measurable (λ x:R3=> ENNReal.ofReal (32 * M⁻¹ ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) * (F1 x * ENNReal.ofReal ‖uh x‖)) :=
       measurable_const.mul (hF1_m.mul (mO_ uh.continuous.norm.measurable))
     have hdivL4 : ∀ x:R3, |divH J Rm δ uh x| ≤ 32 * M⁻¹ ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) := λ x => by
       simpa [hRm_eq] using i6_ hJ2 hRm hδ uh x
     have h1 : ENNReal.ofReal (32 * M⁻¹ ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) *
         ∫⁻ x:R3, F1 x * ENNReal.ofReal ‖uh x‖ ≤
         ENNReal.ofReal (32 * t5_ 2 * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4)) := by
       have hcs := lH_ volume h22 hF1_m.aemeasurable
         (mO_ uh.continuous.norm.measurable).aemeasurable
       simp only [Pi.mul_apply] at hcs
       refine (mE_ le_rfl (hcs.trans (mE_ hF1_L2 huh_eL2))).trans_eq ?_
       have hCnn := x6_ 2
       rw [← oM_ (by positivity), <- oM_ (by positivity)]
       congr 1
       have hM_c : M⁻¹ ^ (1/2:ℝ) * M ^ (3/2:ℝ) * M⁻¹ = 1 := by
         rw [Real.inv_rpow hM.le, <- Real.rpow_neg hM.le, <- rD_ hM, show -(1/2:ℝ) + 3 / 2 = 1 by norm_num,
           r1_, mul_inv_cancel₀ hM.ne']
       have h4sq : (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) =
           ∫ y:R3, ‖uh y‖^4 := by
         rw [← Real.rpow_add' (iN_ λ _ => by positivity) (by norm_num)]; norm_num
       calc 32 * M⁻¹ ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) *
             (t5_ 2 * M ^ (3/2:ℝ) * ((64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) * (η * M⁻¹))
           = 32 * t5_ 2 * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η *
               (M⁻¹ ^ (1/2:ℝ) * M ^ (3/2:ℝ) * M⁻¹) *
               ((∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by ring
         _ = _ := by rw [hM_c, h4sq, mul_one]
     have h2 : ENNReal.ofReal (8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) *
         ∫⁻ x:R3, F2 x * ENNReal.ofReal ‖uh x‖ ≤
         ENNReal.ofReal (4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
       have hcs := lH_ volume h22 hF2_m.aemeasurable
         (mO_ uh.continuous.norm.measurable).aemeasurable
       simp only [Pi.mul_apply] at hcs
       refine (mE_ le_rfl (hcs.trans (mE_ hF2_L2 huh_eL2))).trans ?_
       have hCnn := u3_
       rw [← oM_ (by positivity), <- oM_ (by positivity)]
       refine oL_ ?_
       have hη2 : η^2 ≤ 1 := by nlinarith
       calc 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ) * (C_Kφ * ((5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * U_inf^2) * (η * M⁻¹))
           = 8 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by ring
         _ ≤ 8 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * 1 * ((1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) :=
             mD_ (mL_ hη2 (by positivity)) hamgm_UD (by positivity) (by positivity)
         _ = _ := by ring
     calc ENNReal.ofReal |∫ x:R3, _|
         ≤ ∫⁻ x:R3, ENNReal.ofReal |divH J Rm δ uh x * ((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re| :=
           z6_ _
       _ ≤ ∫⁻ x:R3, (ENNReal.ofReal (32 * M⁻¹ ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) * (F1 x * ENNReal.ofReal ‖uh x‖) +
             ENNReal.ofReal (8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)) * (F2 x * ENNReal.ofReal ‖uh x‖)) := by
           refine lM_ λ x => ?_
           rw [aM_, oM_ (aN_ _)]
           have hre : ENNReal.ofReal |((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re| ≤
               (F1 x + F2 x) * ENNReal.ofReal ‖uh x‖ := by
             have h1 : |((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re| ≤
                 ‖(z9_ M hM (z0_ u) : C3_) x‖ * ‖uh x‖ := by
               refine (cA_ _).trans_eq ?_; rw [nM_, cC_]
             exact (oL_ h1).trans (by rw [oM_ (nN_ _)]; exact mE_ (hpt_P x) le_rfl)
           refine (mE_ le_rfl hre).trans ?_
           rw [add_mul, mul_add]
           exact aL_ (mE_ (oL_ (hdivL4 x)) le_rfl)
             (mE_ (oL_ (hdivH_hardy' x)) le_rfl)
       _ = _ := by rw [lintegral_add_left hm1, lC_ _ _ oT_, lC_ _ _ oT_]
       _ ≤ _ := by
           have hC1 := x6_ 2; have hC2 := u3_
           exact (aL_ h1 h2).trans_eq (oA_ (by positivity) (by positivity)).symm
   have hC1 := x6_ 2; have hC2 := u3_
   exact (oI_ (by positivity)).mp hL
 have hT3b : |T3b| ≤
     6 * (2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
     3 * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := by
   have hk_bd : ∀ k:Fin 3,
       |∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re| ≤
       (2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
       (1 / 2) * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := λ k => by
     let K1 : SC_ := schwartzPdc k (fourierInv y1_)
     let KM : SC_ := schwartzPdc k (fourierInv (x1_ M hM))
     have hKM_scale : ∀ z:R3, (KM : C3_) z = (M : ℂ)^4 * (K1 : C3_) (M • z) := λ z => by
       have hK_eq : (fourierInv (x1_ M hM) : C3_) =
           λ w => (M^3 : ℂ) * (fourierInv y1_ : C3_) (M • w) := by
         ext w
         have hsc : (x1_ M hM : C3_) = λ ξ => (y1_ : C3_) (M⁻¹ • ξ) := by
           ext ξ; rw [w6_, q6_]
         rw [sI_, hsc]
         simpa [inv_inv, sI_] using v1_ y1_ hM w
       change fderiv ℝ (fourierInv (x1_ M hM) : C3_) z (e3 k) = _
       rw [hK_eq]
       have hsc_d : HasFDerivAt (λ w:R3=> M • w) (M • ContinuousLinearMap.id ℝ R3) z := (hasFDerivAt_id z).const_smul M
       have hK1_d : DifferentiableAt ℝ (fourierInv y1_ : C3_) (M • z) :=
         ((fourierInv y1_).smooth 2).differentiable (by norm_num) (M • z)
       have hcomp : HasFDerivAt (λ w:R3=> (M^3 : ℂ) * (fourierInv y1_ : C3_) (M • w)) _ z :=
         (hK1_d.hasFDerivAt.comp z hsc_d).const_mul (M^3 : ℂ)
       rw [hcomp.fderiv]
       simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
         ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, Complex.real_smul]
       change (M^3 : ℂ) * ((M : ℂ) * (K1 : C3_) (M • z)) = _; ring
     have hconv : ∀ x:R3, fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) =
         ∫ y:R3, (KM : C3_) (x - y) * (z0_ u : C3_) y := λ x => by
       have heq : schwartzPdc k (z9_ M hM (z0_ u)) = y6_ (fourier KM) (z0_ u) := by
         refine SchwartzMap.ext λ w => ?_
         have hF : ∀ ξ:R3, fourier ((schwartzPdc k (z9_ M hM (z0_ u)) : SC_) : C3_) ξ =
             fourier ((y6_ (fourier KM) (z0_ u) : SC_) : C3_) ξ := λ ξ => by
           rw [y9_, v9_, v5_]
           have hFKM : (fourier KM : C3_) ξ = ((2 * π * ξ k:ℝ) : ℂ) * Complex.I * ((v2_ (M⁻¹ • ξ):ℝ) : ℂ) := by
             rw [sF_, y9_, <- sF_,
               FourierTransform.fourier_fourierInv_eq, w6_]; push_cast; ring
           rw [hFKM]; push_cast; ring
         have hL := congr_arg (λ h : SC_ => h w) (y5_ (schwartzPdc k (z9_ M hM (z0_ u))))
         have hR := congr_arg (λ h : SC_ => h w) (y5_ (y6_ (fourier KM) (z0_ u)))
         rw [← hL, <- hR, congrFun (sI_ _) w, congrFun (sI_ _) w,
           sF_, sF_]
         exact congr_arg (λ g : C3_ => fourierInv g w) (funext hF)
       change (schwartzPdc k (z9_ M hM (z0_ u)) : C3_) x = _
       rw [heq, v3_ (fourier KM) (z0_ u) x]
       refine iG_ (aF_ λ y => ?_)
       have hinv : fourierInv ((fourier KM : SC_) : C3_) (x - y) = (KM : C3_) (x - y) := by
         have h1 := congr_arg (λ h : SC_ => h (x - y)) (y5_ KM)
         rwa [congrFun (sI_ _) (x - y)] at h1
       dsimp only; rw [hinv]
     let F1 : R3 -> ℝ≥0∞ := λ x => ∫⁻ y:R3, ENNReal.ofReal ‖KM (x - y)‖ * ENNReal.ofReal (g1 y)
     let F2 : R3 -> ℝ≥0∞ := λ x => ∫⁻ y:R3, ENNReal.ofReal ‖KM (x - y)‖ * ENNReal.ofReal (g2 y)
     have hF1_m : Measurable F1 :=
       (mO_ (KM.continuous.norm.comp (continuous_fst.sub continuous_snd)).measurable |>.mul
         (mO_ (hg1_m.comp measurable_snd))).lintegral_prod_right'
     have hF2_m : Measurable F2 :=
       (mO_ (KM.continuous.norm.comp (continuous_fst.sub continuous_snd)).measurable |>.mul
         (mO_ (hg2_m.comp measurable_snd))).lintegral_prod_right'
     have hF1_L2 : (∫⁻ x:R3, F1 x ^ (2:ℝ)) ^ (1/2:ℝ) ≤
         ENNReal.ofReal (g3_ * M ^ (5/2:ℝ) * ((64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * (∫ x:R3, ‖uh x‖^4) ^ (1/2:ℝ))) := by
       have hy1 := x7_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := λ z => ENNReal.ofReal (g1 z))
         (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num)
         (mO_ KM.continuous.norm.measurable)
         (mO_ hg1_m)
       have hKM_L2 : (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal (g3_ * M ^ (5/2:ℝ)) := by
         rw [show (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (2:ℝ)) = ENNReal.ofReal (∫ z:R3, ‖KM z‖^2) by
           rw [oE_ (KM.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
           exact lG_ λ z => by rw [oP2_ (nN_ _) (by norm_num), r2_],
           oP2_ (iN_ λ _ => qN_ _) (by norm_num)]
         refine oL_ ?_
         have hpt2 : (λ z:R3=> ‖KM z‖^2) =
             λ z => M^2 * ‖((M^3:ℝ) : ℂ) * (K1 : C3_) (M • z)‖ ^ (2:ℝ) := by
           ext z; rw [hKM_scale z, r2_, nM_, nM_, Complex.norm_pow, cR_, cR_,
             rQ_ hM.le, rQ_ (by positivity : 0 ≤ M^3)]; ring
         rw [hpt2, integral_const_mul, y4_ (K := (K1 : C3_)) hM,
           rU_ (by positivity) (by positivity), rU_ (by positivity) (iN_ λ _ => by positivity)]
         have h2eq : (λ z:R3=> ‖K1 z‖ ^ (2:ℝ)) = λ z => ‖K1 z‖^2 := by ext z; exact r2_ _
         rw [h2eq, show (M^2) ^ (1/2:ℝ) = M ^ (1:ℝ) by rw [← rN_ M 2, <- rM_ hM.le]; norm_num,
           show (M ^ (3 * (2:ℝ) - 3)) ^ (1/2:ℝ) = M ^ (3/2:ℝ) by rw [← rM_ hM.le]; norm_num]
         have hle_C : (∫ z:R3, ‖K1 z‖^2) ^ (1/2:ℝ) ≤ g3_ :=
           Finset.single_le_sum (f := λ i:Fin 3=> (∫ z:R3, ‖(schwartzPdc i (fourierInv y1_) : C3_) z‖^2) ^ (1/2:ℝ))
             (λ _ _ => rP_ (iN_ λ _ => qN_ _) _) (mU_ k)
         calc M ^ (1:ℝ) * (M ^ (3/2:ℝ) * (∫ z:R3, ‖K1 z‖^2) ^ (1/2:ℝ))
             = (∫ z:R3, ‖K1 z‖^2) ^ (1/2:ℝ) * (M ^ (1:ℝ) * M ^ (3/2:ℝ)) := by ring
           _ = (∫ z:R3, ‖K1 z‖^2) ^ (1/2:ℝ) * M ^ (5/2:ℝ) := by rw [← rD_ hM]; norm_num
           _ ≤ g3_ * M ^ (5/2:ℝ) := mR_ hle_C (by positivity)
       have hg1_e : (∫⁻ z:R3, ENNReal.ofReal (g1 z) ^ (1:ℝ)) ^ (1 / (1:ℝ)) = ENNReal.ofReal (∫ z:R3, g1 z) := by
         simp only [ENNReal.rpow_one, div_one]; exact (oE_ hg1_i (aF_ hg1_nn)).symm
       refine hy1.trans ?_; rw [hg1_e]
       exact (mE_ hKM_L2 (oL_ hg1_L1_le)).trans_eq (oM_ (by have := o7_; positivity)).symm
     have hF2_L2 : (∫⁻ x:R3, F2 x ^ (2:ℝ)) ^ (1/2:ℝ) ≤
         ENNReal.ofReal (j9_ * M * ((5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * U_inf^2)) := by
       have hy2 := x7_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := λ z => ENNReal.ofReal (g2 z))
         (p := 2) (q := 2) (r := 1) (by norm_num) le_rfl (by norm_num)
         (mO_ KM.continuous.norm.measurable)
         (mO_ hg2_m)
       have hKM_L1 : (∫⁻ z:R3, ENNReal.ofReal ‖KM z‖ ^ (1:ℝ)) ^ (1 / (1:ℝ)) ≤ ENNReal.ofReal (j9_ * M) := by
         simp only [ENNReal.rpow_one, div_one]
         rw [← oE_ KM.integrable.norm (aF_ λ _ => nN_ _)]
         refine oL_ ?_
         have hpt1 : (λ z:R3=> ‖KM z‖) =
             λ z => M * ‖((M^3:ℝ) : ℂ) * (K1 : C3_) (M • z)‖ ^ (1:ℝ) := by
           ext z; rw [hKM_scale z, r1_, nM_, nM_, Complex.norm_pow, cR_, cR_,
             rQ_ hM.le, rQ_ (by positivity : 0 ≤ M^3)]; ring
         rw [hpt1, integral_const_mul, y4_ (K := (K1 : C3_)) hM]
         simp only [mul_one, sub_self, Real.rpow_zero, one_mul, r1_]
         have hle_C : ∫ z:R3, ‖K1 z‖ ≤ j9_ :=
           Finset.single_le_sum (f := λ i:Fin 3=> ∫ z:R3, ‖(schwartzPdc i (fourierInv y1_) : C3_) z‖)
             (λ _ _ => iN_ λ _ => nN_ _) (mU_ k)
         rw [mul_comm]; exact mR_ hle_C hM.le
       refine hy2.trans ?_
       exact (mE_ hKM_L1 hg2_L2_le).trans_eq (oM_ (by have := q4_; positivity)).symm
     have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
     have huh_eL2 : (∫⁻ x:R3, ENNReal.ofReal ‖uh x‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤ ENNReal.ofReal (η * M⁻¹) := by
       rw [show (∫⁻ x:R3, ENNReal.ofReal ‖uh x‖ ^ (2:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖uh x‖^2) by
         rw [oE_ (uh.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
         exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), r2_],
         oP2_ (iN_ λ _ => qN_ _) (by norm_num)]
       exact oL_ huh_L2
     have hpt_dP : ∀ x:R3, ENNReal.ofReal ‖fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k)‖ ≤ F1 x + F2 x := λ x => by
       rw [hconv x]
       refine (w8_ _).trans ?_
       refine (lM_ λ y => ?_).trans_eq
         (lintegral_add_left ((mO_ (KM.continuous.norm.comp (continuous_const.sub continuous_id)).measurable).mul
           (mO_ hg1_m)) _)
       dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
       rw [nM_, oM_ (nN_ _), <- mul_add, <- oA_ (hg1_nn y) (hg2_nn y)]
       exact mE_ le_rfl (oL_ (hsplit_u5 y))
     have hHL4 : ∀ x:R3, |z7_ J Rm δ uh k x| ≤ (2 * M⁻¹) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) := λ x => by
       simpa [hRm_eq] using f5_ hJ2 hRm hδ uh k x
     have h1 : ENNReal.ofReal ((2 * M⁻¹) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) *
         ∫⁻ x:R3, F1 x * ENNReal.ofReal ‖uh x‖ ≤
         ENNReal.ofReal ((2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4)) := by
       have hcs := lH_ volume h22 hF1_m.aemeasurable
         (mO_ uh.continuous.norm.measurable).aemeasurable
       simp only [Pi.mul_apply] at hcs
       refine (mE_ le_rfl (hcs.trans (mE_ hF1_L2 huh_eL2))).trans_eq ?_
       have hCnn := o7_
       rw [← oM_ (by positivity), <- oM_ (by positivity)]
       congr 1
       rw [rU_ (by norm_num) (inv_nonneg.mpr hM.le)]
       have hM_c : M⁻¹ ^ (3/2:ℝ) * M ^ (5/2:ℝ) * M⁻¹ = 1 := by
         rw [Real.inv_rpow hM.le, <- Real.rpow_neg hM.le, <- rD_ hM, show -(3/2:ℝ) + 5 / 2 = 1 by norm_num,
           r1_, mul_inv_cancel₀ hM.ne']
       have h4sq : (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) =
           ∫ y:R3, ‖uh y‖^4 := by
         rw [← Real.rpow_add' (iN_ λ _ => by positivity) (by norm_num)]; norm_num
       calc (2:ℝ) ^ (3/2:ℝ) * M⁻¹ ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) *
             (g3_ * M ^ (5/2:ℝ) * ((64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) * (η * M⁻¹))
           = (2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η *
               (M⁻¹ ^ (3/2:ℝ) * M ^ (5/2:ℝ) * M⁻¹) *
               ((∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) := by ring
         _ = _ := by rw [hM_c, h4sq, mul_one]
     have h2 : ENNReal.ofReal (η * M⁻¹ * D_M ^ (1/2:ℝ)) *
         ∫⁻ x:R3, F2 x * ENNReal.ofReal ‖uh x‖ ≤
         ENNReal.ofReal ((1 / 2) * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
       have hcs := lH_ volume h22 hF2_m.aemeasurable
         (mO_ uh.continuous.norm.measurable).aemeasurable
       simp only [Pi.mul_apply] at hcs
       refine (mE_ le_rfl (hcs.trans (mE_ hF2_L2 huh_eL2))).trans ?_
       have hCnn := q4_
       rw [← oM_ (by positivity), <- oM_ (by positivity)]
       refine oL_ ?_
       have hη3 : η^3 ≤ 1 := by simpa using pL_ hη.le hη1 3
       calc η * M⁻¹ * D_M ^ (1/2:ℝ) * (j9_ * M * ((5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^2 * U_inf^2) * (η * M⁻¹))
           = j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M * M⁻¹) * η^3 * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by ring
         _ = j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * η^3 * (η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ)) := by rw [mul_inv_cancel₀ hM.ne', mul_one]
         _ ≤ j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * 1 * ((1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) :=
             mD_ (mL_ hη3 (by positivity)) hamgm_UD (by positivity) (by positivity)
         _ = _ := by ring
     have hL : ENNReal.ofReal |∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re| ≤
         ENNReal.ofReal ((2:ℝ) ^ (3/2:ℝ) * g3_ * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E)) * η * (∫ x:R3, ‖uh x‖^4) +
           (1 / 2) * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M)) := by
       have hm1 : Measurable (λ x:R3=> ENNReal.ofReal ((2 * M⁻¹) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) *
           (F1 x * ENNReal.ofReal ‖uh x‖)) :=
         measurable_const.mul (hF1_m.mul (mO_ uh.continuous.norm.measurable))
       calc ENNReal.ofReal |∫ x:R3, _|
           ≤ ∫⁻ x:R3, ENNReal.ofReal |z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re| :=
             z6_ _
         _ ≤ ∫⁻ x:R3, (ENNReal.ofReal ((2 * M⁻¹) ^ (3/2:ℝ) * (∫ y:R3, ‖uh y‖^4) ^ (1/2:ℝ)) * (F1 x * ENNReal.ofReal ‖uh x‖) +
               ENNReal.ofReal (η * M⁻¹ * D_M ^ (1/2:ℝ)) * (F2 x * ENNReal.ofReal ‖uh x‖)) := by
             refine lM_ λ x => ?_
             rw [aM_, oM_ (aN_ _)]
             have hre : ENNReal.ofReal |(fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re| ≤
                 (F1 x + F2 x) * ENNReal.ofReal ‖uh x‖ := by
               have h1 : |(fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re| ≤
                   ‖fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k)‖ * ‖uh x‖ := by
                 refine (cA_ _).trans_eq ?_; rw [nM_, cC_]
               exact (oL_ h1).trans (by rw [oM_ (nN_ _)]; exact mE_ (hpt_dP x) le_rfl)
             refine (mE_ le_rfl hre).trans ?_
             rw [add_mul, mul_add]
             exact aL_ (mE_ (oL_ (hHL4 x)) le_rfl)
               (mE_ (oL_ (hH_L2_DM k x)) le_rfl)
         _ = _ := by rw [lintegral_add_left hm1, lC_ _ _ oT_, lC_ _ _ oT_]
         _ ≤ _ := by
             have hC1 := o7_; have hC2 := q4_
             exact (aL_ h1 h2).trans_eq (oA_ (by positivity) (by positivity)).symm
     have hC1 := o7_; have hC2 := q4_
     exact (oI_ (by positivity)).mp hL
   dsimp only [T3b]
   rw [aM_, aO_ (by norm_num : (0:ℝ) ≤ 2)]
   have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (fL_ λ k _ => hk_bd k)
   simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
   linarith
 exact ⟨hT3a, hT3b⟩
set_option maxHeartbeats 800000 in
lemma r9_ {J₀ J Rm δ E M ε η U_inf D_M : ℝ}
   {L_tail : ℕ} {ρ_seq : ℕ -> ℝ} {D_seq : ℕ -> ℝ}
   (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm) (hδ : 0 < δ) (hδM : δ ≤ M⁻¹)
   (hE : 0 < E) (hM : 0 < M) (hRm_eq : Real.exp J * Rm = M⁻¹)
   (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
   (hU : 0 ≤ U_inf) (hDM_nn : 0 ≤ D_M)
   (hL_cov : M⁻¹ ≤ (2:ℝ) ^ L_tail * (Real.exp (J - J₀) * Rm))
   (hρ_eq : ∀ m < L_tail, ρ_seq m = min M⁻¹ ((2:ℝ) ^ (m + 1) * (Real.exp (J - J₀) * Rm)))
   (hD_nn : ∀ m < L_tail, 0 ≤ D_seq m)
   (u : SC_)
   (hgrad_u : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (u : C3_) x (e3 j)‖^2 ≤ 3 * E)
   (hsmall : (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z9_ M hM u : C3_) x (e3 j)‖^2) +
     M^2 * (∫ x:R3, ‖(z2_ M hM u) x‖^2) ≤ η^2)
   (hUl_inf : ∀ x:R3, ‖(z9_ M hM u) x‖ ≤ U_inf)
   (hDM_bd : ∀ x:R3, ∫ y in Metric.closedBall x M⁻¹, ‖(z2_ M hM u) y‖^2 ≤ D_M)
   (hD_bd : ∀ m < L_tail, ∀ x:R3, ∫ y in Metric.closedBall x (ρ_seq m), ‖(z2_ M hM u) y‖^2 ≤ D_seq m) :
   let uh := z2_ M hM u
   let efS := z2_ M hM (z0_ u) - z0_ uh
   let BI_t := ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ Real.exp (J - J₀) * Rm},
     (4/3:ℝ) * la J Rm (x - y) * ‖uh x‖^6 * ‖uh y‖^2
   |∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * pBr efS uh k x| ≤
     (75 * ε) * BI_t +
     (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m) +
     ((32 * t5_ 2 + 6 * (2:ℝ) ^ (3/2:ℝ) * g3_) * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E))) *
       η * (∫ x:R3, ‖uh x‖^4) +
     (12800 * (3 * E)^2 + 6272 + 196608 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) +
       (4 * C_Kφ * (3 * E) ^ (1/2:ℝ) + 3 * j9_) * (5504 * (3 * E) ^ (1/2:ℝ) + 64)) *
       (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) := by
 intro uh efS BI_t
 set ul := z9_ M hM u
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 have hgrad_uh : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (uh : C3_) x (e3 j)‖^2 ≤ 3 * E :=
   (n0_ hM u).trans hgrad_u
 have hgrad_uh_r : (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (uh : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) ≤ (3 * E) ^ (1/2:ℝ) :=
   rL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgrad_uh (by norm_num)
 have hgrad_ul : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 j)‖^2 ≤ η^2 := by
   have : 0 ≤ M^2 * ∫ x:R3, ‖uh x‖^2 := mN_ (qN_ _) (iN_ λ _ => qN_ _)
   linarith
 have hgrad_ul_r : (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) ≤ η := by
   have h1 := rL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgrad_ul (by norm_num : (0:ℝ) ≤ 1 / 2)
   rwa [← rN_ η 2, <- rM_ hη.le, show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at h1
 have huh_L2_sq : ∫ x:R3, ‖uh x‖^2 ≤ η^2 * M ^ (-2:ℤ) := by
   have h1 : M^2 * ∫ x:R3, ‖uh x‖^2 ≤ η^2 := by
     have : 0 ≤ ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (ul : C3_) x (e3 j)‖^2 :=
       fS_ λ _ _ => iN_ λ _ => qN_ _
     linarith
   rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast, <- div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hM)]
   linarith
 have huh_L2 : (∫ x:R3, ‖uh x‖^2) ^ (1/2:ℝ) ≤ η * M⁻¹ := by
   have h1 : ∫ x:R3, ‖uh x‖^2 ≤ (η * M⁻¹)^2 := by
     refine huh_L2_sq.trans_eq ?_
     rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast, mul_pow, inv_pow]
   have h2 := rL_ (iN_ λ _ => qN_ _) h1 (by norm_num : (0:ℝ) ≤ 1 / 2)
   rwa [← rN_ (η * M⁻¹) 2, <- rM_ (by positivity),
     show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at h2
 have huh_L6 : (∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ) ≤ 4 * (3 * E) ^ (1/2:ℝ) :=
   (q8_ uh).trans (mL_ hgrad_uh_r (by norm_num))
 have hul_L6 : (∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ) ≤ 4 * η :=
   (q8_ ul).trans (mL_ hgrad_ul_r (by norm_num))
 have huh_L6_6 : ∫ x:R3, ‖uh x‖^6 ≤ 4096 * (3 * E)^3 := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) huh_L6 6
   rw [← rN_ ((∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ)) 6,
     <- rM_ (iN_ λ _ => by positivity),
     show (1/6:ℝ) * ((6:ℕ):ℝ) = 1 by norm_num, r1_, mul_pow,
     <- rN_ ((3 * E) ^ (1/2:ℝ)) 6, <- rM_ (by positivity),
     show (1/2:ℝ) * ((6:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rN_] at h1
   linarith
 have huh_L6_3 : (∫ x:R3, ‖uh x‖^6) ^ (1/2:ℝ) ≤ 64 * (3 * E) ^ (3/2:ℝ) := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) huh_L6 3
   rw [← rN_ ((∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ)) 3,
     <- rM_ (iN_ λ _ => by positivity),
     show (1/6:ℝ) * ((3:ℕ):ℝ) = 1 / 2 by norm_num, mul_pow,
     <- rN_ ((3 * E) ^ (1/2:ℝ)) 3, <- rM_ (by positivity),
     show (1/2:ℝ) * ((3:ℕ):ℝ) = 3 / 2 by norm_num] at h1
   linarith
 have huh_L6_2 : (∫ x:R3, ‖uh x‖^6) ^ (1/3:ℝ) ≤ 16 * (3 * E) := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) huh_L6 2
   rw [← rN_ ((∫ x:R3, ‖uh x‖^6) ^ (1/6:ℝ)) 2,
     <- rM_ (iN_ λ _ => by positivity),
     show (1/6:ℝ) * ((2:ℕ):ℝ) = 1 / 3 by norm_num, mul_pow,
     <- rN_ ((3 * E) ^ (1/2:ℝ)) 2, <- rM_ (by positivity),
     show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_] at h1
   linarith
 have hul_L6_3 : (∫ x:R3, ‖ul x‖^6) ^ (1/2:ℝ) ≤ 64 * η^3 := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) hul_L6 3
   rw [← rN_ ((∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ)) 3,
     <- rM_ (iN_ λ _ => by positivity),
     show (1/6:ℝ) * ((3:ℕ):ℝ) = 1 / 2 by norm_num, mul_pow] at h1
   linarith
 have hul_L6_2 : (∫ x:R3, ‖ul x‖^6) ^ (1/3:ℝ) ≤ 16 * η^2 := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) hul_L6 2
   rw [← rN_ ((∫ x:R3, ‖ul x‖^6) ^ (1/6:ℝ)) 2,
     <- rM_ (iN_ λ _ => by positivity),
     show (1/6:ℝ) * ((2:ℕ):ℝ) = 1 / 3 by norm_num, mul_pow] at h1
   linarith
 have huh_L4_le : ∫ x:R3, ‖uh x‖^4 ≤ 64 * (3 * E) ^ (3/2:ℝ) * η * M⁻¹ := by
   have hi6 : Integrable (λ x:R3=> ‖uh x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ uh (p := 6) (by norm_num)
   have hL4 := h7_ uh.continuous.aestronglyMeasurable (uh.memLp 2 volume).norm.integrable_sq hi6
   calc ∫ x:R3, ‖uh x‖^4
       ≤ (η * M⁻¹) * (64 * (3 * E) ^ (3/2:ℝ)) :=
         hL4.trans (mD_ huh_L2 huh_L6_3 (by positivity) (by positivity))
     _ = _ := by ring
 have hamgm_UD : η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) ≤
     (1 / 2) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) := by
   set A : ℝ := M ^ (-3 / 2:ℝ) * U_inf^2
   set B : ℝ := η * M ^ (1/2:ℝ) * D_M ^ (1/2:ℝ)
   have hAB : A * B = η * M⁻¹ * U_inf^2 * D_M ^ (1/2:ℝ) := by
     dsimp only [A, B]
     have hM1 : M ^ (-3 / 2:ℝ) * M ^ (1/2:ℝ) = M⁻¹ := by
       rw [← rD_ hM, show (-3 / 2:ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
     calc M ^ (-3 / 2:ℝ) * U_inf^2 * (η * M ^ (1/2:ℝ) * D_M ^ (1/2:ℝ))
         = η * (M ^ (-3 / 2:ℝ) * M ^ (1/2:ℝ)) * U_inf^2 * D_M ^ (1/2:ℝ) := by ring
       _ = _ := by rw [hM1]
   have hA2 : A^2 = M ^ (-3:ℤ) * U_inf^4 := by
     dsimp only [A]
     rw [mul_pow, <- rN_ (M ^ (-3 / 2:ℝ)) 2, <- rM_ hM.le,
       show (-3 / 2:ℝ) * ((2:ℕ):ℝ) = (-3:ℤ) by norm_num, Real.rpow_intCast]; ring
   have hB2 : B^2 = η^2 * M * D_M := by
     dsimp only [B]
     rw [mul_pow, mul_pow, <- rN_ (M ^ (1/2:ℝ)) 2, <- rM_ hM.le,
       show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_,
       <- rN_ (D_M ^ (1/2:ℝ)) 2, <- rM_ hDM_nn,
       show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_]
   nlinarith [qN_ (A - B), hAB, hA2, hB2]
 have hdivH_hardy : ∀ x:R3, ∫ y:R3, ‖uh y‖^2 * |w2_ J Rm δ (x - y)| ≤
     8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ) := λ x => by
   refine (u9_ hJ2 hRm hδ uh x).trans ?_
   rw [hRm_eq]
   exact mD_ (mL_ hgrad_uh_r (by norm_num))
     (rL_ (sN_ measurableSet_closedBall λ _ _ => qN_ _) (hDM_bd x) (by norm_num))
     (by positivity) (by positivity)
 have hdivH_hardy' : ∀ x:R3, |divH J Rm δ uh x| ≤ 8 * (3 * E) ^ (1/2:ℝ) * D_M ^ (1/2:ℝ) := λ x => by
   refine (f1_ hJ2 hRm hδ uh x).trans ?_
   rw [hRm_eq]
   exact mD_ (mL_ hgrad_uh_r (by norm_num))
     (rL_ (sN_ measurableSet_closedBall λ _ _ => qN_ _) (hDM_bd x) (by norm_num))
     (by positivity) (by positivity)
 have hH_DM : ∀ k:Fin 3, ∀ x:R3, |z7_ J Rm δ uh k x| ≤ D_M := λ k x => by
   refine (p2_ hJ2 hRm hδ uh k x).trans ?_; rw [hRm_eq]; exact hDM_bd x
 have hH_L2_DM : ∀ k:Fin 3, ∀ x:R3, |z7_ J Rm δ uh k x| ≤ η * M⁻¹ * D_M ^ (1/2:ℝ) := λ k x => by
   have h1 := hH_DM k x
   have h2 : |z7_ J Rm δ uh k x| ≤ (η * M⁻¹)^2 := by
     refine (v7_ hJ2 hRm hδ uh k x).trans (huh_L2_sq.trans_eq ?_)
     rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast, mul_pow, inv_pow]
   have hsq : |z7_ J Rm δ uh k x|^2 ≤ (η * M⁻¹ * D_M ^ (1/2:ℝ))^2 := by
     rw [sq, mul_pow, <- rN_ (D_M ^ (1/2:ℝ)) 2, <- rM_ hDM_nn,
       show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_]
     exact mD_ h2 h1 (aN_ _) (by positivity)
   nlinarith [aN_ (z7_ J Rm δ uh k x), show 0 ≤ η * M⁻¹ * D_M ^ (1/2:ℝ) by positivity]
 rw [k6_ hJ2 hRm hδ hM u]
 set T1 := -(2/3:ℝ) * ∫ x:R3, divH J Rm δ uh x * (‖u x‖^6 - ‖uh x‖^6)
 set T2a := ∫ x:R3, divH J Rm δ uh x * ((z0_ u : C3_) x * starRingEnd ℂ ((ul : C3_) x)).re
 set T2b := 2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * ((z0_ u : C3_) x * starRingEnd ℂ (fderiv ℝ (ul : C3_) x (e3 k))).re
 set T3a := ∫ x:R3, divH J Rm δ uh x * ((z9_ M hM (z0_ u) : C3_) x * starRingEnd ℂ ((uh : C3_) x)).re
 set T3b := 2 * ∑ k:Fin 3, ∫ x:R3, z7_ J Rm δ uh k x * (fderiv ℝ (z9_ M hM (z0_ u) : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x)).re
 have hT1_T2a := h0_ hJ₀ hJ hRm hδ hδM hE hM hRm_eq hε hε1 hη hη1 hU hDM_nn
   hL_cov hρ_eq hD_nn u hUl_inf hD_bd hJ2 hJ1 hgrad_ul huh_L2_sq huh_L6_6 huh_L4_le hamgm_UD hdivH_hardy
 have hT2b := f3_ hRm hδ hE hM hη hη1 hU hDM_nn u hUl_inf hJ2 hgrad_ul huh_L6 hul_L6_3 hamgm_UD hH_DM hH_L2_DM
 obtain ⟨hT3a, hT3b⟩ := i1_ hRm hδ hE hM hRm_eq hη hη1 hU hDM_nn u hUl_inf hJ2
   huh_L2 huh_L6 hul_L6 huh_L6_3 huh_L6_2 hul_L6_3 hul_L6_2 hamgm_UD hdivH_hardy' hH_L2_DM
 have htri : |T1 + T2a + T2b - T3a - T3b| ≤ |T1| + |T2a| + |T2b| + |T3a| + |T3b| := by
   have h1 := abs_sub (T1 + T2a + T2b - T3a) T3b
   have h2 := abs_sub (T1 + T2a + T2b) T3a
   have h3 := abs_add_le (T1 + T2a) T2b
   have h4 := abs_add_le T1 T2a
   linarith
 have h1ε : (1:ℝ) ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
 have hη2_le : η^2 ≤ η := by nlinarith
 have hMD_nn : 0 ≤ M * D_M := by positivity
 have hMU_nn : 0 ≤ M ^ (-3:ℤ) * U_inf^4 := by positivity
 have hUD_le1 : M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M ≤ ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 := by
   have h1 : M ^ (-3:ℤ) * U_inf^4 ≤ ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 := by
     simpa [mul_assoc] using mR_ h1ε hMU_nn
   have h2 : η^2 * M * D_M ≤ ε⁻¹ * η * M * D_M := by
     have h2a : η^2 ≤ ε⁻¹ * η := hη2_le.trans (by simpa using mR_ h1ε hη.le)
     simpa [mul_assoc] using mR_ h2a hMD_nn
   linarith only [h1, h2]
 have hUD_le2 : ε⁻¹ * η^2 * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 ≤ ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 := by
   have h2a : ε⁻¹ * η^2 ≤ ε⁻¹ * η := mL_ hη2_le (by positivity)
   have h2 : ε⁻¹ * η^2 * M * D_M ≤ ε⁻¹ * η * M * D_M := by
     simpa [mul_assoc] using mR_ h2a hMD_nn
   linarith only [h2]
 have hUD_le3 : η * M * D_M ≤ ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 := by
   have h1 : η * M * D_M ≤ ε⁻¹ * η * M * D_M := by
     simpa [mul_assoc] using mR_ h1ε (mN_ hη.le hMD_nn)
   have h2 : 0 ≤ ε⁻¹ * M ^ (-3:ℤ) * U_inf^4 := by positivity
   linarith only [h1, h2]
 have hC1_nn := x6_ (3 / 2)
 have hC2_nn := u3_
 have hC3_nn := q4_
 have hT3a_u : 4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) ≤
     4 * C_Kφ * (3 * E) ^ (1/2:ℝ) * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) :=
   mL_ hUD_le1 (by positivity)
 have hT3b_u : 3 * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) ≤
     3 * j9_ * (5504 * (3 * E) ^ (1/2:ℝ) + 64) * (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) :=
   mL_ hUD_le1 (by positivity)
 have hT2b_u1 : 196608 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (η * M * D_M) ≤
     196608 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) * (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) :=
   mL_ hUD_le3 (by positivity)
 have hT2b_u2 : 3072 * (M ^ (-3:ℤ) * U_inf^4 + η^2 * M * D_M) ≤
     3072 * (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) :=
   mL_ hUD_le1 (by norm_num)
 have hT12_u : (12800 * (3 * E)^2 + 3200) * (ε⁻¹ * η^2 * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) ≤
     (12800 * (3 * E)^2 + 3200) * (ε⁻¹ * η * M * D_M + ε⁻¹ * M ^ (-3:ℤ) * U_inf^4) :=
   mL_ hUD_le2 (by positivity)
 linarith only [htri, hT1_T2a, hT2b, hT3a, hT3b, hT3a_u, hT3b_u, hT2b_u1, hT2b_u2, hT12_u]
lemma o3_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm)
   (uh efS : SC_) :
   Tendsto (λ m:ℕ=>
     ∑ k:Fin 3, ∫ x:R3, z7_ J Rm ((m:ℝ) + 1)⁻¹ uh k x * pBr efS uh k x) atTop
     (𝓝 (∫ x:R3, ∫ y:R3, ‖uh y‖^2 *
       ∑ k:Fin 3, ga J Rm (x - y) k *
         (fderiv ℝ (efS : C3_) x (e3 k) * starRingEnd ℂ ((uh : C3_) x) -
          fderiv ℝ (uh : C3_) x (e3 k) * starRingEnd ℂ ((efS : C3_) x)).re)) := by
 have hpBr_int : ∀ k:Fin 3, Integrable (λ x:R3=> ‖pBr efS uh k x‖) volume := λ k => by
   have h1 := ((schwartzPdc k efS).memLp 2 volume).norm.integrable_mul (uh.memLp 2 volume).norm
   have h2 := ((schwartzPdc k uh).memLp 2 volume).norm.integrable_mul (efS.memLp 2 volume).norm
   refine (h1.add h2).mono'
     ((Complex.continuous_re.comp (((schwartzPdc k efS).continuous.mul (Complex.continuous_conj.comp uh.continuous)).sub
       ((schwartzPdc k uh).continuous.mul (Complex.continuous_conj.comp efS.continuous)))).norm).aestronglyMeasurable
     (aF_ λ x => ?_)
   rw [rQ_ (nN_ _), rA_]
   unfold pBr
   refine (cA_ _).trans ((norm_sub_le _ _).trans_eq ?_)
   simp only [nM_, cC_]; rfl
 have hsum_eq : ∀ m : ℕ,
     (∑ k:Fin 3, ∫ x:R3, z7_ J Rm ((m:ℝ) + 1)⁻¹ uh k x * pBr efS uh k x) =
     ∫ x:R3, ∫ y:R3, ‖uh y‖^2 * ∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x := λ m => by
   have hδ : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
   have hint_k : ∀ k:Fin 3, Integrable (λ x:R3=> z7_ J Rm ((m:ℝ) + 1)⁻¹ uh k x * pBr efS uh k x) volume := λ k => by
     refine ((hpBr_int k).const_mul (∫ y:R3, ‖uh y‖^2)).mono'
       (((w0_ hJ hRm hδ uh k).continuous).mul
         (Complex.continuous_re.comp (((schwartzPdc k efS).continuous.mul (Complex.continuous_conj.comp uh.continuous)).sub
           ((schwartzPdc k uh).continuous.mul (Complex.continuous_conj.comp efS.continuous))))).aestronglyMeasurable
       (aF_ λ x => ?_)
     rw [nM_, rA_]
     exact mR_ (v7_ hJ hRm hδ uh k x) (nN_ _)
   rw [← integral_finsetSum Finset.univ λ k _ => hint_k k]
   refine iG_ (aF_ λ x => ?_)
   have hinner_k : ∀ k:Fin 3, Integrable (λ y:R3=> ‖uh y‖^2 * (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x) volume := λ k => by
     refine ((uh.memLp 2 volume).norm.integrable_sq.const_mul ‖pBr efS uh k x‖).mono'
       ((((uh.continuous.norm.pow 2).mul ((y2_ hJ hRm hδ k).continuous.comp (continuous_const.sub continuous_id))).mul continuous_const)).aestronglyMeasurable
       (aF_ λ y => ?_)
     rw [nM_, nM_, rQ_ (qN_ _), rA_]
     calc ‖uh y‖^2 * |(v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k| * ‖pBr efS uh k x‖
         ≤ ‖uh y‖^2 * 1 * ‖pBr efS uh k x‖ :=
           mR_ (mL_ (x0_ hJ hRm hδ k _) (qN_ _)) (nN_ _)
       _ = _ := by ring
   calc ∑ k:Fin 3, z7_ J Rm ((m:ℝ) + 1)⁻¹ uh k x * pBr efS uh k x
       = ∑ k:Fin 3, ∫ y:R3, ‖uh y‖^2 * (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x :=
         fC_ rfl λ k _ => by unfold z7_; rw [integral_mul_const]
     _ = ∫ y:R3, ∑ k:Fin 3, ‖uh y‖^2 * (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x :=
         (integral_finsetSum Finset.univ λ k _ => hinner_k k).symm
     _ = ∫ y:R3, ‖uh y‖^2 * ∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x :=
         iG_ (aF_ λ y => by dsimp only; rw [Finset.mul_sum]; exact fC_ rfl λ k _ => by ring)
 simp_rw [hsum_eq]
 have hdom_x : Integrable (λ x:R3=> (∫ y:R3, ‖uh y‖^2) * ∑ k:Fin 3, ‖pBr efS uh k x‖) volume :=
   (integrable_finsetSum Finset.univ λ k _ => hpBr_int k).const_mul _
 refine tendsto_integral_of_dominated_convergence (λ x => (∫ y:R3, ‖uh y‖^2) * ∑ k:Fin 3, ‖pBr efS uh k x‖)
   (λ m => ?_) hdom_x (λ m => aF_ λ x => ?_) (aF_ λ x => ?_)
 · have hδ : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
   have hmeas : StronglyMeasurable (λ p : R3 × R3 => ‖uh p.2‖^2 *
       ∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (p.1 - p.2)).ofLp k * pBr efS uh k p.1) :=
     (((uh.continuous.norm.pow 2).comp continuous_snd).mul
       (continuous_finsetSum Finset.univ λ k _ =>
         ((y2_ hJ hRm hδ k).continuous.comp (continuous_fst.sub continuous_snd)).mul
         ((Complex.continuous_re.comp (((schwartzPdc k efS).continuous.mul (Complex.continuous_conj.comp uh.continuous)).sub
           ((schwartzPdc k uh).continuous.mul (Complex.continuous_conj.comp efS.continuous)))).comp continuous_fst))).stronglyMeasurable
   exact hmeas.integral_prod_right'.aestronglyMeasurable
 · have hδ : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
   refine (norm_integral_le_integral_norm _).trans ?_
   have hi_y : Integrable (λ y:R3=> ‖‖uh y‖^2 * ∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x‖) volume :=
     ((uh.memLp 2 volume).norm.integrable_sq.const_mul (∑ k:Fin 3, ‖pBr efS uh k x‖)).mono'
       (((uh.continuous.norm.pow 2).mul (continuous_finsetSum Finset.univ λ k _ =>
         ((y2_ hJ hRm hδ k).continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)).norm).aestronglyMeasurable
       (aF_ λ y => by
         rw [rQ_ (nN_ _), nM_, rQ_ (qN_ _)]
         have hsum_le : ‖∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x‖ ≤ ∑ k:Fin 3, ‖pBr efS uh k x‖ := by
           refine (norm_sum_le _ _).trans (fL_ λ k _ => ?_)
           rw [nM_, rA_]
           exact (mR_ (x0_ hJ hRm hδ k _) (nN_ _)).trans_eq (one_mul _)
         calc ‖uh y‖^2 * ‖∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x‖
             ≤ ‖uh y‖^2 * ∑ k:Fin 3, ‖pBr efS uh k x‖ := mL_ hsum_le (qN_ _)
           _ = _ := mul_comm _ _)
   calc ∫ y:R3, ‖‖uh y‖^2 * ∑ k:Fin 3, (v4_ J Rm ((m:ℝ) + 1)⁻¹ (x - y)).ofLp k * pBr efS uh k x‖
       ≤ ∫ y:R3, ‖uh y‖^2 * ∑ k:Fin 3, ‖pBr efS uh k x‖ := by
         refine integral_mono hi_y ((uh.memLp 2 volume).norm.integrable_sq.mul_const _) λ y => ?_
         rw [nM_, rQ_ (qN_ _)]
         refine mL_ ((norm_sum_le _ _).trans (fL_ λ k _ => ?_)) (qN_ _)
         rw [nM_, rA_]
         exact (mR_ (x0_ hJ hRm hδ k _) (nN_ _)).trans_eq (one_mul _)
     _ = _ := integral_mul_const _ _
 ·
   refine tendsto_integral_of_dominated_convergence (λ y => ‖uh y‖^2 * ∑ k:Fin 3, ‖pBr efS uh k x‖)
     (λ m => by
       have hδ : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
       exact ((uh.continuous.norm.pow 2).mul (continuous_finsetSum Finset.univ λ k _ =>
         ((y2_ hJ hRm hδ k).continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)).aestronglyMeasurable)
     ((uh.memLp 2 volume).norm.integrable_sq.mul_const _)
     (λ m => aF_ λ y => by
       have hδ : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
       rw [nM_, rQ_ (qN_ _)]
       refine mL_ ((norm_sum_le _ _).trans (fL_ λ k _ => ?_)) (qN_ _)
       rw [nM_, rA_]
       exact (mR_ (x0_ hJ hRm hδ k _) (nN_ _)).trans_eq (one_mul _)) ?_
   have hne : ∀ᵐ y : R3 ∂volume, x - y ≠ 0 := by
     have h1 : ∀ᵐ y : R3 ∂volume, y ≠ x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton x
     filter_upwards [h1] with y hy; exact sub_ne_zero.mpr hy.symm
   filter_upwards [hne] with y hne_xy
   refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ λ k _ => ?_)
   exact (i9_ hJ hRm k hne_xy).mul tendsto_const_nhds
end OMA.KV_FLIM_H2
namespace OMA.KV_FLIM_H2
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff
lemma o8_ {l a b M : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
   (s : LocalSchwartzSolution l) (uS : ℝ -> SC_)
   (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : C3_)) :
   ContinuousOn (λ t:ℝ=> ∫ x:R3, ‖(z2_ M hM (uS t)) x‖^4) (Icc a b) := by
 have hF4 : ∀ t ∈ Icc a b, MemLp (z2_ M hM (uS t) : C3_) 4 volume := λ t _ => (z2_ M hM (uS t)).memLp 4 volume
 refine m9_ hF4 λ t₀ ht₀ ε hε => ?_
 obtain ⟨v, hv⟩ := s.C0H1
 have hvc := v.continuous.continuousAt (x := t₀)
 rw [Metric.continuousAt_iff] at hvc
 set C_q : ℝ := (M ^ (-2:ℤ) * (1 / (4 * Real.pi^2)) * 3) ^ (1 / 8:ℝ) *
     ((32 * (1 + C_Kφ^6) * 110592:ℝ) ^ (1/2:ℝ)) ^ (1/4:ℝ) + 1
 have hCq : 0 < C_q := by have := u3_; positivity
 obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_q) (div_pos hε hCq)
 refine ⟨δ, hδ, λ t ht hdist => ?_⟩
 set d : SC_ := uS t - uS t₀
 have hsub : ∀ x:R3, (z2_ M hM (uS t) : C3_) x - (z2_ M hM (uS t₀) : C3_) x =
     (z2_ M hM d : C3_) x := λ x => by
   have hPgt_sub : z2_ M hM (uS t) - z2_ M hM (uS t₀) = z2_ M hM d := (e3_ hM (uS t) (uS t₀)).symm
   rw [← hPgt_sub]; rfl
 simp_rw [hsub]
 have hgrad_d : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (d : C3_) x (e3 j)‖^2 ≤ 3 * dist (v t) (v t₀)^2 := by
   have h1 := fL_ λ j (_ : j ∈ Finset.univ) =>
     t0_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
       (huS_eq t ht) (huS_eq t₀ ht₀) j
   simpa [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
 have hL2_d : ∫ x:R3, ‖(z2_ M hM d) x‖^2 ≤
     (M ^ (-2:ℤ) * (1 / (4 * Real.pi^2)) * 3) * dist (v t) (v t₀)^2 := by
   have h1 := n1_ hM d
   have hsq := pL_ (rP_ (iN_ λ _ => qN_ _) _) h1 2
   rw [← rN_ ((∫ x:R3, ‖(z2_ M hM d) x‖^2) ^ (1/2:ℝ)) 2,
     <- rM_ (iN_ λ _ => qN_ _),
     show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_, mul_pow,
     <- rN_ ((∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (d : C3_) x (e3 j)‖^2) ^ (1/2:ℝ)) 2,
     <- rM_ (fS_ λ _ _ => iN_ λ _ => qN_ _),
     show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, r1_] at hsq
   refine hsq.trans ((mL_ hgrad_d (by positivity)).trans_eq ?_)
   rw [show (-2:ℤ) = -((2:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast]
   field_simp [Real.pi_pos.ne', hM.ne']; ring
 have hL6_d : ∫ x:R3, ‖(z2_ M hM d) x‖^6 ≤
     (32 * (1 + C_Kφ^6) * 110592) * dist (v t) (v t₀)^6 := by
   have hsob := OMA.Energy3D.j0_ (z2_ M hM d)
   have hgp := (n0_ hM d).trans hgrad_d
   have h1 : (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z2_ M hM d : C3_) x (e3 j)‖^2)^3 ≤ (3 * dist (v t) (v t₀)^2)^3 :=
     pL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgp 3
   have h2 : ∫ x:R3, ‖(z2_ M hM d) x‖^6 ≤ 4096 * (27 * dist (v t) (v t₀)^6) :=
     hsob.trans ((mL_ h1 (by norm_num)).trans_eq (by ring))
   have h3 : (4096:ℝ) * 27 ≤ 32 * (1 + C_Kφ^6) * 110592 := by
     have hC : 0 ≤ C_Kφ^6 := pN_ u3_ 6
     nlinarith
   calc ∫ x:R3, ‖(z2_ M hM d) x‖^6
       ≤ (4096 * 27) * dist (v t) (v t₀)^6 := by linarith
     _ ≤ (32 * (1 + C_Kφ^6) * 110592) * dist (v t) (v t₀)^6 :=
         mR_ h3 (pN_ dist_nonneg 6)
 have hL4_d : ∫ x:R3, ‖(z2_ M hM d) x‖^4 ≤
     ((M ^ (-2:ℤ) * (1 / (4 * Real.pi^2)) * 3) ^ (1/2:ℝ) *
       (32 * (1 + C_Kφ^6) * 110592:ℝ) ^ (1/2:ℝ)) * dist (v t) (v t₀)^4 := by
   have hi2 := ((z2_ M hM d).memLp 2 volume).norm.integrable_sq
   have hi6 : Integrable (λ x:R3=> ‖(z2_ M hM d) x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ (z2_ M hM d) (p := 6) (by norm_num)
   have hint4 := h7_ (z2_ M hM d).continuous.aestronglyMeasurable hi2 hi6
   have hr2 := rL_ (iN_ λ _ => qN_ _) hL2_d (by norm_num : (0:ℝ) ≤ 1 / 2)
   have hr6 := rL_ (iN_ λ _ => by positivity) hL6_d (by norm_num : (0:ℝ) ≤ 1 / 2)
   rw [rU_ (by positivity) (qN_ _), <- rN_ (dist (v t) (v t₀)) 2, <- rM_ dist_nonneg,
     show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at hr2
   rw [rU_ (by have := u3_; positivity) (pN_ dist_nonneg 6),
     <- rN_ (dist (v t) (v t₀)) 6, <- rM_ dist_nonneg,
     show ((6:ℕ):ℝ) * (1/2:ℝ) = ((3:ℕ):ℝ) by norm_num, rN_] at hr6
   calc ∫ x:R3, ‖(z2_ M hM d) x‖^4
       ≤ ((M ^ (-2:ℤ) * (1 / (4 * Real.pi^2)) * 3) ^ (1/2:ℝ) * dist (v t) (v t₀)) *
         ((32 * (1 + C_Kφ^6) * 110592:ℝ) ^ (1/2:ℝ) * dist (v t) (v t₀)^3) :=
         hint4.trans (mD_ hr2 hr6 (by positivity) (by positivity))
     _ = _ := by ring
 have hr4 := rL_ (iN_ λ _ => by positivity) hL4_d (by norm_num : (0:ℝ) ≤ 1 / 4)
 rw [rU_ (by have := u3_; positivity) (pN_ dist_nonneg 4),
   rU_ (by positivity) (by have := u3_; positivity),
   <- rM_ (by positivity), show (1/2:ℝ) * (1/4:ℝ) = 1 / 8 by norm_num,
   <- rN_ (dist (v t) (v t₀)) 4, <- rM_ dist_nonneg,
   show ((4:ℕ):ℝ) * (1/4:ℝ) = 1 by norm_num, r1_] at hr4
 have hv_lt : dist (v t) (v t₀) < ε / C_q := hclose (by rwa [Real.dist_eq])
 calc (∫ x:R3, ‖(z2_ M hM d) x‖^4) ^ (1/4:ℝ)
     ≤ (M ^ (-2:ℤ) * (1 / (4 * Real.pi^2)) * 3) ^ (1 / 8:ℝ) *
       ((32 * (1 + C_Kφ^6) * 110592:ℝ) ^ (1/2:ℝ)) ^ (1/4:ℝ) * dist (v t) (v t₀) := hr4
   _ ≤ C_q * dist (v t) (v t₀) := mR_ (by dsimp only [C_q]; linarith) dist_nonneg
   _ < C_q * (ε / C_q) := mul_lt_mul_of_pos_left hv_lt hCq
   _ = ε := by field_simp [hCq.ne']
lemma m3_ {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
   (s : LocalSchwartzSolution l) (uS : ℝ -> SC_)
   (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : C3_)) (k:ℤ) (j:Fin 3) :
   ContinuousOn (λ t:ℝ=> (∫ x:R3, ‖fderiv ℝ (z4_ k (uS t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ)) (Icc a b) := by
 rw [Metric.continuousOn_iff]
 intro t₀ ht₀ ε hε
 obtain ⟨v, hv⟩ := s.C0H1
 have hvc := v.continuous.continuousAt (x := t₀)
 rw [Metric.continuousAt_iff] at hvc
 set c_lip : ℝ := d7_ * (2:ℝ) ^ k + 1
 have hc_pos : 0 < c_lip := by have := i0_; positivity
 obtain ⟨δ, hδ, hclose⟩ := hvc (ε / c_lip) (div_pos hε hc_pos)
 refine ⟨δ, hδ, λ t ht hdist => ?_⟩
 rw [Real.dist_eq]
 have hdiff := h4_ k j (uS t) (uS t₀)
 have hj_le : ∫ x:R3, ‖fderiv ℝ ((uS t - uS t₀ : SC_) : C3_) x (e3 j)‖^2 ≤ dist (v t) (v t₀)^2 :=
   t0_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
     (huS_eq t ht) (huS_eq t₀ ht₀) j
 have hj_sqrt : (∫ x:R3, ‖fderiv ℝ ((uS t - uS t₀ : SC_) : C3_) x (e3 j)‖^2) ^ (1/2:ℝ) ≤ dist (v t) (v t₀) := by
   have h1 := rL_ (iN_ λ _ => qN_ _) hj_le (by positivity : (0:ℝ) ≤ 1 / 2)
   rw [← rN_ _ 2, <- rM_ dist_nonneg] at h1; norm_num at h1; exact h1
 have hv_lt : dist (v t) (v t₀) < ε / c_lip := hclose hdist
 calc |(∫ x:R3, ‖fderiv ℝ (z4_ k (uS t) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ) -
       (∫ x:R3, ‖fderiv ℝ (z4_ k (uS t₀) : C3_) x (e3 j)‖^6) ^ (1/6:ℝ)|
     ≤ d7_ * (2:ℝ) ^ k * dist (v t) (v t₀) :=
       hdiff.trans (mL_ hj_sqrt (mN_ i0_ (by positivity)))
   _ ≤ c_lip * dist (v t) (v t₀) := mR_ (by linarith) dist_nonneg
   _ < c_lip * (ε / c_lip) := mul_lt_mul_of_pos_left hv_lt hc_pos
   _ = ε := by field_simp [hc_pos.ne']
lemma s4_ (f : SC_) :
  (⨆ x:R3, ‖f x‖ₑ) < ⊤ := by
 obtain ⟨C, hC⟩ := f.decay' 0 0
 refine lt_of_le_of_lt (iSup_le λ x => ?_) (ENNReal.ofReal_lt_top (r := max C 0))
 rw [← ofReal_norm_eq_enorm]
 refine oL_ ?_
 have hb : ‖f x‖ ≤ C := by
  have h1 := hC x; change ‖f.toFun x‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using h1
 exact hb.trans (lML_ _ _)
set_option maxHeartbeats 800000 in
lemma l5_ {l a b M ρ : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
   (s : LocalSchwartzSolution l) (uS : ℝ -> SC_)
   (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : C3_)) :
   ContinuousOn (λ t:ℝ=> ⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) (Icc a b) := by
 rw [Metric.continuousOn_iff]
 intro t₀ ht₀ ε hε
 obtain ⟨v, hv⟩ := s.C0H1
 have hvc := v.continuous.continuousAt (x := t₀)
 rw [Metric.continuousAt_iff] at hvc
 set L0 : ℝ := (∫ y:R3, ‖(z2_ M hM (uS t₀)) y‖^2) ^ (1/2:ℝ)
 have hL0_nn : 0 ≤ L0 := rP_ (iN_ λ _ => qN_ _) _
 set C_g : ℝ := (2 * Real.pi * M)⁻¹ * (3:ℝ) ^ (1/2:ℝ)
 have hCg_pos : 0 < C_g := by positivity
 set C_lip : ℝ := (2 * L0 + C_g + 1) * C_g + 1
 have hClip_pos : 0 < C_lip := by positivity
 obtain ⟨δ0, hδ0, hclose⟩ := hvc (min 1 (ε / C_lip)) (lt_min one_pos (div_pos hε hClip_pos))
 refine ⟨δ0, hδ0, λ t ht hdist => ?_⟩
 rw [Real.dist_eq]
 set d : SC_ := uS t - uS t₀
 have hsub : ∀ y:R3, (z2_ M hM (uS t) : C3_) y - (z2_ M hM (uS t₀) : C3_) y =
     (z2_ M hM d : C3_) y := λ y => by
   have h1 : z2_ M hM (uS t) - z2_ M hM (uS t₀) = z2_ M hM d := (e3_ hM (uS t) (uS t₀)).symm
   rw [← h1]; rfl
 have hgrad_d : ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (d : C3_) y (e3 j)‖^2 ≤ 3 * dist (v t) (v t₀)^2 := by
   have h1 := fL_ λ j (_ : j ∈ Finset.univ) =>
     t0_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
       (huS_eq t ht) (huS_eq t₀ ht₀) j
   simpa [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
 have hL2_d : (∫ y:R3, ‖(z2_ M hM d) y‖^2) ^ (1/2:ℝ) ≤ C_g * dist (v t) (v t₀) := by
   refine (n1_ hM d).trans ?_
   have hr := rL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgrad_d (by norm_num : (0:ℝ) ≤ 1 / 2)
   rw [rU_ (by norm_num) (qN_ _), <- rN_ (dist (v t) (v t₀)) 2, <- rM_ dist_nonneg,
     show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at hr
   calc (2 * Real.pi * M)⁻¹ * (∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (d : C3_) y (e3 j)‖^2) ^ (1/2:ℝ)
       ≤ (2 * Real.pi * M)⁻¹ * ((3:ℝ) ^ (1/2:ℝ) * dist (v t) (v t₀)) := mL_ hr (by positivity)
     _ = C_g * dist (v t) (v t₀) := by dsimp only [C_g]; ring
 have hLt_le : (∫ y:R3, ‖(z2_ M hM (uS t)) y‖^2) ^ (1/2:ℝ) ≤ L0 + C_g * dist (v t) (v t₀) := by
   have htri : (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) +
       (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM d) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) := by
     have hpt : ∀ y:R3, ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ ≤
         ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖ + ENNReal.ofReal ‖(z2_ M hM d) y‖ := λ y => by
       rw [← oA_ (nN_ _) (nN_ _)]
       refine oL_ ?_
       have h1 : (z2_ M hM (uS t) : C3_) y = (z2_ M hM (uS t₀) : C3_) y + (z2_ M hM d : C3_) y := by
         rw [← hsub y]; ring
       rw [h1]; exact norm_add_le _ _
     refine (eP_ (lM_ λ y => eP_ (hpt y) (by norm_num)) (by norm_num)).trans ?_
     simpa only [Pi.add_apply, Function.comp_apply, one_div] using ENNReal.lintegral_Lp_add_le
       (mO_ (z2_ M hM (uS t₀)).continuous.norm.measurable).aemeasurable
       (mO_ (z2_ M hM d).continuous.norm.measurable).aemeasurable
       (by norm_num : (1:ℝ) ≤ 2)
   have heq_L2 : ∀ f : SC_, (∫⁻ y:R3, ENNReal.ofReal ‖f y‖ ^ (2:ℝ)) ^ (1/2:ℝ) =
       ENNReal.ofReal ((∫ y:R3, ‖f y‖^2) ^ (1/2:ℝ)) := λ f => by
     rw [← oP2_ (iN_ λ _ => qN_ _) (by norm_num),
       oE_ (f.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
     congr 1; exact lG_ λ y => by rw [oP2_ (nN_ _) (by norm_num), r2_]
   rw [heq_L2, heq_L2, heq_L2, <- oA_ (by positivity) (by positivity)] at htri
   have hreal := (oI_ (by positivity)).mp htri
   linarith
 have hv_lt := hclose hdist
 have hv_lt1 : dist (v t) (v t₀) < 1 := lt_of_lt_of_le hv_lt (min_le_left _ _)
 have hv_lte : dist (v t) (v t₀) < ε / C_lip := lt_of_lt_of_le hv_lt (min_le_right _ _)
 have hdiff_int : ∫ y:R3, |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2| ≤
     (2 * L0 + C_g) * (C_g * dist (v t) (v t₀)) := by
   have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
   have hi_diff : Integrable (λ y:R3=> |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2|) volume :=
     (((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq.sub
       ((z2_ M hM (uS t₀)).memLp 2 volume).norm.integrable_sq).abs
   have hL : ENNReal.ofReal (∫ y:R3, |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2|) ≤
       ENNReal.ofReal ((2 * L0 + C_g) * (C_g * dist (v t) (v t₀))) := by
     rw [oE_ hi_diff (aF_ λ _ => aN_ _)]
     have hpt : ∀ y:R3, ENNReal.ofReal |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2| ≤
         (ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ + ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖) *
           ENNReal.ofReal ‖(z2_ M hM d) y‖ := λ y => by
       rw [← oA_ (nN_ _) (nN_ _), <- oM_ (by positivity)]
       refine oL_ ?_
       have hfac : |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2| =
           (‖(z2_ M hM (uS t)) y‖ + ‖(z2_ M hM (uS t₀)) y‖) *
           |‖(z2_ M hM (uS t)) y‖ - ‖(z2_ M hM (uS t₀)) y‖| := by
         rw [show ‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2 =
           (‖(z2_ M hM (uS t)) y‖ + ‖(z2_ M hM (uS t₀)) y‖) *
           (‖(z2_ M hM (uS t)) y‖ - ‖(z2_ M hM (uS t₀)) y‖) by ring,
           aM_, aO_ (by positivity)]
       rw [hfac]
       refine mL_ ?_ (by positivity)
       rw [← hsub y]; exact abs_norm_sub_norm_le _ _
     have hcs := lH_ volume h22
       ((mO_ (z2_ M hM (uS t)).continuous.norm.measurable).add
         (mO_ (z2_ M hM (uS t₀)).continuous.norm.measurable)).aemeasurable
       (mO_ (z2_ M hM d).continuous.norm.measurable).aemeasurable
     simp only [Pi.mul_apply, Pi.add_apply] at hcs
     have hA : (∫⁻ y:R3, (ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ + ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
         ENNReal.ofReal (2 * L0 + C_g) := by
       have hmink : (∫⁻ y:R3, (ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ + ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
           (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM (uS t)) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) +
           (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM (uS t₀)) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) := by
         simpa only [Pi.add_apply, Function.comp_apply, one_div] using ENNReal.lintegral_Lp_add_le
           (mO_ (z2_ M hM (uS t)).continuous.norm.measurable).aemeasurable
           (mO_ (z2_ M hM (uS t₀)).continuous.norm.measurable).aemeasurable
           (by norm_num : (1:ℝ) ≤ 2)
       have heq_L2 : ∀ f : SC_, (∫⁻ y:R3, ENNReal.ofReal ‖f y‖ ^ (2:ℝ)) ^ (1/2:ℝ) =
           ENNReal.ofReal ((∫ y:R3, ‖f y‖^2) ^ (1/2:ℝ)) := λ f => by
         rw [← oP2_ (iN_ λ _ => qN_ _) (by norm_num),
           oE_ (f.memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
         congr 1; exact lG_ λ y => by rw [oP2_ (nN_ _) (by norm_num), r2_]
       refine hmink.trans ?_
       rw [heq_L2, heq_L2, <- oA_ (by positivity) (by positivity)]
       refine oL_ ?_
       have : C_g * dist (v t) (v t₀) ≤ C_g := by nlinarith
       linarith
     have hB : (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM d) y‖ ^ (2:ℝ)) ^ (1/2:ℝ) ≤
         ENNReal.ofReal (C_g * dist (v t) (v t₀)) := by
       rw [show (∫⁻ y:R3, ENNReal.ofReal ‖(z2_ M hM d) y‖ ^ (2:ℝ)) = ENNReal.ofReal (∫ y:R3, ‖(z2_ M hM d) y‖^2) by
         rw [oE_ ((z2_ M hM d).memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)]
         exact lG_ λ y => by rw [oP2_ (nN_ _) (by norm_num), r2_],
         oP2_ (iN_ λ _ => qN_ _) (by norm_num)]
       exact oL_ hL2_d
     refine (lM_ hpt).trans (hcs.trans ?_)
     exact (mE_ hA hB).trans_eq (oM_ (by positivity)).symm
   exact (oI_ (by positivity)).mp hL
 set err : ℝ := ∫ y:R3, |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2|
 have herr_lt : err < ε := by
   calc err ≤ (2 * L0 + C_g) * (C_g * dist (v t) (v t₀)) := hdiff_int
     _ ≤ C_lip * dist (v t) (v t₀) := by
         have : (2 * L0 + C_g) * C_g ≤ C_lip := by dsimp only [C_lip]; nlinarith
         nlinarith [dist_nonneg (x := v t) (y := v t₀)]
     _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hv_lte hClip_pos
     _ = ε := by field_simp [hClip_pos.ne']
 have hbdd : ∀ s':ℝ, BddAbove (Set.range λ x:R3=> ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS s') : C3_) y‖^2) := λ s' =>
   ⟨∫ y:R3, ‖(z2_ M hM (uS s') : C3_) y‖^2, by
     rintro _ ⟨x, rfl⟩
     exact setIntegral_le_integral ((z2_ M hM (uS s')).memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)⟩
 have hle1 : (⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) ≤
     (⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2) + err := by
   refine ciSup_le λ x => ?_
   have hi1 := ((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq.integrableOn (s := {y : R3 | ‖y - x‖ ≤ ρ})
   have hi2 := ((z2_ M hM (uS t₀)).memLp 2 volume).norm.integrable_sq.integrableOn (s := {y : R3 | ‖y - x‖ ≤ ρ})
   have hid : Integrable (λ y:R3=> |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2|) volume :=
     (((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq.sub
       ((z2_ M hM (uS t₀)).memLp 2 volume).norm.integrable_sq).abs
   have hpt : ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2 ≤
       (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2) + err := by
     have hsub_i : (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) -
         (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2) ≤ err := by
       rw [← integral_sub hi1 hi2]
       have hisub : IntegrableOn (λ y:R3=> ‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2) {y : R3 | ‖y - x‖ ≤ ρ} volume :=
         hi1.sub hi2
       calc ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, (‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2)
           ≤ ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2| :=
             integral_mono hisub hid.integrableOn λ _ => le_abs_self _
         _ ≤ err := setIntegral_le_integral hid (aF_ λ _ => aN_ _)
     linarith
   exact hpt.trans (aL_ (le_ciSup (hbdd t₀) x) le_rfl)
 have hle2 : (⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2) ≤
     (⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) + err := by
   refine ciSup_le λ x => ?_
   have hi1 := ((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq.integrableOn (s := {y : R3 | ‖y - x‖ ≤ ρ})
   have hi2 := ((z2_ M hM (uS t₀)).memLp 2 volume).norm.integrable_sq.integrableOn (s := {y : R3 | ‖y - x‖ ≤ ρ})
   have hid : Integrable (λ y:R3=> |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2|) volume :=
     (((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq.sub
       ((z2_ M hM (uS t₀)).memLp 2 volume).norm.integrable_sq).abs
   have hpt : ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2 ≤
       (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) + err := by
     have hsub_i : (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t₀)) y‖^2) -
         (∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) ≤ err := by
       rw [← integral_sub hi2 hi1]
       have hisub : IntegrableOn (λ y:R3=> ‖(z2_ M hM (uS t₀)) y‖^2 - ‖(z2_ M hM (uS t)) y‖^2) {y : R3 | ‖y - x‖ ≤ ρ} volume :=
         hi2.sub hi1
       calc ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, (‖(z2_ M hM (uS t₀)) y‖^2 - ‖(z2_ M hM (uS t)) y‖^2)
           ≤ ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, |‖(z2_ M hM (uS t)) y‖^2 - ‖(z2_ M hM (uS t₀)) y‖^2| :=
             integral_mono hisub hid.integrableOn λ _ => by rw [abs_sub_comm]; exact le_abs_self _
         _ ≤ err := setIntegral_le_integral hid (aF_ λ _ => aN_ _)
     linarith
   exact hpt.trans (aL_ (le_ciSup (hbdd t) x) le_rfl)
 rw [abs_lt]; constructor <;> linarith
set_option maxHeartbeats 1200000 in
lemma g9_ {l a b M J₀ J Rm : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
   (hJ₀ : 4 ≤ J₀) (hJ : 2 * J₀ ≤ J) (hRm : 0 < Rm)
   (s : LocalSchwartzSolution l) (uS : ℝ -> SC_)
   (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : C3_)) :
   ContinuousOn (λ t:ℝ=>
     ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ Real.exp (J - J₀) * Rm},
       (4/3:ℝ) * la J Rm (x - y) * ‖(z2_ M hM (uS t)) x‖^6 * ‖(z2_ M hM (uS t)) y‖^2) (Icc a b) := by
 set R₀ : ℝ := Real.exp (J - J₀) * Rm
 have hR₀_pos : 0 < R₀ := by positivity
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 have hinv_L2 := w3_ hR₀_pos
 have hla_le : ∀ z:R3, ‖z‖ ≤ R₀ -> 0 ≤ la J Rm z ∧ la J Rm z ≤ 2 / ‖z‖ := λ z hz => by
   constructor
   · exact x9_ hJ₀ hJ hRm hz
   · unfold la; refine dR_ ?_ (nN_ _)
     have har1 : ar J Rm ‖z‖ ≤ 1 := m5_ hJ2 hRm _
     have hsub_nn : 0 ≤ (if ‖z‖ ≤ Rm then (0:ℝ) else
         (J - 1)⁻¹ * Real.smoothTransition (Real.log (‖z‖ / Rm)) * Real.smoothTransition (J - Real.log (‖z‖ / Rm))) := by
       split_ifs; · exact le_rfl
       · exact mN_ (mN_ (inv_nonneg.mpr hJ1.le) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
     linarith
 have hinner_diff : ∀ (f g : SC_) (x:R3),
     ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖f y‖^2 - ‖g y‖^2|) ≤
     ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) *
       ((∫ y:R3, ‖f y‖^4) ^ (1/4:ℝ) + (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)) *
       (∫ y:R3, ‖((f - g : SC_) : C3_) y‖^4) ^ (1/4:ℝ)) := λ f g x => by
   have h22 : (2:ℝ).HolderConjugate 2 := rH_.mpr ⟨by norm_num, by norm_num⟩
   have hpt : ∀ y ∈ {y : R3 | ‖x - y‖ ≤ R₀},
       ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖f y‖^2 - ‖g y‖^2|) ≤
       ENNReal.ofReal (8 / 3:ℝ) * (ENNReal.ofReal (1 / ‖x - y‖) * ENNReal.ofReal |‖f y‖^2 - ‖g y‖^2|) := λ y hy => by
     rw [← oM_ (by positivity), <- oM_ (by norm_num)]
     refine oL_ ?_
     have h1 := (hla_le (x - y) hy).2
     calc (4/3:ℝ) * la J Rm (x - y) * |‖f y‖^2 - ‖g y‖^2|
         ≤ (4/3:ℝ) * (2 / ‖x - y‖) * |‖f y‖^2 - ‖g y‖^2| :=
           mR_ (mL_ h1 (by norm_num)) (aN_ _)
       _ = _ := by ring
   have hS1_m : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} := sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
   have hcs := lH_ (volume.restrict {y : R3 | ‖x - y‖ ≤ R₀}) h22
     (mO_ ((measurable_const (a := (1:ℝ))).div ((continuous_const (y := x)).sub continuous_id).norm.measurable)).aemeasurable
     (mO_ ((f.continuous.norm.pow 2).sub (g.continuous.norm.pow 2)).abs.measurable).aemeasurable
   simp only [Pi.mul_apply] at hcs
   have hA : (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (1 / ‖x - y‖) ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (8 * R₀ ^ (1/2:ℝ)) := by
     have hchg : ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (1 / ‖x - y‖) ^ (2:ℝ) =
         ∫⁻ z in Metric.closedBall (0:R3) R₀, ENNReal.ofReal ((1 / ‖z‖)^2) := by
       have hmp : MeasurePreserving (λ y:R3=> x - y) volume volume := Measure.measurePreserving_sub_left volume x
       have hpre : {y : R3 | ‖x - y‖ ≤ R₀} = (λ y:R3=> x - y) ⁻¹' Metric.closedBall (0:R3) R₀ := by
         ext y; simp [Metric.mem_closedBall, dist_zero_right]
       rw [hpre]
       refine (lG_ λ y => by rw [oP2_ (by positivity) (by norm_num), r2_]).trans ?_
       exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
         (λ z:R3=> ENNReal.ofReal ((1 / ‖z‖)^2)) (Metric.closedBall (0:R3) R₀)
     rw [hchg]
     refine (eP_ hinv_L2 (by norm_num)).trans_eq ?_
     rw [oP2_ (by positivity) (by norm_num), rU_ (by norm_num) hR₀_pos.le,
       show (64:ℝ) ^ (1/2:ℝ) = 8 by rw [show (64:ℝ) = 8^2 by norm_num, <- rN_ 8 2, <- rM_ (by norm_num)]; norm_num]
   have hB : (∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal |‖f y‖^2 - ‖g y‖^2| ^ (2:ℝ)) ^ (1/2:ℝ) ≤
       ENNReal.ofReal (((∫ y:R3, ‖f y‖^4) ^ (1/4:ℝ) + (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)) *
         (∫ y:R3, ‖((f - g : SC_) : C3_) y‖^4) ^ (1/4:ℝ)) := by
     refine (eP_ (setLIntegral_le_lintegral _ _) (by norm_num)).trans ?_
     have hsq_pt : ∀ y:R3, ENNReal.ofReal |‖f y‖^2 - ‖g y‖^2| ^ (2:ℝ) ≤
         (ENNReal.ofReal ‖f y‖ + ENNReal.ofReal ‖g y‖) ^ (2:ℝ) *
           ENNReal.ofReal ‖((f - g : SC_) : C3_) y‖ ^ (2:ℝ) := λ y => by
       rw [← eM_ _ _ (by norm_num)]
       refine eP_ ?_ (by norm_num)
       rw [← oA_ (nN_ _) (nN_ _), <- oM_ (by positivity)]
       refine oL_ ?_
       have hfac : |‖f y‖^2 - ‖g y‖^2| =
           (‖f y‖ + ‖g y‖) * |‖f y‖ - ‖g y‖| := by
         rw [show ‖f y‖^2 - ‖g y‖^2 =
           (‖f y‖ + ‖g y‖) * (‖f y‖ - ‖g y‖) by ring,
           aM_, aO_ (by positivity)]
       rw [hfac]
       exact mL_ (abs_norm_sub_norm_le _ _) (by positivity)
     have hcs4 := lH_ volume h22
       (((mO_ f.continuous.norm.measurable).add
         (mO_ g.continuous.norm.measurable)).pow_const (2:ℝ)).aemeasurable
       ((mO_ (f - g).continuous.norm.measurable).pow_const (2:ℝ)).aemeasurable
     simp only [Pi.mul_apply, Pi.add_apply] at hcs4
     have hL4_eq : ∀ h : SC_, (∫⁻ y:R3, ENNReal.ofReal ‖h y‖ ^ (4:ℝ)) ^ (1/4:ℝ) =
         ENNReal.ofReal ((∫ y:R3, ‖h y‖^4) ^ (1/4:ℝ)) := λ h => by
       have hi4 : Integrable (λ y:R3=> ‖h y‖^4) volume := by
         simpa [Real.rpow_ofNat] using z1_ h (p := 4) (by norm_num)
       rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
         oE_ hi4 (aF_ λ _ => by positivity)]
       congr 1; exact lG_ λ y => by rw [oP2_ (nN_ _) (by norm_num), Real.rpow_ofNat]
     have hB1 : ((∫⁻ y:R3, ((ENNReal.ofReal ‖f y‖ + ENNReal.ofReal ‖g y‖) ^ (2:ℝ)) ^ (2:ℝ)) ^ (1/2:ℝ)) ^ (1/2:ℝ) ≤
         ENNReal.ofReal ((∫ y:R3, ‖f y‖^4) ^ (1/4:ℝ) + (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)) := by
       rw [← eR2_, show (1/2:ℝ) * (1/2:ℝ) = 1 / 4 by norm_num]
       have h4eq : ∫⁻ y:R3, ((ENNReal.ofReal ‖f y‖ + ENNReal.ofReal ‖g y‖) ^ (2:ℝ)) ^ (2:ℝ) =
           ∫⁻ y:R3, (ENNReal.ofReal ‖f y‖ + ENNReal.ofReal ‖g y‖) ^ (4:ℝ) :=
         lG_ λ y => by rw [← eR2_]; norm_num
       rw [h4eq]
       have hmink : (∫⁻ y:R3, (ENNReal.ofReal ‖f y‖ + ENNReal.ofReal ‖g y‖) ^ (4:ℝ)) ^ (1/4:ℝ) ≤
           (∫⁻ y:R3, ENNReal.ofReal ‖f y‖ ^ (4:ℝ)) ^ (1/4:ℝ) +
           (∫⁻ y:R3, ENNReal.ofReal ‖g y‖ ^ (4:ℝ)) ^ (1/4:ℝ) := by
         simpa only [Pi.add_apply, Function.comp_apply, one_div] using ENNReal.lintegral_Lp_add_le
           (mO_ f.continuous.norm.measurable).aemeasurable
           (mO_ g.continuous.norm.measurable).aemeasurable
           (by norm_num : (1:ℝ) ≤ 4)
       exact hmink.trans_eq (by rw [hL4_eq f, hL4_eq g, oA_ (by positivity) (by positivity)])
     have hB2 : ((∫⁻ y:R3, (ENNReal.ofReal ‖((f - g : SC_) : C3_) y‖ ^ (2:ℝ)) ^ (2:ℝ)) ^ (1/2:ℝ)) ^ (1/2:ℝ) =
         ENNReal.ofReal ((∫ y:R3, ‖((f - g : SC_) : C3_) y‖^4) ^ (1/4:ℝ)) := by
       rw [← eR2_, show (1/2:ℝ) * (1/2:ℝ) = 1 / 4 by norm_num]
       have h4eq : ∫⁻ y:R3, (ENNReal.ofReal ‖((f - g : SC_) : C3_) y‖ ^ (2:ℝ)) ^ (2:ℝ) =
           ∫⁻ y:R3, ENNReal.ofReal ‖((f - g : SC_) : C3_) y‖ ^ (4:ℝ) :=
         lG_ λ y => by rw [← eR2_]; norm_num
       rw [h4eq, hL4_eq (f - g)]
     refine (eP_ ((lM_ hsq_pt).trans hcs4) (by norm_num)).trans ?_
     rw [eM_ _ _ (by norm_num)]
     simp only [Function.comp_apply]
     rw [hB2]
     exact (mE_ hB1 le_rfl).trans_eq (oM_ (by positivity)).symm
   calc ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖f y‖^2 - ‖g y‖^2|)
       ≤ ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal (8 / 3:ℝ) *
           (ENNReal.ofReal (1 / ‖x - y‖) * ENNReal.ofReal |‖f y‖^2 - ‖g y‖^2|) :=
         setLIntegral_mono' hS1_m hpt
     _ = ENNReal.ofReal (8 / 3:ℝ) * ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀},
           ENNReal.ofReal (1 / ‖x - y‖) * ENNReal.ofReal |‖f y‖^2 - ‖g y‖^2| :=
         lC_ _ _ oT_
     _ ≤ ENNReal.ofReal (8 / 3:ℝ) * (ENNReal.ofReal (8 * R₀ ^ (1/2:ℝ)) *
           ENNReal.ofReal (((∫ y:R3, ‖f y‖^4) ^ (1/4:ℝ) + (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)) *
             (∫ y:R3, ‖((f - g : SC_) : C3_) y‖^4) ^ (1/4:ℝ))) :=
         mE_ le_rfl (hcs.trans (mE_ hA hB))
     _ = _ := by rw [← oM_ (by positivity), <- oM_ (by norm_num)]; congr 1; ring
 have hinner_bd : ∀ (g : SC_) (x:R3),
     ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖g y‖^2) ≤
     ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (∫ y:R3, ‖g y‖^4) ^ (1/2:ℝ)) := λ g x => by
   have h0 := hinner_diff g 0 x
   simp only [SchwartzMap.zero_apply, norm_zero, zero_pow two_ne_zero, sub_zero,
     zero_pow (by norm_num : 4 ≠ 0), integral_zero, Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0), add_zero] at h0
   have hrew_abs : ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖g y‖^2) =
       ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖g y‖^2|) :=
     lG_ λ y => by rw [aO_ (qN_ _)]
   rw [hrew_abs]
   refine h0.trans_eq ?_
   congr 1
   have h1 : (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ) * (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ) =
       (∫ y:R3, ‖g y‖^4) ^ (1/2:ℝ) := by
     rw [← Real.rpow_add' (iN_ λ _ => by positivity) (by norm_num)]; norm_num
   calc (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ) * (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)
       = (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * ((∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ) * (∫ y:R3, ‖g y‖^4) ^ (1/4:ℝ)) := by ring
     _ = _ := by rw [h1]
 rw [Metric.continuousOn_iff]
 intro t₀ ht₀ ε hε
 obtain ⟨v, hv⟩ := s.C0H1
 have hvc := v.continuous.continuousAt (x := t₀)
 rw [Metric.continuousAt_iff] at hvc
 set g0 : SC_ := z2_ M hM (uS t₀)
 set A6 : ℝ := (∫ x:R3, ‖g0 x‖^6) ^ (1/6:ℝ)
 set A4 : ℝ := (∫ x:R3, ‖g0 x‖^4) ^ (1/4:ℝ)
 set C_s6 : ℝ := 4 * (3:ℝ) ^ (1/2:ℝ)
 set C_s4 : ℝ := ((2 * Real.pi * M)⁻¹ * (3:ℝ) ^ (1/2:ℝ)) ^ (1/4:ℝ) * C_s6 ^ (3 / 4:ℝ)
 set K_lip : ℝ := (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) *
     ((A6 + C_s6)^6 * (2 * A4 + C_s4) * C_s4 + A4^2 * 6 * ((A6 + C_s6)^5 + A6^5) * C_s6) + 1
 have hA6_nn : 0 ≤ A6 := rP_ (iN_ λ _ => by positivity) _
 have hA4_nn : 0 ≤ A4 := rP_ (iN_ λ _ => by positivity) _
 have hCs6_pos : 0 < C_s6 := by positivity
 have hCs4_pos : 0 < C_s4 := by positivity
 have hKlip_pos : 0 < K_lip := by positivity
 obtain ⟨δ0, hδ0, hclose⟩ := hvc (min 1 (ε / K_lip)) (lt_min one_pos (div_pos hε hKlip_pos))
 refine ⟨δ0, hδ0, λ t ht hdist => ?_⟩
 rw [Real.dist_eq]
 set ft : SC_ := z2_ M hM (uS t)
 set d : SC_ := uS t - uS t₀
 have hft_sub : ft - g0 = z2_ M hM d := (e3_ hM (uS t) (uS t₀)).symm
 have hgrad_d : ∑ j:Fin 3, ∫ y:R3, ‖fderiv ℝ (d : C3_) y (e3 j)‖^2 ≤ 3 * dist (v t) (v t₀)^2 := by
   have h1 := fL_ λ j (_ : j ∈ Finset.univ) =>
     t0_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
       (huS_eq t ht) (huS_eq t₀ ht₀) j
   simpa [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
 have hL6_d : (∫ x:R3, ‖((ft - g0 : SC_) : C3_) x‖^6) ^ (1/6:ℝ) ≤ C_s6 * dist (v t) (v t₀) := by
   rw [hft_sub]
   refine (q8_ (z2_ M hM d)).trans ?_
   have hgp := (n0_ hM d).trans hgrad_d
   have hr := rL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgp (by norm_num : (0:ℝ) ≤ 1 / 2)
   rw [rU_ (by norm_num) (qN_ _), <- rN_ (dist (v t) (v t₀)) 2, <- rM_ dist_nonneg,
     show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at hr
   calc 4 * (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z2_ M hM d : C3_) x (e3 j)‖^2) ^ (1/2:ℝ)
       ≤ 4 * ((3:ℝ) ^ (1/2:ℝ) * dist (v t) (v t₀)) := mL_ hr (by norm_num)
     _ = C_s6 * dist (v t) (v t₀) := by dsimp only [C_s6]; ring
 have hL4_d : (∫ x:R3, ‖((ft - g0 : SC_) : C3_) x‖^4) ^ (1/4:ℝ) ≤ C_s4 * dist (v t) (v t₀) := by
   rw [hft_sub]
   have hi2 := ((z2_ M hM d).memLp 2 volume).norm.integrable_sq
   have hi6 : Integrable (λ x:R3=> ‖(z2_ M hM d) x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ (z2_ M hM d) (p := 6) (by norm_num)
   have hL2 : (∫ x:R3, ‖(z2_ M hM d) x‖^2) ^ (1/2:ℝ) ≤
       (2 * Real.pi * M)⁻¹ * ((3:ℝ) ^ (1/2:ℝ) * dist (v t) (v t₀)) := by
     refine (n1_ hM d).trans ?_
     have hr := rL_ (fS_ λ _ _ => iN_ λ _ => qN_ _) hgrad_d (by norm_num : (0:ℝ) ≤ 1 / 2)
     rw [rU_ (by norm_num) (qN_ _), <- rN_ (dist (v t) (v t₀)) 2, <- rM_ dist_nonneg,
       show ((2:ℕ):ℝ) * (1/2:ℝ) = 1 by norm_num, r1_] at hr
     exact mL_ hr (by positivity)
   have hL6_3 : (∫ x:R3, ‖(z2_ M hM d) x‖^6) ^ (1/2:ℝ) ≤ (C_s6 * dist (v t) (v t₀))^3 := by
     have hL6_d' : (∫ x:R3, ‖(z2_ M hM d) x‖^6) ^ (1/6:ℝ) ≤ C_s6 * dist (v t) (v t₀) := by rwa [hft_sub] at hL6_d
     have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) hL6_d' 3
     rwa [← rN_ ((∫ x:R3, ‖(z2_ M hM d) x‖^6) ^ (1/6:ℝ)) 3,
       <- rM_ (iN_ λ _ => by positivity), show (1/6:ℝ) * ((3:ℕ):ℝ) = 1 / 2 by norm_num] at h1
   have h4 := (h7_ (z2_ M hM d).continuous.aestronglyMeasurable hi2 hi6).trans
     (mD_ hL2 hL6_3 (by positivity) (by positivity))
   have hr4 := rL_ (iN_ λ _ => by positivity) h4 (by norm_num : (0:ℝ) ≤ 1 / 4)
   refine hr4.trans_eq ?_
   have hrew : (2 * Real.pi * M)⁻¹ * ((3:ℝ) ^ (1/2:ℝ) * dist (v t) (v t₀)) * (C_s6 * dist (v t) (v t₀))^3 =
       ((2 * Real.pi * M)⁻¹ * (3:ℝ) ^ (1/2:ℝ) * C_s6^3) * dist (v t) (v t₀)^4 := by ring
   rw [hrew, rU_ (by positivity) (pN_ dist_nonneg 4),
     <- rN_ (dist (v t) (v t₀)) 4, <- rM_ dist_nonneg,
     show ((4:ℕ):ℝ) * (1/4:ℝ) = 1 by norm_num, r1_,
     rU_ (by positivity) (by positivity),
     <- rN_ C_s6 3, <- rM_ hCs6_pos.le,
     show ((3:ℕ):ℝ) * (1/4:ℝ) = 3 / 4 by norm_num]
 have hv_lt := hclose hdist
 have hv_lt1 : dist (v t) (v t₀) < 1 := lt_of_lt_of_le hv_lt (min_le_left _ _)
 have hv_lte : dist (v t) (v t₀) < ε / K_lip := lt_of_lt_of_le hv_lt (min_le_right _ _)
 have hft_L6 : (∫ x:R3, ‖ft x‖^6) ^ (1/6:ℝ) ≤ A6 + C_s6 := by
   have hmink : (∫⁻ x:R3, ENNReal.ofReal ‖ft x‖ ^ (6:ℝ)) ^ (1/6:ℝ) ≤
       (∫⁻ x:R3, ENNReal.ofReal ‖g0 x‖ ^ (6:ℝ)) ^ (1/6:ℝ) +
       (∫⁻ x:R3, ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ ^ (6:ℝ)) ^ (1/6:ℝ) := by
     calc (∫⁻ x:R3, ENNReal.ofReal ‖ft x‖ ^ (6:ℝ)) ^ (1/6:ℝ)
         ≤ (∫⁻ x:R3, (ENNReal.ofReal ‖g0 x‖ + ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖) ^ (6:ℝ)) ^ (1/6:ℝ) := by
           refine eP_ (lM_ λ x => eP_ ?_ (by norm_num)) (by norm_num)
           rw [← oA_ (nN_ _) (nN_ _)]
           refine oL_ ?_
           have : (ft : C3_) x = (g0 : C3_) x + ((ft - g0 : SC_) : C3_) x := by simp
           rw [this]; exact norm_add_le _ _
       _ ≤ _ := by
           simpa only [Pi.add_apply, Function.comp_apply, one_div] using ENNReal.lintegral_Lp_add_le
             (mO_ g0.continuous.norm.measurable).aemeasurable
             (mO_ (ft - g0).continuous.norm.measurable).aemeasurable
             (by norm_num : (1:ℝ) ≤ 6)
   have hL6_eq : ∀ h : SC_, (∫⁻ x:R3, ENNReal.ofReal ‖h x‖ ^ (6:ℝ)) ^ (1/6:ℝ) =
       ENNReal.ofReal ((∫ x:R3, ‖h x‖^6) ^ (1/6:ℝ)) := λ h => by
     have hi6 : Integrable (λ x:R3=> ‖h x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ h (p := 6) (by norm_num)
     rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
       oE_ hi6 (aF_ λ _ => by positivity)]
     congr 1; exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), Real.rpow_ofNat]
   rw [hL6_eq ft, hL6_eq g0, hL6_eq (ft - g0), <- oA_ (by positivity) (by positivity)] at hmink
   have hreal := (oI_ (by positivity)).mp hmink
   nlinarith [hL6_d, hv_lt1]
 have hft_L4 : (∫ x:R3, ‖ft x‖^4) ^ (1/4:ℝ) ≤ A4 + C_s4 := by
   have hmink : (∫⁻ x:R3, ENNReal.ofReal ‖ft x‖ ^ (4:ℝ)) ^ (1/4:ℝ) ≤
       (∫⁻ x:R3, ENNReal.ofReal ‖g0 x‖ ^ (4:ℝ)) ^ (1/4:ℝ) +
       (∫⁻ x:R3, ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ ^ (4:ℝ)) ^ (1/4:ℝ) := by
     calc (∫⁻ x:R3, ENNReal.ofReal ‖ft x‖ ^ (4:ℝ)) ^ (1/4:ℝ)
         ≤ (∫⁻ x:R3, (ENNReal.ofReal ‖g0 x‖ + ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖) ^ (4:ℝ)) ^ (1/4:ℝ) := by
           refine eP_ (lM_ λ x => eP_ ?_ (by norm_num)) (by norm_num)
           rw [← oA_ (nN_ _) (nN_ _)]
           refine oL_ ?_
           have : (ft : C3_) x = (g0 : C3_) x + ((ft - g0 : SC_) : C3_) x := by simp
           rw [this]; exact norm_add_le _ _
       _ ≤ _ := by
           simpa only [Pi.add_apply, Function.comp_apply, one_div] using ENNReal.lintegral_Lp_add_le
             (mO_ g0.continuous.norm.measurable).aemeasurable
             (mO_ (ft - g0).continuous.norm.measurable).aemeasurable
             (by norm_num : (1:ℝ) ≤ 4)
   have hL4_eq : ∀ h : SC_, (∫⁻ x:R3, ENNReal.ofReal ‖h x‖ ^ (4:ℝ)) ^ (1/4:ℝ) =
       ENNReal.ofReal ((∫ x:R3, ‖h x‖^4) ^ (1/4:ℝ)) := λ h => by
     have hi4 : Integrable (λ x:R3=> ‖h x‖^4) volume := by
       simpa [Real.rpow_ofNat] using z1_ h (p := 4) (by norm_num)
     rw [← oP2_ (iN_ λ _ => by positivity) (by norm_num),
       oE_ hi4 (aF_ λ _ => by positivity)]
     congr 1; exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), Real.rpow_ofNat]
   rw [hL4_eq ft, hL4_eq g0, hL4_eq (ft - g0), <- oA_ (by positivity) (by positivity)] at hmink
   have hreal := (oI_ (by positivity)).mp hmink
   nlinarith [hL4_d, hv_lt1]
 have hft_L6_6 : ∫ x:R3, ‖ft x‖^6 ≤ (A6 + C_s6)^6 := by
   have h1 := pL_ (rP_ (iN_ λ _ => by positivity) _) hft_L6 6
   rwa [← rN_ ((∫ x:R3, ‖ft x‖^6) ^ (1/6:ℝ)) 6,
     <- rM_ (iN_ λ _ => by positivity), show (1/6:ℝ) * ((6:ℕ):ℝ) = 1 by norm_num, r1_] at h1
 have hBI_int : ∀ h : SC_,
     (∀ x:R3, IntegrableOn (λ y:R3=> (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2)
       {y : R3 | ‖x - y‖ ≤ R₀} volume) ∧
     Integrable (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
       (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) volume := λ h => by
   have hla_m : Measurable (la J Rm) := n4_ hJ2 hRm
   have h1 : ∀ x:R3, IntegrableOn (λ y:R3=> (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2)
       {y : R3 | ‖x - y‖ ≤ R₀} volume := λ x => by
     have hS1 : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} :=
       sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
     refine ⟨((((measurable_const.mul (hla_m.comp (continuous_const.sub continuous_id).measurable)).mul measurable_const).mul
         (h.continuous.norm.pow 2).measurable).aestronglyMeasurable), ?_⟩
     rw [hasFiniteIntegral_iff_ofReal (by
       exact Eventually.mono (ae_restrict_mem hS1) λ y hy => by have := (hla_le (x - y) hy).1; positivity)]
     have hpull : ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) =
         ENNReal.ofReal (‖h x‖^6) * ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖h y‖^2) := by
       rw [← lC_ _ _ oT_]
       exact setLIntegral_congr_fun hS1 λ y hy => by
         have := (hla_le (x - y) hy).1; rw [← oM_ (by positivity)]; congr 1; ring
     rw [hpull]
     exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (hinner_bd h x) ENNReal.ofReal_lt_top)
   refine ⟨h1, ?_⟩
   have hi6 : Integrable (λ x:R3=> ‖h x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ h (p := 6) (by norm_num)
   have hsm_out : StronglyMeasurable (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
       (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) := by
     have heq : (λ x:R3=> ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
         (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) =
         λ x:R3=> ∫ y:R3, Set.indicator {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀}
           (λ p : R3 × R3 => (4/3:ℝ) * la J Rm (p.1 - p.2) * ‖h p.1‖^6 * ‖h p.2‖^2) (x, y) := by
       ext x
       have hS1 : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} :=
         sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
       rw [← integral_indicator hS1]
       refine iG_ (aF_ λ y => ?_)
       dsimp only
       by_cases hmem : ‖x - y‖ ≤ R₀
       · rw [Set.indicator_of_mem (show y ∈ {y : R3 | ‖x - y‖ ≤ R₀} from hmem), Set.indicator_of_mem (show (x, y) ∈ {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀} from hmem)]
       · rw [Set.indicator_of_notMem (show y ∉ {y : R3 | ‖x - y‖ ≤ R₀} from hmem), Set.indicator_of_notMem (show (x, y) ∉ {p : R3 × R3 | ‖p.1 - p.2‖ ≤ R₀} from hmem)]
     rw [heq]
     exact ((((measurable_const.mul (hla_m.comp (continuous_fst.sub continuous_snd).measurable)).mul
       ((h.continuous.norm.pow 6).comp continuous_fst).measurable).mul
       ((h.continuous.norm.pow 2).comp continuous_snd).measurable).indicator
       (sP_ (continuous_fst.sub continuous_snd).norm.measurable measurable_const) |>.stronglyMeasurable).integral_prod_right'
   refine (hi6.const_mul ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (∫ y:R3, ‖h y‖^4) ^ (1/2:ℝ))).mono'
     hsm_out.aestronglyMeasurable (aF_ λ x => ?_)
   have hS1 : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} :=
     sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
   have hnn : 0 ≤ ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2 :=
     sN_ hS1 λ y hy => by have := (hla_le (x - y) hy).1; positivity
   rw [rQ_ hnn]
   have hL : ENNReal.ofReal (∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) ≤
       ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (∫ y:R3, ‖h y‖^4) ^ (1/2:ℝ) * ‖h x‖^6) := by
     rw [oE_ (h1 x) (by
       exact Eventually.mono (ae_restrict_mem hS1) λ y hy => by have := (hla_le (x - y) hy).1; positivity)]
     have hpull : ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖h x‖^6 * ‖h y‖^2) =
         ENNReal.ofReal (‖h x‖^6) * ∫⁻ y in {y : R3 | ‖x - y‖ ≤ R₀}, ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖h y‖^2) := by
       rw [← lC_ _ _ oT_]
       exact setLIntegral_congr_fun hS1 λ y hy => by
         have := (hla_le (x - y) hy).1; rw [← oM_ (by positivity)]; congr 1; ring
     rw [hpull]
     refine (mE_ le_rfl (hinner_bd h x)).trans_eq ?_
     rw [← oM_ (by positivity)]; congr 1; ring
   exact (oI_ (by positivity)).mp hL
 have hdiff_6 : ∫⁻ x:R3, ENNReal.ofReal |‖ft x‖^6 - ‖g0 x‖^6| ≤
     ENNReal.ofReal (6 * ((A6 + C_s6)^5 + A6^5) * (C_s6 * dist (v t) (v t₀))) := by
   have h65_6 : (6 / 5:ℝ).HolderConjugate 6 := rH_.mpr ⟨by norm_num, by norm_num⟩
   have hpt : ∀ x:R3, ENNReal.ofReal |‖ft x‖^6 - ‖g0 x‖^6| ≤
       ENNReal.ofReal 6 * (ENNReal.ofReal (‖ft x‖^5) * ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ +
         ENNReal.ofReal (‖g0 x‖^5) * ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖) := λ x => by
     rw [← add_mul, <- oA_ (by positivity) (by positivity), <- oM_ (by positivity), <- oM_ (by norm_num)]
     refine oL_ ?_
     set a := ‖ft x‖; set b := ‖g0 x‖
     have ha' : 0 ≤ a := nN_ _
     have hb' : 0 ≤ b := nN_ _
     have hfac : a^6 - b^6 = (a - b) * (a^5 + a^4 * b + a^3 * b^2 + a^2 * b^3 + a * b^4 + b^5) := by ring
     have hsum5 : a^5 + a^4 * b + a^3 * b^2 + a^2 * b^3 + a * b^4 + b^5 ≤ 6 * (a^5 + b^5) := by
       rcases le_total a b with h | h
       · have h1 : a^4 * b ≤ b^5 := (mR_ (pL_ ha' h 4) hb').trans_eq (by ring)
         have h2 : a^3 * b^2 ≤ b^5 := (mR_ (pL_ ha' h 3) (qN_ b)).trans_eq (by ring)
         have h3 : a^2 * b^3 ≤ b^5 := (mR_ (pL_ ha' h 2) (pN_ hb' 3)).trans_eq (by ring)
         have h4 : a * b^4 ≤ b^5 := (mR_ h (pN_ hb' 4)).trans_eq (by ring)
         have h5' : a^5 ≤ b^5 := pL_ ha' h 5
         linarith only [h1, h2, h3, h4, h5', pN_ ha' 5]
       · have h1 : a^4 * b ≤ a^5 := (mL_ h (pN_ ha' 4)).trans_eq (by ring)
         have h2 : a^3 * b^2 ≤ a^5 := (mL_ (pL_ hb' h 2) (pN_ ha' 3)).trans_eq (by ring)
         have h3 : a^2 * b^3 ≤ a^5 := (mL_ (pL_ hb' h 3) (qN_ a)).trans_eq (by ring)
         have h4 : a * b^4 ≤ a^5 := (mL_ (pL_ hb' h 4) ha').trans_eq (by ring)
         have h5' : b^5 ≤ a^5 := pL_ hb' h 5
         linarith only [h1, h2, h3, h4, h5', pN_ hb' 5]
     have hsum5_nn : 0 ≤ a^5 + a^4 * b + a^3 * b^2 + a^2 * b^3 + a * b^4 + b^5 := by positivity
     rw [hfac, aM_, aO_ hsum5_nn]
     have hdiff_n : |a - b| ≤ ‖((ft - g0 : SC_) : C3_) x‖ := abs_norm_sub_norm_le _ _
     calc |a - b| * (a^5 + a^4 * b + a^3 * b^2 + a^2 * b^3 + a * b^4 + b^5)
         ≤ ‖((ft - g0 : SC_) : C3_) x‖ * (6 * (a^5 + b^5)) :=
           mD_ hdiff_n hsum5 hsum5_nn (nN_ _)
       _ = 6 * ((a^5 + b^5) * ‖((ft - g0 : SC_) : C3_) x‖) := by ring
   have hho : ∀ (h : SC_) {B : ℝ}, 0 ≤ B -> (∫ x:R3, ‖h x‖^6) ^ (1/6:ℝ) ≤ B →
       ∫⁻ x:R3, ENNReal.ofReal (‖h x‖^5) * ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ ≤
       ENNReal.ofReal (B^5 * (C_s6 * dist (v t) (v t₀))) := λ h B hB hBd => by
     have hc := lH_ volume h65_6
       (mO_ (h.continuous.norm.pow 5).measurable).aemeasurable
       (mO_ (ft - g0).continuous.norm.measurable).aemeasurable
     simp only [Pi.mul_apply] at hc
     have hi6h : Integrable (λ x:R3=> ‖h x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ h (p := 6) (by norm_num)
     have hi6d : Integrable (λ x:R3=> ‖((ft - g0 : SC_) : C3_) x‖^6) volume := by
       simpa [Real.rpow_ofNat] using z1_ (ft - g0) (p := 6) (by norm_num)
     have hA : (∫⁻ x:R3, ENNReal.ofReal (‖h x‖^5) ^ (6 / 5:ℝ)) ^ (1 / (6 / 5:ℝ)) ≤ ENNReal.ofReal (B^5) := by
       rw [show (1:ℝ) / (6 / 5:ℝ) = 5 / 6 by norm_num,
         show (∫⁻ x:R3, ENNReal.ofReal (‖h x‖^5) ^ (6 / 5:ℝ)) = ENNReal.ofReal (∫ x:R3, ‖h x‖^6) by
           rw [oE_ hi6h (aF_ λ _ => by positivity)]
           exact lG_ λ x => by
             rw [oP2_ (by positivity) (by norm_num), <- rN_ _ 5,
               <- rM_ (nN_ _), show ((5:ℕ):ℝ) * (6 / 5:ℝ) = ((6:ℕ):ℝ) by norm_num, rN_],
         oP2_ (iN_ λ _ => by positivity) (by norm_num)]
       refine oL_ ?_
       have h5 := pL_ (rP_ (iN_ λ _ => by positivity) _) hBd 5
       rwa [← rN_ ((∫ x:R3, ‖h x‖^6) ^ (1/6:ℝ)) 5,
         <- rM_ (iN_ λ _ => by positivity), show (1/6:ℝ) * ((5:ℕ):ℝ) = 5 / 6 by norm_num] at h5
     have hB' : (∫⁻ x:R3, ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ ^ (6:ℝ)) ^ (1/6:ℝ) ≤
         ENNReal.ofReal (C_s6 * dist (v t) (v t₀)) := by
       rw [show (∫⁻ x:R3, ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖ ^ (6:ℝ)) =
           ENNReal.ofReal (∫ x:R3, ‖((ft - g0 : SC_) : C3_) x‖^6) by
           rw [oE_ hi6d (aF_ λ _ => by positivity)]
           exact lG_ λ x => by rw [oP2_ (nN_ _) (by norm_num), Real.rpow_ofNat],
         oP2_ (iN_ λ _ => by positivity) (by norm_num)]
       exact oL_ hL6_d
     exact (hc.trans (mE_ hA hB')).trans_eq (oM_ (by positivity)).symm
   have hm1 : Measurable (λ x:R3=> ENNReal.ofReal (‖ft x‖^5) * ENNReal.ofReal ‖((ft - g0 : SC_) : C3_) x‖) :=
     (mO_ (ft.continuous.norm.pow 5).measurable).mul
       (mO_ (ft - g0).continuous.norm.measurable)
   refine (lM_ hpt).trans ?_
   rw [lC_ _ _ oT_, lintegral_add_left hm1]
   refine (mE_ le_rfl (aL_ (hho ft (by positivity) hft_L6) (hho g0 hA6_nn le_rfl))).trans_eq ?_
   rw [← oA_ (by positivity) (by positivity), <- oM_ (by norm_num)]; congr 1; ring
 have hL : ENNReal.ofReal |(∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖ft x‖^6 * ‖ft y‖^2) -
       (∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖g0 x‖^6 * ‖g0 y‖^2)| ≤
     ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) *
       ((A6 + C_s6)^6 * (2 * A4 + C_s4) * C_s4 + A4^2 * 6 * ((A6 + C_s6)^5 + A6^5) * C_s6) * dist (v t) (v t₀)) := by
   rw [← integral_sub (hBI_int ft).2 (hBI_int g0).2]
   refine (z6_ _).trans ?_
   have hpt_x : ∀ x:R3, ENNReal.ofReal |(∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖ft x‖^6 * ‖ft y‖^2) -
         (∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖g0 x‖^6 * ‖g0 y‖^2)| ≤
       ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (2 * A4 + C_s4) * (C_s4 * dist (v t) (v t₀))) * ENNReal.ofReal (‖ft x‖^6) +
       ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * A4^2) * ENNReal.ofReal |‖ft x‖^6 - ‖g0 x‖^6| := λ x => by
     rw [← integral_sub ((hBI_int ft).1 x) ((hBI_int g0).1 x)]
     refine (z6_ _).trans ?_
     have hS1_m : MeasurableSet {y : R3 | ‖x - y‖ ≤ R₀} := sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const
     have hpt_y : ∀ y ∈ {y : R3 | ‖x - y‖ ≤ R₀},
         ENNReal.ofReal |(4/3:ℝ) * la J Rm (x - y) * ‖ft x‖^6 * ‖ft y‖^2 -
           (4/3:ℝ) * la J Rm (x - y) * ‖g0 x‖^6 * ‖g0 y‖^2| ≤
         ENNReal.ofReal (‖ft x‖^6) * ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖ft y‖^2 - ‖g0 y‖^2|) +
         ENNReal.ofReal |‖ft x‖^6 - ‖g0 x‖^6| * ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * ‖g0 y‖^2) := λ y hy => by
       have hla_nn := (hla_le (x - y) hy).1
       rw [← oM_ (by positivity), <- oM_ (aN_ _), <- oA_ (by positivity) (by positivity)]
       refine oL_ ?_
       have hrew : (4/3:ℝ) * la J Rm (x - y) * ‖ft x‖^6 * ‖ft y‖^2 -
           (4/3:ℝ) * la J Rm (x - y) * ‖g0 x‖^6 * ‖g0 y‖^2 =
           ‖ft x‖^6 * ((4/3:ℝ) * la J Rm (x - y) * (‖ft y‖^2 - ‖g0 y‖^2)) +
           (‖ft x‖^6 - ‖g0 x‖^6) * ((4/3:ℝ) * la J Rm (x - y) * ‖g0 y‖^2) := by ring
       rw [hrew]
       refine (abs_add_le _ _).trans ?_
       rw [aM_, aO_ (by positivity : 0 ≤ ‖ft x‖^6),
         aM_, aO_ (by positivity : 0 ≤ (4/3:ℝ) * la J Rm (x - y)),
         aM_, aO_ (by positivity : 0 ≤ (4/3:ℝ) * la J Rm (x - y) * ‖g0 y‖^2)]
     have hla_m : Measurable (la J Rm) := n4_ hJ2 hRm
     have hm_y1 : Measurable (λ y:R3=> ENNReal.ofReal (‖ft x‖^6) *
         ENNReal.ofReal ((4/3:ℝ) * la J Rm (x - y) * |‖ft y‖^2 - ‖g0 y‖^2|)) :=
       measurable_const.mul (mO_
         ((measurable_const.mul (hla_m.comp (continuous_const.sub continuous_id).measurable)).mul
           ((ft.continuous.norm.pow 2).sub (g0.continuous.norm.pow 2)).abs.measurable))
     refine (setLIntegral_mono' hS1_m hpt_y).trans ?_
     rw [lintegral_add_left hm_y1, lC_ _ _ oT_, lC_ _ _ oT_]
     refine aL_ ?_ ?_
     · rw [mul_comm]
       refine mE_ ((hinner_diff ft g0 x).trans (oL_ ?_)) le_rfl
       have h1 : (∫ y:R3, ‖ft y‖^4) ^ (1/4:ℝ) + A4 ≤ 2 * A4 + C_s4 := by linarith
       calc (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * ((∫ y:R3, ‖ft y‖^4) ^ (1/4:ℝ) + A4) *
             (∫ y:R3, ‖((ft - g0 : SC_) : C3_) y‖^4) ^ (1/4:ℝ)
           ≤ (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (2 * A4 + C_s4) * (C_s4 * dist (v t) (v t₀)) :=
             mD_ (mL_ h1 (by positivity)) hL4_d (by positivity) (by positivity)
         _ = _ := by ring
     · rw [mul_comm]
       refine mE_ ((hinner_bd g0 x).trans_eq ?_) le_rfl
       congr 2
       dsimp only [A4]
       rw [← rN_ ((∫ y:R3, ‖g0 y‖^4) ^ (1/4:ℝ)) 2,
         <- rM_ (iN_ λ _ => by positivity)]; norm_num
   have hm_x1 : Measurable (λ x:R3=> ENNReal.ofReal ((64 / 3:ℝ) * R₀ ^ (1/2:ℝ) * (2 * A4 + C_s4) * (C_s4 * dist (v t) (v t₀))) *
       ENNReal.ofReal (‖ft x‖^6)) :=
     measurable_const.mul (mO_ (ft.continuous.norm.pow 6).measurable)
   have hi6ft : Integrable (λ x:R3=> ‖ft x‖^6) volume := by
     simpa [Real.rpow_ofNat] using z1_ ft (p := 6) (by norm_num)
   refine (lM_ hpt_x).trans ?_
   rw [lintegral_add_left hm_x1, lC_ _ _ oT_, lC_ _ _ oT_,
     <- oE_ hi6ft (aF_ λ _ => by positivity)]
   refine (aL_ (mE_ le_rfl (oL_ hft_L6_6)) (mE_ le_rfl hdiff_6)).trans_eq ?_
   rw [← oM_ (by positivity), <- oM_ (by positivity), <- oA_ (by positivity) (by positivity)]
   congr 1; ring
 have hreal := (oI_ (by positivity)).mp hL
 calc |(∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖ft x‖^6 * ‖ft y‖^2) -
       (∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ R₀}, (4/3:ℝ) * la J Rm (x - y) * ‖g0 x‖^6 * ‖g0 y‖^2)|
     ≤ (64 / 3:ℝ) * R₀ ^ (1/2:ℝ) *
         ((A6 + C_s6)^6 * (2 * A4 + C_s4) * C_s4 + A4^2 * 6 * ((A6 + C_s6)^5 + A6^5) * C_s6) * dist (v t) (v t₀) := hreal
   _ ≤ K_lip * dist (v t) (v t₀) := mR_ (by dsimp only [K_lip]; linarith) dist_nonneg
   _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hv_lte hKlip_pos
   _ = ε := by field_simp [hKlip_pos.ne']
end OMA.KV_FLIM_H2
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3 OMA.KV_FLIM_H2
open scoped ENNReal NNReal BigOperators ContDiff
set_option maxHeartbeats 1600000 in
theorem OMA.solution :
   OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
 intro E C_L C_DD hE hCL hCDD
 set C_uh4 : ℝ := (32 * t5_ 2 + 6 * (2:ℝ) ^ (3/2:ℝ) * g3_) * (64 * (3 * E) ^ (3/2:ℝ) + 5504 * (3 * E))
 set C_err : ℝ := 12800 * (3 * E)^2 + 6272 + 196608 * t5_ (3 / 2) * (3 * E) ^ (5/2:ℝ) +
     (4 * C_Kφ * (3 * E) ^ (1/2:ℝ) + 3 * j9_) * (5504 * (3 * E) ^ (1/2:ℝ) + 64)
 have hCuh4_nn : 0 ≤ C_uh4 := by have := x6_ 2; have := o7_; positivity
 have hCerr_nn : 0 ≤ C_err := by
   have := x6_ (3 / 2); have := u3_; have := q4_; positivity
 set C_2 : ℝ := 2 * (75 + 6553600 * (3 * E)^3 * C_DD + C_uh4 + C_err * (C_DD + w4_ * C_L)) + 1
 refine ⟨C_2, by have := t6_; positivity, ?_⟩
 intro l hl s a b K ha hab hb hK hEall n J₀ J ε η hJ₀ hJ hε hε1 hη hη1
 dsimp only
 intro hsmall_raw hLTS_raw hDD_raw
 set I := Icc a b
 set M : ℝ := (2:ℝ) ^ n
 have hM : 0 < M := by positivity
 set Rm : ℝ := (Real.exp J * M)⁻¹
 have hRm : 0 < Rm := by positivity
 have hJ2 : 2 ≤ J := by linarith
 have hJ1 : 0 < J - 1 := by linarith
 have hRm_eq : Real.exp J * Rm = M⁻¹ := by
   dsimp only [Rm]; rw [mul_inv, <- mul_assoc, mul_inv_cancel₀ (Real.exp_pos J).ne', one_mul]
 classical
 let uS : ℝ -> SC_ := λ t => if ht : t ∈ Icc (-l) l then (s.schwartz t ht).choose else 0
 have huS_eq : ∀ t ∈ I, s.u t = (uS t : C3_) := λ t ht => by
   have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
   dsimp only [uS]; rw [dif_pos htl]; exact (s.schwartz t htl).choose_spec
 have hPgt_eq : ∀ t ∈ I, fourierInv (λ ξ:R3=>
     ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) =
     (z2_ M hM (uS t) : C3_) := λ t ht => by
   ext x; rw [huS_eq t ht]; exact (m7_ hM (uS t) x).symm
 have hPdy_eq : ∀ k : ℤ, ∀ t ∈ I, fourierInv (λ ξ:R3=>
     ((Real.smoothTransition ((4 - ‖((2:ℝ) ^ k)⁻¹ • ξ‖^2) / 3) -
       Real.smoothTransition ((4 - ‖((2:ℝ) ^ (k - 1))⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) =
     (z4_ k (uS t) : C3_) := λ k t ht => by
   ext x; rw [huS_eq t ht]; exact (h6_ k (uS t) x).symm
 have hSub_eq : ∀ t ∈ I, (λ y:R3=> s.u t y -
     fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) y) =
     (z9_ M hM (uS t) : C3_) := λ t ht => by
   ext y; rw [hPgt_eq t ht, huS_eq t ht]
   have h1 := p3_ hM (uS t) y; linear_combination -h1
 set R₀ : ℝ := Real.exp (J - J₀) * Rm
 have hR₀_pos : 0 < R₀ := by positivity
 have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
 set L_tail : ℕ := Nat.ceil (J₀ / Real.log 2)
 have hL_cov : M⁻¹ ≤ (2:ℝ) ^ L_tail * R₀ := by
   have h1 : J₀ / Real.log 2 ≤ (L_tail:ℝ) := Nat.le_ceil _
   have h2 : J₀ ≤ (L_tail:ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
   have h3 : Real.exp J₀ ≤ (2:ℝ) ^ L_tail := by
     have hR : Real.exp ((L_tail:ℝ) * Real.log 2) = (2:ℝ) ^ L_tail := by
       rw [mul_comm, <- Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), rN_]
     rw [← hR]; exact Real.exp_le_exp.mpr h2
   have hM_eq : M⁻¹ = Real.exp J₀ * R₀ := by
     dsimp only [R₀]; rw [← hRm_eq, <- mul_assoc, <- Real.exp_add]; congr 2; ring
   rw [hM_eq]; exact mR_ h3 hR₀_pos.le
 have hL_le : (L_tail:ℝ) ≤ 2 * J₀ := by
   have hlt : (L_tail:ℝ) < J₀ / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
   have hlog2_gt : (2/3:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
   have hdiv : J₀ / Real.log 2 < (3/2:ℝ) * J₀ := by
     rw [div_lt_iff₀ hlog2]; nlinarith
   linarith
 let ρ_seq : ℕ -> ℝ := λ m => min M⁻¹ ((2:ℝ) ^ (m + 1) * R₀)
 have hρ_pos : ∀ m : ℕ, 0 < ρ_seq m := λ m => lt_min (by positivity) (by positivity)
 have hρ_le : ∀ m : ℕ, ρ_seq m ≤ M⁻¹ := λ m => min_le_left _ _
 let D_rho : ℝ -> ℝ -> ℝ := λ ρ t => ⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2
 let D_M : ℝ -> ℝ := D_rho M⁻¹
 let D_seq : ℕ -> ℝ -> ℝ := λ m t => D_rho (ρ_seq m) t
 let U_inf : ℝ -> ℝ := λ t => (⨆ x:R3, ‖(z9_ M hM (uS t)) x‖ₑ).toReal
 let BI_t : ℝ -> ℝ := λ t => ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ R₀},
   (4/3:ℝ) * la J Rm (x - y) * ‖(z2_ M hM (uS t)) x‖^6 * ‖(z2_ M hM (uS t)) y‖^2
 let uh4 : ℝ -> ℝ := λ t => ∫ x:R3, ‖(z2_ M hM (uS t)) x‖^4
 have hD_nn : ∀ ρ t, 0 ≤ D_rho ρ t := λ ρ t => by
   have hbdd : BddAbove (Set.range λ x:R3=> ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) :=
     ⟨∫ y:R3, ‖(z2_ M hM (uS t)) y‖^2, by
       rintro _ ⟨x, rfl⟩; exact setIntegral_le_integral ((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)⟩
   exact le_trans (sN_ (sP_ (continuous_id.sub continuous_const).norm.measurable measurable_const) λ _ _ => qN_ _)
     (le_ciSup hbdd (0:R3))
 have hD_bd : ∀ ρ t x, ∫ y in Metric.closedBall x ρ, ‖(z2_ M hM (uS t)) y‖^2 ≤ D_rho ρ t := λ ρ t x => by
   have hbdd : BddAbove (Set.range λ z:R3=> ∫ y in {y : R3 | ‖y - z‖ ≤ ρ}, ‖(z2_ M hM (uS t)) y‖^2) :=
     ⟨∫ y:R3, ‖(z2_ M hM (uS t)) y‖^2, by
       rintro _ ⟨z, rfl⟩; exact setIntegral_le_integral ((z2_ M hM (uS t)).memLp 2 volume).norm.integrable_sq (aF_ λ _ => qN_ _)⟩
   have hset : Metric.closedBall x ρ = {y : R3 | ‖y - x‖ ≤ ρ} := by ext y; simp [Metric.mem_closedBall, dist_eq_norm]
   rw [hset]; exact le_ciSup hbdd x
 let G : ℝ -> ℝ := λ t =>
   ∫ x:R3, ∫ y:R3,
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) y‖^2 *
     ∑ k:Fin 3, (ga J Rm (x - y)).ofLp k *
       (fderiv ℝ (λ x => fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) *
           fourier (λ z => ((‖s.u t z‖^4:ℝ) : ℂ) * s.u t z) ξ) x -
         ((‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^4:ℝ) : ℂ) *
           fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x) x (e3 k) *
         star (fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x) -
        fderiv ℝ (fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ)) x (e3 k) *
         star (fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) *
           fourier (λ z => ((‖s.u t z‖^4:ℝ) : ℂ) * s.u t z) ξ) x -
         ((‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^4:ℝ) : ℂ) *
           fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x)).re
 have hG_pt : ∀ t ∈ I, |G t| ≤
     (75 * ε) * BI_t t +
     (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
     C_uh4 * η * uh4 t +
     C_err * (ε⁻¹ * η * M * D_M t) +
     C_err * (ε⁻¹ * M ^ (-3:ℤ) * U_inf t^4) := λ t ht => by
   have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
   have hgrad_u : ∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (uS t : C3_) x (e3 j)‖^2 ≤ 3 * E := by
     have hEt := hEall t htl
     have hint_j : ∀ j:Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (uS t : C3_) x (e3 j)‖^2) volume := λ j => by
       simpa [z3_] using ((schwartzPdc j (uS t)).memLp 2 volume).norm.integrable_sq
     have hint_6 : Integrable (λ x:R3=> (1/6:ℝ) * ‖(uS t : C3_) x‖^6) volume :=
       (show Integrable (λ x:R3=> ‖(uS t : C3_) x‖^6) volume by
         simpa [Real.rpow_ofNat] using z1_ (uS t) (p := 6) (by norm_num)).const_mul _
     have hint_k : Integrable (λ x:R3=> (1/2:ℝ) * ∑ j:Fin 3, ‖fderiv ℝ (uS t : C3_) x (e3 j)‖^2) volume :=
       (integrable_finsetSum Finset.univ λ j _ => hint_j j).const_mul _
     have hE_eq : energy (s.u t) = (1 / 2) * (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (uS t : C3_) x (e3 j)‖^2) +
         ∫ x:R3, (1/6:ℝ) * ‖(uS t : C3_) x‖^6 := by
       unfold energy; rw [huS_eq t ht, integral_add hint_k hint_6, integral_const_mul,
         integral_finsetSum Finset.univ λ j _ => hint_j j]
     have h6_nn : 0 ≤ ∫ x:R3, (1/6:ℝ) * ‖(uS t : C3_) x‖^6 := iN_ λ _ => by positivity
     linarith
   have hsmall_t : (∑ j:Fin 3, ∫ x:R3, ‖fderiv ℝ (z9_ M hM (uS t) : C3_) x (e3 j)‖^2) +
       M^2 * (∫ x:R3, ‖(z2_ M hM (uS t)) x‖^2) ≤ η^2 := by
     have h1 := hsmall_raw t ht
     rw [hSub_eq t ht, hPgt_eq t ht] at h1
     have hint_j : ∀ j:Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (z9_ M hM (uS t) : C3_) x (e3 j)‖^2) volume := λ j => by
       simpa [z3_] using ((schwartzPdc j (z9_ M hM (uS t))).memLp 2 volume).norm.integrable_sq
     rwa [integral_finsetSum Finset.univ λ j _ => hint_j j] at h1
   have hUl_inf : ∀ x:R3, ‖(z9_ M hM (uS t)) x‖ ≤ U_inf t := λ x => by
     have hlt_top := s4_ (z9_ M hM (uS t))
     have h1 : ‖(z9_ M hM (uS t)) x‖ₑ ≤ ⨆ y:R3, ‖(z9_ M hM (uS t)) y‖ₑ :=
       le_iSup (λ y:R3=> ‖(z9_ M hM (uS t)) y‖ₑ) x
     have h2 := ENNReal.toReal_mono hlt_top.ne h1
     rwa [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (nN_ _)] at h2
   set uhS := z2_ M hM (uS t)
   set efS := z2_ M hM (z0_ (uS t)) - z0_ uhS
   have hGt_eq : G t = ∫ x:R3, ∫ y:R3, ‖(uhS : C3_) y‖^2 *
       ∑ k:Fin 3, ga J Rm (x - y) k *
         (fderiv ℝ (efS : C3_) x (e3 k) * starRingEnd ℂ ((uhS : C3_) x) -
          fderiv ℝ (uhS : C3_) x (e3 k) * starRingEnd ℂ ((efS : C3_) x)).re := by
     dsimp only [G]
     have hef_eq : (λ x:R3=> fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) *
           fourier (λ z => ((‖s.u t z‖^4:ℝ) : ℂ) * s.u t z) ξ) x -
         ((‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^4:ℝ) : ℂ) *
           fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x) =
         (efS : C3_) := by
       ext x
       have hq_eq : (λ z:R3=> ((‖s.u t z‖^4:ℝ) : ℂ) * s.u t z) = (z0_ (uS t) : C3_) := by
         ext z; rw [huS_eq t ht, x2_]
       rw [hPgt_eq t ht, hq_eq, <- m7_ hM (z0_ (uS t)) x]
       simp only [efS, uhS, SchwartzMap.sub_apply, x2_]
     refine iG_ (aF_ λ x => iG_ (aF_ λ y => ?_))
     dsimp only; rw [hef_eq, hPgt_eq t ht]
     congr 1; refine fC_ rfl λ k _ => ?_
     have hx := congrFun hef_eq x
     rw [hPgt_eq t ht] at hx
     rw [hx]; rfl
   rw [hGt_eq]
   have htend := (o3_ hJ2 hRm uhS efS).abs
   have hev : ∀ᶠ m : ℕ in atTop, ((m:ℝ) + 1)⁻¹ ≤ M⁻¹ := by
     refine Filter.eventually_atTop.mpr ⟨Nat.ceil M, λ m hm => ?_⟩
     have hm_ge : M ≤ (m:ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hm)
     exact inv_anti₀ hM (by linarith)
   refine le_of_tendsto htend (hev.mono λ m hm => ?_)
   have hδm : (0:ℝ) < ((m:ℝ) + 1)⁻¹ := by positivity
   have hbd := r9_ hJ₀ hJ hRm hδm hm hE hM hRm_eq hε hε1 hη hη1
     ENNReal.toReal_nonneg (hD_nn M⁻¹ t) hL_cov (λ _ _ => rfl) (λ k _ => hD_nn (ρ_seq k) t)
     (uS t) hgrad_u hsmall_t hUl_inf (hD_bd M⁻¹ t) (λ k _ => hD_bd (ρ_seq k) t)
   dsimp only [C_uh4, C_err, BI_t, D_M, D_seq, uh4] at hbd ⊢
   linarith
 have hint_BI : IntegrableOn BI_t I volume :=
   (g9_ ha hb hM hJ₀ hJ hRm s uS huS_eq).integrableOn_Icc
 have hint_uh4 : IntegrableOn uh4 I volume :=
   (o8_ ha hb hM s uS huS_eq).integrableOn_Icc
 have hint_DM : IntegrableOn D_M I volume :=
   (l5_ ha hb hM s uS huS_eq).integrableOn_Icc
 have hint_Dseq : ∀ m : ℕ, IntegrableOn (D_seq m) I volume := λ m =>
   (l5_ ha hb hM s uS huS_eq).integrableOn_Icc
 have hint_tail : IntegrableOn (λ t:ℝ=> ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) I volume :=
   integrable_finsetSum (Finset.range L_tail) λ m _ => (hint_Dseq m).const_mul _
 have hDD_eq : ∀ ρ:ℝ, ∫ t in I, D_rho ρ t =
     ∫ t in I, ⨆ x:R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ},
       ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) y‖^2 := λ ρ =>
   setIntegral_congr_fun mI_ λ t ht => by
     dsimp only [D_rho]; congr 1; ext x; congr 1; ext y; rw [hPgt_eq t ht]
 have hDM_int : ∫ t in I, D_M t ≤ C_DD * M⁻¹ * (M ^ (-3:ℤ) + K) := by
   rw [show D_M = D_rho M⁻¹ from rfl, hDD_eq M⁻¹]
   exact hDD_raw M⁻¹ (by positivity) le_rfl
 have htail_int : ∫ t in I, (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) ≤
     4 * C_DD * J₀ * (M ^ (-3:ℤ) + K) := by
   rw [integral_finsetSum (Finset.range L_tail) λ m _ => (hint_Dseq m).const_mul _]
   have hm_bd : ∀ m ∈ Finset.range L_tail, ∫ t in I, (2 / ρ_seq m) * D_seq m t ≤ 2 * C_DD * (M ^ (-3:ℤ) + K) := λ m _ => by
     rw [integral_const_mul]
     have h1 : ∫ t in I, D_seq m t ≤ C_DD * ρ_seq m * (M ^ (-3:ℤ) + K) := by
       rw [show D_seq m = D_rho (ρ_seq m) from rfl, hDD_eq (ρ_seq m)]
       exact hDD_raw (ρ_seq m) (hρ_pos m) (hρ_le m)
     calc (2 / ρ_seq m) * ∫ t in I, D_seq m t
         ≤ (2 / ρ_seq m) * (C_DD * ρ_seq m * (M ^ (-3:ℤ) + K)) := mL_ h1 (by have := hρ_pos m; positivity)
       _ = 2 * C_DD * (M ^ (-3:ℤ) + K) := by have hp := (hρ_pos m).ne'; field_simp [hp]
   refine (fL_ hm_bd).trans ?_
   simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
   calc (L_tail:ℝ) * (2 * C_DD * (M ^ (-3:ℤ) + K))
       ≤ (2 * J₀) * (2 * C_DD * (M ^ (-3:ℤ) + K)) := mR_ hL_le (by positivity)
     _ = _ := by ring
 have hUinf_int : ∫⁻ t in I, ENNReal.ofReal (U_inf t^4) ≤
     ENNReal.ofReal (w4_ * η^2 * (C_L * (1 + M^3 * K))) := by
   have hgrad_le : ∀ t ∈ I, ∀ j:Fin 3,
       ∫ x:R3, ‖fderiv ℝ (z9_ M hM (uS t) : C3_) x (e3 j)‖^2 ≤ η^2 := λ t ht j => by
     have h1 := hsmall_raw t ht
     rw [hSub_eq t ht, hPgt_eq t ht] at h1
     have hint_j : ∀ j':Fin 3, Integrable (λ x:R3=> ‖fderiv ℝ (z9_ M hM (uS t) : C3_) x (e3 j')‖^2) volume := λ j' => by
       simpa [z3_] using ((schwartzPdc j' (z9_ M hM (uS t))).memLp 2 volume).norm.integrable_sq
     rw [integral_finsetSum Finset.univ λ j' _ => hint_j j'] at h1
     have h2 := Finset.single_le_sum (f := λ j':Fin 3=> ∫ x:R3, ‖fderiv ℝ (z9_ M hM (uS t) : C3_) x (e3 j')‖^2)
       (λ _ _ => iN_ λ _ => qN_ _) (mU_ j)
     have h3 : 0 ≤ M^2 * ∫ x:R3, ‖(z2_ M hM (uS t)) x‖^2 :=
       mN_ (qN_ _) (iN_ λ _ => qN_ _)
     linarith
   have hLTS_le : ∀ m : ℤ, m ≤ n →
       ∑ k ∈ Finset.Ioc m n, ∑ j:Fin 3,
         ∫ t in I, (∫ x:R3, ‖fderiv ℝ (z4_ k (uS t) : C3_) x (e3 j)‖^6) ^ (1/3:ℝ) ≤
         C_L * (1 + M^3 * K) := λ m _ => by
     have h1 := hLTS_raw n (Finset.Ioc m n) (λ k hk => (Finset.mem_Ioc.mp hk).2)
     refine le_trans (le_of_eq ?_) h1
     refine fC_ rfl λ k _ => fC_ rfl λ j _ => setIntegral_congr_fun mI_ λ t ht => ?_
     rw [hPdy_eq k t ht]
   have hL4inf := i2_ hab.le n uS hη.le (by positivity) hgrad_le
     (λ k _ j => m3_ ha hb s uS huS_eq k j) hLTS_le
   refine (lG_ λ t => ?_).trans_le hL4inf
   dsimp only [U_inf]
   rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
     ENNReal.ofReal_toReal (s4_ (z9_ M hM (uS t))).ne]
   exact (ENNReal.rpow_natCast _ 4).symm
 have hBI_nn : ∀ t, 0 ≤ BI_t t := λ t => iN_ λ x =>
   sN_ (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y hy => by
     have hla_nn : 0 ≤ la J Rm (x - y) := x9_ hJ₀ hJ hRm hy
     positivity
 have huh4_nn : ∀ t, 0 ≤ uh4 t := λ t => iN_ λ _ => by positivity
 have htail_nn : ∀ t, 0 ≤ ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t := λ t =>
   fS_ λ m _ => mN_ (by have := hρ_pos m; positivity) (hD_nn (ρ_seq m) t)
 have hL_tot : ENNReal.ofReal |∫ t in I, G t| ≤
     ENNReal.ofReal ((75 + 6553600 * (3 * E)^3 * C_DD + C_uh4 + C_err * (C_DD + w4_ * C_L)) *
       (ε * (∫ t in I, BI_t t) + η * (∫ t in I, uh4 t) + (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K))) := by
   have hpt_e : ∀ t ∈ I, ENNReal.ofReal |G t| ≤
       ENNReal.ofReal ((75 * ε) * BI_t t +
         (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
         C_uh4 * η * uh4 t + C_err * (ε⁻¹ * η * M * D_M t)) +
       ENNReal.ofReal (C_err * (ε⁻¹ * M ^ (-3:ℤ))) * ENNReal.ofReal (U_inf t^4) := λ t ht => by
     have := hBI_nn t; have := htail_nn t; have := huh4_nn t; have := hD_nn M⁻¹ t
     rw [← oM_ (by positivity), <- oA_ (by positivity) (by positivity)]
     refine oL_ ?_
     have h1 := hG_pt t ht; linarith
   have hint_f1 : IntegrableOn (λ t:ℝ=> (75 * ε) * BI_t t +
         (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
         C_uh4 * η * uh4 t + C_err * (ε⁻¹ * η * M * D_M t)) I volume :=
     (((hint_BI.const_mul _).add (hint_tail.const_mul _)).add (hint_uh4.const_mul _)).add
       (by simpa [mul_assoc] using hint_DM.const_mul (C_err * (ε⁻¹ * η * M)))
   have hae_f1 : AEMeasurable (λ t:ℝ=> ENNReal.ofReal ((75 * ε) * BI_t t +
         (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
         C_uh4 * η * uh4 t + C_err * (ε⁻¹ * η * M * D_M t))) (volume.restrict I) :=
     ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint_f1.aestronglyMeasurable.aemeasurable
   have hstep1 : ENNReal.ofReal |∫ t in I, G t| ≤
       ENNReal.ofReal ((75 * ε) * (∫ t in I, BI_t t) +
         (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∫ t in I, ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
         C_uh4 * η * (∫ t in I, uh4 t) + C_err * (ε⁻¹ * η * M * (∫ t in I, D_M t))) +
       ENNReal.ofReal (C_err * (ε⁻¹ * M ^ (-3:ℤ))) * ∫⁻ t in I, ENNReal.ofReal (U_inf t^4) := by
     calc ENNReal.ofReal |∫ t in I, G t|
         ≤ ∫⁻ t in I, ENNReal.ofReal |G t| := z6_ _
       _ ≤ ∫⁻ t in I, (ENNReal.ofReal ((75 * ε) * BI_t t +
             (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
             C_uh4 * η * uh4 t + C_err * (ε⁻¹ * η * M * D_M t)) +
           ENNReal.ofReal (C_err * (ε⁻¹ * M ^ (-3:ℤ))) * ENNReal.ofReal (U_inf t^4)) :=
           setLIntegral_mono' mI_ hpt_e
       _ = (∫⁻ t in I, ENNReal.ofReal ((75 * ε) * BI_t t +
             (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
             C_uh4 * η * uh4 t + C_err * (ε⁻¹ * η * M * D_M t))) +
           ENNReal.ofReal (C_err * (ε⁻¹ * M ^ (-3:ℤ))) * ∫⁻ t in I, ENNReal.ofReal (U_inf t^4) := by
           rw [lintegral_add_left' hae_f1, lC_ _ _ oT_]
       _ = _ := by
           congr 1
           rw [← oE_ hint_f1 (aF_ λ t => by
             have := hBI_nn t; have := htail_nn t; have := huh4_nn t; have := hD_nn M⁻¹ t; positivity)]
           congr 1
           have hi_1 : IntegrableOn (λ t:ℝ=> (75 * ε) * BI_t t) I volume := hint_BI.const_mul _
           have hi_2 : IntegrableOn (λ t:ℝ=> (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) *
               (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t)) I volume := hint_tail.const_mul _
           have hi_3 : IntegrableOn (λ t:ℝ=> C_uh4 * η * uh4 t) I volume :=
             hint_uh4.const_mul (C_uh4 * η)
           have hi_4 : IntegrableOn (λ t:ℝ=> C_err * (ε⁻¹ * η * M * D_M t)) I volume :=
             ((hint_DM.const_mul (ε⁻¹ * η * M)).const_mul C_err)
           have hi_12 : IntegrableOn (λ t:ℝ=> (75 * ε) * BI_t t +
               (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t)) I volume :=
             hi_1.add hi_2
           have hi_123 : IntegrableOn (λ t:ℝ=> (75 * ε) * BI_t t +
               (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) +
               C_uh4 * η * uh4 t) I volume := hi_12.add hi_3
           rw [integral_add hi_123 hi_4, integral_add hi_12 hi_3, integral_add hi_1 hi_2,
             integral_const_mul, integral_const_mul, integral_const_mul]
           have hdm_pull : ∫ t in I, C_err * (ε⁻¹ * η * M * D_M t) = C_err * (ε⁻¹ * η * M * ∫ t in I, D_M t) := by
             have h1 : (λ t:ℝ=> C_err * (ε⁻¹ * η * M * D_M t)) = λ t => (C_err * (ε⁻¹ * η * M)) * D_M t := by ext t; ring
             rw [h1, integral_const_mul]; ring
           rw [hdm_pull]
   refine hstep1.trans ((aL_ le_rfl (mE_ le_rfl hUinf_int)).trans ?_)
   have hBI_i_nn : 0 ≤ ∫ t in I, BI_t t := sN_ mI_ λ t _ => hBI_nn t
   have huh4_i_nn : 0 ≤ ∫ t in I, uh4 t := sN_ mI_ λ t _ => huh4_nn t
   have htail_i_nn : 0 ≤ ∫ t in I, ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t :=
     sN_ mI_ λ t _ => htail_nn t
   have hDM_i_nn : 0 ≤ ∫ t in I, D_M t := sN_ mI_ λ t _ => hD_nn M⁻¹ t
   rw [← oM_ (by positivity), <- oA_ (by positivity) (by have := t6_; positivity)]
   refine oL_ ?_
   have hJ_half : J₀ / (J - 1) ≤ 2 * (J₀ / J) := by
     have hJpos : 0 < J := by linarith
     rw [div_le_iff₀ hJ1]
     have h1 : (J / 2) ≤ J - 1 := by linarith
     have : 2 * (J₀ / J) * (J - 1) = (J₀ / J) * (2 * (J - 1)) := by ring
     rw [this]
     calc J₀ = (J₀ / J) * J := by field_simp [hJpos.ne']
       _ ≤ (J₀ / J) * (2 * (J - 1)) := mL_ (by linarith) (by positivity)
   have hterm_tail : (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∫ t in I, ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t) ≤
       6553600 * (3 * E)^3 * C_DD * ((ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) := by
     calc (819200 * (3 * E)^3 * ε * (J₀ / (J - 1))) * (∫ t in I, ∑ m ∈ Finset.range L_tail, (2 / ρ_seq m) * D_seq m t)
         ≤ (819200 * (3 * E)^3 * ε * (2 * (J₀ / J))) * (4 * C_DD * J₀ * (M ^ (-3:ℤ) + K)) :=
           mD_ (mL_ hJ_half (by positivity)) htail_int htail_i_nn (by positivity)
       _ = _ := by ring
   have hterm_DM : C_err * (ε⁻¹ * η * M * (∫ t in I, D_M t)) ≤ C_err * C_DD * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) := by
     calc C_err * (ε⁻¹ * η * M * (∫ t in I, D_M t))
         ≤ C_err * (ε⁻¹ * η * M * (C_DD * M⁻¹ * (M ^ (-3:ℤ) + K))) :=
           mL_ (mL_ hDM_int (by positivity)) hCerr_nn
       _ = C_err * C_DD * (ε⁻¹ * η) * (M * M⁻¹) * (M ^ (-3:ℤ) + K) := by ring
       _ = _ := by rw [mul_inv_cancel₀ hM.ne', mul_one]; ring
   have hterm_Uinf : C_err * (ε⁻¹ * M ^ (-3:ℤ)) * (w4_ * η^2 * (C_L * (1 + M^3 * K))) ≤
       C_err * (w4_ * C_L) * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) := by
     have hM3K : M ^ (-3:ℤ) * (1 + M^3 * K) = M ^ (-3:ℤ) + K := by
       rw [mul_add, mul_one, show (-3:ℤ) = -((3:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast,
         <- mul_assoc, inv_mul_cancel₀ (pow_pos hM 3).ne', one_mul]
     have hη2 : η^2 ≤ η := by nlinarith
     calc C_err * (ε⁻¹ * M ^ (-3:ℤ)) * (w4_ * η^2 * (C_L * (1 + M^3 * K)))
         = C_err * (w4_ * C_L) * (ε⁻¹ * η^2) * (M ^ (-3:ℤ) * (1 + M^3 * K)) := by ring
       _ = C_err * (w4_ * C_L) * (ε⁻¹ * η^2) * (M ^ (-3:ℤ) + K) := by rw [hM3K]
       _ ≤ C_err * (w4_ * C_L) * (ε⁻¹ * η) * (M ^ (-3:ℤ) + K) := by
           have := t6_
           exact mR_ (mL_ (mL_ hη2 (by positivity)) (by positivity)) (by positivity)
       _ = _ := by ring
   have hA_nn : 0 ≤ 75 + 6553600 * (3 * E)^3 * C_DD + C_uh4 + C_err * (C_DD + w4_ * C_L) := by
     have := t6_; positivity
   set A_tot : ℝ := 75 + 6553600 * (3 * E)^3 * C_DD + C_uh4 + C_err * (C_DD + w4_ * C_L)
   have hC4_nn : 0 ≤ w4_ := t6_
   have h1_BI : (75 * ε) * (∫ t in I, BI_t t) ≤ A_tot * (ε * (∫ t in I, BI_t t)) := by
     rw [mul_assoc]
     exact mR_ (by dsimp only [A_tot]; linarith only [show 0 ≤ 6553600 * (3 * E)^3 * C_DD by positivity, hCuh4_nn, show 0 ≤ C_err * (C_DD + w4_ * C_L) by positivity]) (by positivity)
   have h2_uh4 : C_uh4 * η * (∫ t in I, uh4 t) ≤ A_tot * (η * (∫ t in I, uh4 t)) := by
     rw [mul_assoc]
     exact mR_ (by dsimp only [A_tot]; linarith only [show 0 ≤ 6553600 * (3 * E)^3 * C_DD by positivity, show 0 ≤ C_err * (C_DD + w4_ * C_L) by positivity]) (by positivity)
   have h3_tail : 6553600 * (3 * E)^3 * C_DD * ((ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) ≤
       A_tot * ((ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) :=
     mR_ (by dsimp only [A_tot]; linarith only [hCuh4_nn, show 0 ≤ C_err * (C_DD + w4_ * C_L) by positivity]) (by positivity)
   have h4_err : C_err * C_DD * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) + C_err * (w4_ * C_L) * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) ≤
       A_tot * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) := by
     rw [show C_err * C_DD * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) + C_err * (w4_ * C_L) * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) =
         C_err * (C_DD + w4_ * C_L) * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) by ring]
     exact mR_ (by dsimp only [A_tot]; linarith only [show 0 ≤ 6553600 * (3 * E)^3 * C_DD by positivity, hCuh4_nn]) (by positivity)
   have hRHS_eq : A_tot * (ε * (∫ t in I, BI_t t) + η * (∫ t in I, uh4 t) + (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) =
       A_tot * (ε * (∫ t in I, BI_t t)) + A_tot * (η * (∫ t in I, uh4 t)) +
       A_tot * ((ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) + A_tot * ((ε⁻¹ * η) * (M ^ (-3:ℤ) + K)) := by ring
   linarith only [hterm_tail, hterm_DM, hterm_Uinf, h1_BI, h2_uh4, h3_tail, h4_err, hRHS_eq]
 have hBI_i_nn : 0 ≤ ∫ t in I, BI_t t := sN_ mI_ λ t _ => hBI_nn t
 have huh4_i_nn : 0 ≤ ∫ t in I, uh4 t := sN_ mI_ λ t _ => huh4_nn t
 have hreal := (oI_ (by have := t6_; positivity)).mp hL_tot
 have hBI_goal_eq : (∫ t in I, ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ Real.exp (J - J₀) * Rm},
     (4/3:ℝ) * la J Rm (x - y) *
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^6 *
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) y‖^2) =
     ∫ t in I, BI_t t :=
   setIntegral_congr_fun mI_ λ t ht => by
     dsimp only [BI_t, R₀]
     exact iG_ (aF_ λ x => setIntegral_congr_fun
       (sP_ (continuous_const.sub continuous_id).norm.measurable measurable_const) λ y _ => by rw [hPgt_eq t ht])
 have huh4_goal_eq : (∫ t in I, ∫ x:R3,
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^4) =
     ∫ t in I, uh4 t :=
   setIntegral_congr_fun mI_ λ t ht => by
     dsimp only [uh4]; exact iG_ (aF_ λ x => by rw [hPgt_eq t ht])
 change 2 * |∫ t in I, G t| ≤ C_2 * (ε * (∫ t in I, ∫ x:R3, ∫ y in {y : R3 | ‖x - y‖ ≤ Real.exp (J - J₀) * Rm},
     (4/3:ℝ) * la J Rm (x - y) *
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^6 *
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) y‖^2) +
   η * (∫ t in I, ∫ x:R3,
     ‖fourierInv (λ ξ:R3=> ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖^2) / 3):ℝ) : ℂ) * fourier (s.u t) ξ) x‖^4) +
   (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K))
 rw [hBI_goal_eq, huh4_goal_eq]
 have hRHS_nn : 0 ≤ ε * (∫ t in I, BI_t t) + η * (∫ t in I, uh4 t) + (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K) := by positivity
 calc 2 * |∫ t in I, G t|
     ≤ 2 * ((75 + 6553600 * (3 * E)^3 * C_DD + C_uh4 + C_err * (C_DD + w4_ * C_L)) *
         (ε * (∫ t in I, BI_t t) + η * (∫ t in I, uh4 t) + (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K))) := by linarith
   _ ≤ C_2 * (ε * (∫ t in I, BI_t t) + η * (∫ t in I, uh4 t) + (ε⁻¹ * η + ε * J₀^2 / J) * (M ^ (-3:ℤ) + K)) := by
       dsimp only [C_2]; nlinarith
