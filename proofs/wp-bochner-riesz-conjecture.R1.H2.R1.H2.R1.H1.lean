import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1
namespace OMA.P_wp_bochner_riesz_2d
open MeasureTheory Set Filter Complex Real Topology FourierTransform
open scoped FourierTransform ENNReal NNReal BigOperators ContDiff Topology RealInnerProductSpace
noncomputable section
private lemma cC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} : Continuous fun _ : X => y := continuous_const
private lemma cR : Continuous Complex.ofReal := Complex.continuous_ofReal
private lemma cE : Continuous Complex.exp := Complex.continuous_exp
private lemma eCc : Continuous ENNReal.ofReal := ENNReal.continuous_ofReal
private lemma rEc : Continuous Real.exp := Real.continuous_exp
private lemma rCc : Continuous Real.cos := Real.continuous_cos
private lemma rSc : Continuous Real.sin := Real.continuous_sin
private lemma cId {X : Type*} [TopologicalSpace X] : Continuous (id : X → X) := continuous_id
private lemma cFs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] : Continuous (Prod.fst : X × Y → X) := continuous_fst
private lemma cSn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] : Continuous (Prod.snd : X × Y → Y) := continuous_snd
private lemma bCc {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β] (f : BoundedContinuousFunction α β) : Continuous f := BoundedContinuousFunction.continuous f
private lemma Ev {α : Type*} {l : Filter α} {p : α → Prop} (h : ∀ x, p x) : ∀ᶠ x in l, p x := Eventually.of_forall h
private lemma nN {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private lemma sN {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α] (a : α) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma aN {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α] (a : α) : 0 ≤ |a| := abs_nonneg a
private lemma mN {α : Type*} [MulZeroClass α] [Preorder α] [PosMulMono α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma mR {α : Type*} [Mul α] [Zero α] [Preorder α] [MulPosMono α] {a b c : α} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h ha
private lemma mL {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c : α} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma nI {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) : ‖∫ a, f a ∂μ‖ ≤ ∫ a, ‖f a‖ ∂μ := norm_integral_le_integral_norm f
private lemma iNn {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf
private lemma oRm {p q : ℝ} (hp : 0 ≤ p) : ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q := ENNReal.ofReal_mul hp
private lemma oRl {p q : ℝ} (h : p ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal h
private lemma oRr {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal p ^ q = ENNReal.ofReal (p ^ q) := ENNReal.ofReal_rpow_of_nonneg hp hq
private lemma oRc {r : ℝ≥0} : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
private lemma eRo (x : ℝ≥0∞) : x ^ (1 : ℝ) = x := ENNReal.rpow_one x
private lemma eRm (x : ℝ≥0∞) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z := ENNReal.rpow_mul x y z
private lemma eTr {r : ℝ} (h : 0 ≤ r) : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal h
private lemma eNt {r : ℝ} : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
private lemma eOr {a : ℝ≥0∞} (h : a ≠ ⊤) : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal h
private lemma eRp {x y : ℝ≥0∞} {z : ℝ} (h : x ≤ y) (hz : 0 ≤ z) : x ^ z ≤ y ^ z := ENNReal.rpow_le_rpow h hz
private lemma eMr (x y : ℝ≥0∞) {z : ℝ} (hz : 0 ≤ z) : (x * y) ^ z = x ^ z * y ^ z := ENNReal.mul_rpow_of_nonneg x y hz
private lemma eZr {y : ℝ} (hy : 0 < y) : (0 : ℝ≥0∞) ^ y = 0 := ENNReal.zero_rpow_of_pos hy
private lemma eOs {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) : ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) := ENNReal.ofReal_sum_of_nonneg hf
private lemma eOa {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal (p + q) = ENNReal.ofReal p + ENNReal.ofReal q := ENNReal.ofReal_add hp hq
private lemma rNa (x : ℝ) : ‖x‖ = |x| := Real.norm_eq_abs x
private lemma rEn {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ = ENNReal.ofReal x := Real.enorm_eq_ofReal hx
private lemma rRn {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y := Real.rpow_nonneg hx y
private lemma rEp (x : ℝ) : 0 < Real.exp x := Real.exp_pos x
private lemma rEa (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y := Real.exp_add x y
private lemma sTn (x : ℝ) : 0 ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
private lemma sTl (x : ℝ) : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
private lemma cNr (r : ℝ) : ‖(r : ℂ)‖ = ‖r‖ := Complex.norm_real r
private lemma cNc (z : Circle) : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
private lemma rFc (x : ℝ) : (𝐞 x : ℂ) = cexp (↑(2 * π * x) * I) := Real.fourierChar_apply x
private lemma rFi {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℂ E] (f : V → E) (w : V) : 𝓕⁻ f w = ∫ v, 𝐞 (inner ℝ v w) • f v := Real.fourierInv_eq f w
private lemma rFe {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℂ E] (f : V → E) (w : V) : 𝓕 f w = ∫ v, 𝐞 (-inner ℝ v w) • f v := Real.fourier_eq f w
private lemma Csm {α : Type*} [SMul ℂ α] (z : Circle) (a : α) : z • a = (z : ℂ) • a := Circle.smul_def z a
private lemma sEq {α : Type*} [Mul α] (a a' : α) : a • a' = a * a' := smul_eq_mul a a'
private lemma iDs {𝔽 F : Type*} [NontriviallyNormedField 𝔽] [NormedAddCommGroup F] [NormedSpace 𝔽 F] {f : 𝔽 → F} {n : ℕ} : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) := iteratedDeriv_succ
private lemma iDo {𝔽 F : Type*} [NontriviallyNormedField 𝔽] [NormedAddCommGroup F] [NormedSpace 𝔽 F] {f : 𝔽 → F} : iteratedDeriv 1 f = deriv f := iteratedDeriv_one
private lemma iDz {𝔽 F : Type*} [NontriviallyNormedField 𝔽] [NormedAddCommGroup F] [NormedSpace 𝔽 F] {f : 𝔽 → F} : iteratedDeriv 0 f = f := iteratedDeriv_zero
private lemma aOn {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] {a : α} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma aOp {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] {a : α} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma aAd {α : Type*} [AddCommGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α] (a b : α) : |a + b| ≤ |a| + |b| := abs_add_le a b
private lemma eNn {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x‖ₑ = (‖x‖₊ : ℝ≥0∞) := enorm_eq_nnnorm x
private lemma cNn {E : Type*} [SeminormedAddCommGroup E] (x : E) : (‖x‖₊ : ℝ) = ‖x‖ := coe_nnnorm x
private lemma lMl {α : Type*} [LinearOrder α] (a b : α) : a ≤ max a b := le_max_left a b
private lemma lMr {α : Type*} [LinearOrder α] (a b : α) : b ≤ max a b := le_max_right a b
private lemma lTr {α : Type*} [Preorder α] {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private lemma lEq {α : Type*} [Preorder α] {a b : α} (h : a = b) : a ≤ b := le_of_eq h
private lemma zLt {α : Type*} [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)] : (0 : α) < 1 := zero_lt_one
private lemma iLp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E} : MemLp f 1 μ ↔ Integrable f μ := memLp_one_iff_integrable
abbrev R2 := EuclideanSpace ℝ (Fin 2)
def Q0 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]
@[simp] lemma Q1 (x y : ℝ) : Q0 x y 0 = x := rfl
@[simp] lemma mk2_apply_one (x y : ℝ) : Q0 x y 1 = y := rfl
lemma mk2_eta (v : R2) : Q0 (v 0) (v 1) = v := by
 ext i
 fin_cases i <;> rfl
lemma Q2 (x₁ y₁ x₂ y₂ : ℝ) : Q0 x₁ y₁ + Q0 x₂ y₂ = Q0 (x₁ + x₂) (y₁ + y₂) := by
 ext i; fin_cases i <;> simp [Q0]
lemma Q3 (c x y : ℝ) : c • Q0 x y = Q0 (c * x) (c * y) := by
 ext i; fin_cases i <;> simp [Q0]
lemma Q4 (u v : R2) :
  inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
 rw [PiLp.inner_apply, Fin.sum_univ_two]
 simp [mul_comm]
lemma Q5 (v : R2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
 rw [← real_inner_self_eq_norm_sq, Q4]; ring
lemma Q6 (x y : ℝ) : ‖Q0 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
 rw [Q5]; rfl
lemma Q7 : Continuous (fun p : ℝ × ℝ => Q0 p.1 p.2) := by
 refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
 rw [continuous_pi_iff]
 intro i; fin_cases i
 · exact cFs
 · exact cSn
def Q8 (θ : ℝ) : R2 →ₗ[ℝ] R2 where
 toFun v := Q0 (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)
 map_add' u v := by
  ext i; fin_cases i <;> simp [Q0] <;> ring
 map_smul' c v := by
  ext i; fin_cases i <;> simp [Q0] <;> ring
lemma Q9 (θ : ℝ) (v : R2) : ‖Q8 θ v‖ = ‖v‖ := by
 have hsq : ‖Q8 θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Q5, Q5]
  simp only [Q8, LinearMap.coe_mk, AddHom.coe_mk, Q1, mk2_apply_one]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith [sN (v 0), sN (v 1)]
 nlinarith [nN (Q8 θ v), nN v]
lemma Qa (θ₁ θ₂ : ℝ) (v : R2) :
  Q8 θ₁ (Q8 θ₂ v) = Q8 (θ₁ + θ₂) v := by
 ext i; fin_cases i <;>
  simp [Q8, Real.cos_add, Real.sin_add] <;> ring
lemma Qb (v : R2) : Q8 0 v = v := by
 ext i; fin_cases i <;> simp [Q8]
def Qc (θ : ℝ) : R2 ≃ₗᵢ[ℝ] R2 :=
 {
  toLinearEquiv := LinearEquiv.ofLinearMap (Q8 θ) (Q8 (-θ))
   (by ext v; simp [Qa, Qb])
   (by ext v; simp [Qa, Qb])
  norm_map' := Q9 θ }
@[simp] lemma Qd (θ : ℝ) (v : R2) :
 Qc θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl
@[simp] lemma Qe (θ : ℝ) (v : R2) :
 Qc θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl
lemma Qf (θ : ℝ) : (Qc θ).symm = Qc (-θ) := by
 ext v i; fin_cases i <;> rfl
lemma Qg (θ : ℝ) :
  MeasurePreserving (Qc θ) (volume : Measure R2) volume :=
 (Qc θ).measurePreserving
lemma Qh {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (p : ℝ≥0∞)
  {f : R2 → E} (hf : AEStronglyMeasurable f volume) :
  eLpNorm (fun x => f (Qc θ x)) p volume = eLpNorm f p volume :=
 eLpNorm_comp_measurePreserving hf (Qg θ)
lemma Qi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (θ : ℝ) (g : R2 → E) (x : R2) :
  𝓕⁻ (fun ξ => g (Qc θ ξ)) x = 𝓕⁻ g (Qc θ x) := by
 rw [rFi, rFi]
 have hmp := Qg θ
 have j0 := (Qc θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
 rw [← hmp.integral_comp j0 (fun v => 𝐞 (inner ℝ v (Qc θ x)) • g v)]
 congr 1; ext ξ
 have j1 : inner ℝ (Qc θ ξ) (Qc θ x) = inner ℝ ξ x := (Qc θ).inner_map_map ξ x
 rw [j1]
lemma Qj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (θ : ℝ) (g : R2 → E) (x : R2) :
  𝓕 (fun ξ => g (Qc θ ξ)) x = 𝓕 g (Qc θ x) := by
 rw [rFe, rFe]
 have hmp := Qg θ
 have j0 := (Qc θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
 rw [← hmp.integral_comp j0 (fun v => 𝐞 (-inner ℝ v (Qc θ x)) • g v)]
 congr 1; ext ξ
 have j1 : inner ℝ (Qc θ ξ) (Qc θ x) = inner ℝ ξ x := (Qc θ).inner_map_map ξ x
 rw [j1]
def Qk : (ℝ × ℝ) ≃ᵐ R2 where
 toFun p := Q0 p.1 p.2
 invFun v := (v 0, v 1)
 left_inv p := by ext <;> rfl
 right_inv v := mk2_eta v
 measurable_toFun := Q7.measurable
 measurable_invFun := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.prodMk
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurable
lemma Ql :
  MeasurePreserving Qk (volume.prod volume) (volume : Measure R2) := by
 have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
   (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
 have h2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ))
   (volume : Measure (Fin 2 → ℝ)) (volume : Measure R2) :=
  PiLp.volume_preserving_toLp (Fin 2)
 have j0 := h2.comp h1
 have heq : (fun p : ℝ × ℝ => WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p)) =
   ⇑Qk := by
  ext ⟨x, y⟩ i
  fin_cases i <;> rfl
 convert j0 using 1
 exact heq.symm
lemma Qm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : R2 → E) :
  ∫ v : R2, f v = ∫ p : ℝ × ℝ, f (Q0 p.1 p.2) :=
 (Ql.integral_comp Qk.measurableEmbedding f).symm
lemma Qn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R2 → E} (hf : Integrable f volume) :
  ∫ v : R2, f v = ∫ x : ℝ, ∫ y : ℝ, f (Q0 x y) := by
 rw [Qm]
 have hf' : Integrable (fun p : ℝ × ℝ => f (Q0 p.1 p.2)) (volume.prod volume) :=
  (Ql.integrable_comp_emb
   Qk.measurableEmbedding).mpr hf
 exact integral_prod _ hf'
lemma Qo {E : Type*} [NormedAddCommGroup E] (f : R2 → E) :
  Integrable f volume ↔ Integrable (fun p : ℝ × ℝ => f (Q0 p.1 p.2)) (volume.prod volume) :=
 (Ql.integrable_comp_emb Qk.measurableEmbedding).symm
lemma Qp {m : R2 → ℂ} (hm : Integrable m volume)
  (f : SchwartzMap R2 ℂ) (x : R2) :
  𝓕⁻ (fun ξ => m ξ * 𝓕 (f : R2 → ℂ) ξ) x =
   ∫ y : R2, (𝓕⁻ m) y * f (x - y) := by
 rw [rFi]
 have j0 : ∀ ξ : R2,
   𝐞 (inner ℝ ξ x) • (m ξ * 𝓕 (f : R2 → ℂ) ξ) =
    ∫ z : R2, (𝐞 (inner ℝ ξ (x - z)) • m ξ) * f z := by
  intro ξ
  rw [rFe]
  have j1 : 𝐞 (inner ℝ ξ x) • (m ξ * ∫ z : R2, 𝐞 (-inner ℝ z ξ) • f z) =
    ∫ z : R2, (𝐞 (inner ℝ ξ x) • m ξ) * (𝐞 (-inner ℝ z ξ) • f z) := by
   simp only [Csm, sEq, ← integral_const_mul, mul_assoc]
  rw [j1]
  congr 1; ext z
  simp only [Csm, sEq, rFc, inner_sub_right]
  rw [real_inner_comm ξ z]
  have j2 : Complex.exp (↑(2 * π * (inner ℝ ξ x - inner ℝ ξ z)) * I) =
    Complex.exp (↑(2 * π * inner ℝ ξ x) * I) *
    Complex.exp (↑(2 * π * -inner ℝ ξ z) * I) := by
   rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [j2]; ring
 simp_rw [j0]
 have j3 : Integrable (fun p : R2 × R2 =>
   (𝐞 (inner ℝ p.1 (x - p.2)) • m p.1) * f p.2) (volume.prod volume) := by
  have j4 : AEStronglyMeasurable (fun p : R2 × R2 =>
    (𝐞 (inner ℝ p.1 (x - p.2)) • m p.1) * f p.2) (volume.prod volume) := by
   have hc : Continuous (fun p : R2 × R2 => (𝐞 (inner ℝ p.1 (x - p.2)) : ℂ)) := by
    simp only [rFc]
    fun_prop
   have hm1 : AEStronglyMeasurable (fun p : R2 × R2 => m p.1) (volume.prod volume) :=
    hm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
   have hf2 : AEStronglyMeasurable (fun p : R2 × R2 => f p.2) (volume.prod volume) :=
    (f.continuous.comp cSn).aestronglyMeasurable
   exact (hc.aestronglyMeasurable.mul hm1).mul hf2
  refine (hm.norm.mul_prod f.integrable.norm).mono' j4 (Ev fun p => ?_)
  simp only [Csm, sEq, norm_mul, cNc, one_mul, le_refl]
 rw [integral_integral_swap j3]
 have j5 : ∀ z : R2,
   (∫ ξ : R2, (𝐞 (inner ℝ ξ (x - z)) • m ξ) * f z) = (𝓕⁻ m) (x - z) * f z := by
  intro z
  rw [integral_mul_const, rFi]
 simp_rw [j5]
 have j6 := integral_sub_left_eq_self (fun z : R2 => (𝓕⁻ m) (x - z) * f z) volume x
 rw [← j6]
 congr 1; ext y; simp
lemma Qq {K f : R2 → ℂ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
  (hK : Integrable K volume) (hf : AEStronglyMeasurable f volume) :
  eLpNorm (fun x => ∫ y : R2, K y * f (x - y)) p volume ≤
   ENNReal.ofReal (∫ y : R2, ‖K y‖) * eLpNorm f p volume := by
 let f' : R2 → ℂ := hf.mk f
 have j0 : Measurable f' := hf.stronglyMeasurable_mk.measurable
 have hff' : f =ᵐ[volume] f' := hf.ae_eq_mk
 have j1 : (fun x => ∫ y : R2, K y * f (x - y)) =
   (fun x => ∫ y : R2, K y * f' (x - y)) := by
  ext x
  refine integral_congr_ae ?_
  have hmp := (volume : Measure R2).measurePreserving_sub_left x
  filter_upwards [hmp.quasiMeasurePreserving.ae hff'] with y hy
  rw [hy]
 rw [j1, eLpNorm_congr_ae hff']
 have j2 : 0 ≤ ∫ y : R2, ‖K y‖ := iNn fun _ => nN _
 have j3 : ∫⁻ y : R2, ‖K y‖ₑ = ENNReal.ofReal (∫ y : R2, ‖K y‖) := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hK]
 by_cases hpinf : p = (⊤ : ℝ≥0∞)
 ·
  subst hpinf
  rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  have j4 : MeasurableSet
    {q : R2 × R2 | ‖f' (q.2 - q.1)‖ₑ ≤ eLpNormEssSup f' volume} :=
   measurableSet_le (j0.comp (cSn.sub cFs).measurable).enorm
    measurable_const
  have j5 : ∀ᵐ y : R2, ∀ᵐ x : R2, ‖f' (x - y)‖ₑ ≤ eLpNormEssSup f' volume :=
   Ev fun y => by
    have hmp : MeasurePreserving (fun x : R2 => x - y) volume volume := by
     simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure R2) (-y)
    exact hmp.quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := f') (μ := volume))
  have j6 : ∀ᵐ q : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)),
    ‖f' (q.2 - q.1)‖ₑ ≤ eLpNormEssSup f' volume :=
   (Measure.ae_prod_iff_ae_ae j4).mpr j5
  have j7 : ∀ᵐ x : R2, ∀ᵐ y : R2, ‖f' (x - y)‖ₑ ≤ eLpNormEssSup f' volume := by
   have j8 := Measure.measurePreserving_swap (μ := (volume : Measure R2))
    (ν := (volume : Measure R2))
   have hprod' : ∀ᵐ q : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)),
     ‖f' (q.1 - q.2)‖ₑ ≤ eLpNormEssSup f' volume :=
    j8.quasiMeasurePreserving.ae j6
   have hmeas_set' : MeasurableSet
     {q : R2 × R2 | ‖f' (q.1 - q.2)‖ₑ ≤ eLpNormEssSup f' volume} :=
    measurableSet_le (j0.comp (cFs.sub cSn).measurable).enorm
     measurable_const
   exact (Measure.ae_prod_iff_ae_ae hmeas_set').mp hprod'
  filter_upwards [j7] with x hx
  calc
   ‖∫ y : R2, K y * f' (x - y)‖ₑ
    ≤ ∫⁻ y : R2, ‖K y * f' (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
   _ ≤ ∫⁻ y : R2, ‖K y‖ₑ * eLpNormEssSup f' volume := by
     refine lintegral_mono_ae ?_
     filter_upwards [hx] with y hy
     rw [enorm_mul]
     gcongr
   _ = ENNReal.ofReal (∫ y : R2, ‖K y‖) * eLpNormEssSup f' volume := by
     rw [lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm, j3]
 ·
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp1; exact absurd hp1 (by norm_num)
  have j9 : 1 ≤ p.toReal := by
   have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hpinf hp1
   simpa using h1
  have j10 : 0 < p.toReal := lt_of_lt_of_le zLt j9
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpinf,
   eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpinf]
  have hpt : ∀ x : R2,
    ‖∫ y : R2, K y * f' (x - y)‖ₑ ^ p.toReal ≤
     (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
      ∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal := by
   intro x
   have h1 : ‖∫ y : R2, K y * f' (x - y)‖ₑ ≤ ∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul]
   by_cases hp_eq1 : p.toReal = 1
   · simp [hp_eq1, h1]
   ·
    have j11 : 1 < p.toReal := lt_of_le_of_ne j9 (Ne.symm hp_eq1)
    let q : ℝ := p.toReal / (p.toReal - 1)
    have hpq : p.toReal.HolderConjugate q := by
     rw [Real.holderConjugate_iff]
     refine ⟨j11, ?_⟩
     have j12 : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr j11.ne'
     dsimp [q]; field_simp; ring
    have j13 : 0 < q := hpq.symm.pos
    have j14 : AEMeasurable (fun y : R2 => ‖K y‖ₑ) volume :=
     hK.aestronglyMeasurable.enorm
    have j15 : AEMeasurable (fun y : R2 => ‖f' (x - y)‖ₑ) volume :=
     (j0.comp (cC.sub cId).measurable).enorm.aemeasurable
    have j16 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
     (f := fun y => ‖K y‖ₑ ^ (1 / p.toReal) * ‖f' (x - y)‖ₑ)
     (g := fun y => ‖K y‖ₑ ^ (1 / q))
     ((j14.pow_const _).mul j15) (j14.pow_const _)
    have j17 : ∀ y : R2,
      ‖K y‖ₑ * ‖f' (x - y)‖ₑ =
       (‖K y‖ₑ ^ (1 / p.toReal) * ‖f' (x - y)‖ₑ) * ‖K y‖ₑ ^ (1 / q) := by
     intro y
     rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      one_div, one_div, hpq.inv_add_inv_eq_one, eRo]
    have j18 : ‖∫ y : R2, K y * f' (x - y)‖ₑ ≤
      (∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
       (∫⁻ y : R2, ‖K y‖ₑ) ^ (1 / q) := by
     refine h1.trans ?_
     simp_rw [j17]
     refine j16.trans (mul_le_mul' ?_ ?_)
     ·
      gcongr with y
      rw [eMr _ _ j10.le, ← eRm,
       one_div_mul_cancel j10.ne', eRo]
     ·
      gcongr with y
      rw [← eRm, one_div_mul_cancel j13.ne', eRo]
    calc
     ‖∫ y : R2, K y * f' (x - y)‖ₑ ^ p.toReal
      ≤ ((∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
        (∫⁻ y : R2, ‖K y‖ₑ) ^ (1 / q)) ^ p.toReal :=
       eRp j18 j10.le
     _ = ((∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal *
       ((∫⁻ y : R2, ‖K y‖ₑ) ^ (1 / q)) ^ p.toReal :=
       eMr _ _ j10.le
     _ = (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
       ∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal := by
       rw [← eRm, ← eRm, one_div_mul_cancel j10.ne',
        eRo, mul_comm]
       congr 2
       dsimp [q]
       have j12 : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr j11.ne'
       field_simp
  have j19 : ∫⁻ x : R2, ∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal =
    (∫⁻ y : R2, ‖K y‖ₑ) * ∫⁻ x : R2, ‖f' x‖ₑ ^ p.toReal := by
   have j20 : AEMeasurable (fun q : R2 × R2 =>
     ‖K q.2‖ₑ * ‖f' (q.1 - q.2)‖ₑ ^ p.toReal) (volume.prod volume) := by
    have h1' : AEMeasurable (fun q : R2 × R2 => ‖K q.2‖ₑ) (volume.prod volume) :=
     hK.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2' : Measurable (fun q : R2 × R2 => ‖f' (q.1 - q.2)‖ₑ ^ p.toReal) :=
     (j0.comp (cFs.sub cSn).measurable).enorm.pow_const _
    exact h1'.mul h2'.aemeasurable
   rw [lintegral_lintegral_swap j20]
   have j21 : ∀ y : R2,
     ∫⁻ x : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal =
      ‖K y‖ₑ * ∫⁻ x : R2, ‖f' x‖ₑ ^ p.toReal := fun y => by
    rw [lintegral_const_mul' _ _ (by simp)]
    congr 1
    exact lintegral_sub_right_eq_self (fun x => ‖f' x‖ₑ ^ p.toReal) y
   simp_rw [j21, lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm]
  calc
   (∫⁻ x : R2, ‖∫ y : R2, K y * f' (x - y)‖ₑ ^ p.toReal) ^ (1 / p.toReal)
    ≤ (∫⁻ x : R2, (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
      ∫⁻ y : R2, ‖K y‖ₑ * ‖f' (x - y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
     eRp (lintegral_mono hpt) (by positivity)
   _ = (((∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
      (∫⁻ y : R2, ‖K y‖ₑ)) * ∫⁻ x : R2, ‖f' x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
     rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (by rw [j3]; exact eNt)), j19, mul_assoc]
   _ = ((∫⁻ y : R2, ‖K y‖ₑ) ^ p.toReal *
      ∫⁻ x : R2, ‖f' x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
     congr 2
     conv_lhs => rhs; rw [← eRo (∫⁻ y : R2, ‖K y‖ₑ)]
     rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
     congr 1; ring
   _ = ENNReal.ofReal (∫ y : R2, ‖K y‖) *
      (∫⁻ x : R2, ‖f' x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
     rw [eMr _ _ (by positivity), ← eRm,
      mul_one_div_cancel j10.ne', eRo, j3]
lemma Qr {g : R2 → ℂ} (hg : Integrable g volume)
  (φ : SchwartzMap R2 ℂ) :
  ∫ x : R2, φ x • (𝓕⁻ g) x = ∫ ξ : R2, (𝓕⁻ (φ : R2 → ℂ)) ξ • g ξ := by
 have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
  (μ := (volume : Measure R2)) (ν := (volume : Measure R2))
  (L := -(innerₗ R2)) Real.continuous_fourierChar
  (by
   have hc : Continuous fun p : R2 × R2 => -(inner ℝ p.1 p.2) := continuous_inner.neg
   simpa using hc) hg φ.integrable
 have e1 : ∀ k : R2 → ℂ,
   VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ R2)) k = 𝓕⁻ k := by
  intro k; funext w; rw [rFi, VectorFourier.fourierIntegral]; simp
 have e2 : ∀ k : R2 → ℂ,
   VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ R2)).flip k = 𝓕⁻ k := by
  intro k; funext w; rw [rFi, VectorFourier.fourierIntegral]; simp [real_inner_comm]
 rw [e1, e2] at h
 simp only [sEq] at h ⊢
 calc
  ∫ x : R2, φ x * 𝓕⁻ g x = ∫ x : R2, 𝓕⁻ g x * φ x := by congr 1; funext x; ring
  _ = ∫ x : R2, g x * 𝓕⁻ (⇑φ) x := h
  _ = _ := by congr 1; funext x; ring
lemma Qs {g : R2 → ℂ} (hg : Integrable g volume)
  (hg2 : MemLp g 2 volume) :
  (((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure R2)) : R2 → ℂ)) =ᵐ[volume] 𝓕⁻ g := by
 set G : Lp ℂ 2 (volume : Measure R2) := hg2.toLp g
 have key : ∀ φ : SchwartzMap R2 ℂ,
   ∫ x : R2, φ x • ((𝓕⁻ G : Lp ℂ 2 (volume : Measure R2)) : R2 → ℂ) x =
    ∫ x : R2, φ x • (𝓕⁻ g) x := by
  intro φ
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
   TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
   Qr hg φ, SchwartzMap.fourierInv_coe]
  apply integral_congr_ae
  filter_upwards [hg2.coeFn_toLp] with x hx
  rw [hx]
 have j0 : LocallyIntegrable
   (((𝓕⁻ G : Lp ℂ 2 (volume : Measure R2)) : R2 → ℂ)) volume :=
  (Lp.memLp _).locallyIntegrable (by norm_num)
 have j1 : Continuous (𝓕⁻ g) := by
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hg)]
  exact bCc _
 refine ae_eq_of_integral_contDiff_smul_eq j0 j1.locallyIntegrable ?_
 intro ψ hψ hψc
 have hφc : HasCompactSupport (fun x => (ψ x : ℂ)) := hψc.comp_left Complex.ofReal_zero
 have hφd : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
 have := key (hφc.toSchwartzMap hφd)
 simp only [HasCompactSupport.toSchwartzMap_toFun] at this
 simpa only [Complex.real_smul, sEq] using this
lemma Qt {g : R2 → ℂ} (hg : Integrable g volume)
  (hg2 : MemLp g 2 volume) :
  eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := by
 set G : Lp ℂ 2 (volume : Measure R2) := hg2.toLp g
 have hn : ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure R2))‖ = ‖G‖ := by
  rw [← Lp.norm_fourier_eq, FourierInvPair.fourier_fourierInv_eq]
 calc
  eLpNorm (𝓕⁻ g) 2 volume
   = eLpNorm (((𝓕⁻ G : Lp ℂ 2 (volume : Measure R2)) : R2 → ℂ)) 2 volume :=
    eLpNorm_congr_ae (Qs hg hg2).symm
  _ = ‖(𝓕⁻ G : Lp ℂ 2 (volume : Measure R2))‖ₑ := (Lp.enorm_def _).symm
  _ = ‖G‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, hn]
  _ = eLpNorm g 2 volume := by rw [Lp.enorm_def]; exact eLpNorm_congr_ae hg2.coeFn_toLp
lemma Qu {g : R2 → ℂ} (hg : Integrable g volume)
  (hg2 : MemLp g 2 volume) :
  eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
 have j0 : 𝓕 g = fun x => 𝓕⁻ g (-x) := by
  ext x
  rw [rFe, rFi]
  congr 1; ext v; rw [inner_neg_right]
 rw [j0]
 have hmp := Measure.measurePreserving_neg (volume : Measure R2)
 have j1 : Continuous (𝓕⁻ g) := by
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hg)]
  exact bCc _
 change eLpNorm (𝓕⁻ g ∘ Neg.neg) 2 volume = eLpNorm g 2 volume
 rw [eLpNorm_comp_measurePreserving j1.aestronglyMeasurable hmp]
 exact Qt hg hg2
lemma Qv {m : R2 → ℂ} {B : ℝ} (hB : 0 ≤ B)
  (hm : AEStronglyMeasurable m volume) (hmB : ∀ ξ, ‖m ξ‖ ≤ B)
  (f : SchwartzMap R2 ℂ) :
  eLpNorm (𝓕⁻ (fun ξ : R2 => m ξ * 𝓕 (f : R2 → ℂ) ξ)) 2 volume ≤
   ENNReal.ofReal B * eLpNorm (f : R2 → ℂ) 2 volume := by
 set g : R2 → ℂ := fun ξ => m ξ * 𝓕 (f : R2 → ℂ) ξ
 have hF : 𝓕 (f : R2 → ℂ) = ⇑(𝓕 f : SchwartzMap R2 ℂ) := (SchwartzMap.fourier_coe f).symm
 have j0 : AEStronglyMeasurable g volume := by
  simp only [g, hF]
  exact hm.mul (𝓕 f : SchwartzMap R2 ℂ).continuous.aestronglyMeasurable
 have hbd : ∀ ξ, ‖g ξ‖ ≤ B * ‖(𝓕 f : SchwartzMap R2 ℂ) ξ‖ := fun ξ => by
  simp only [g, hF, norm_mul]
  exact mR (hmB ξ) (nN _)
 have hg1 : Integrable g volume :=
  ((𝓕 f : SchwartzMap R2 ℂ).integrable.norm.const_mul B).mono' j0 (Ev hbd)
 have hg2 : MemLp g 2 volume :=
  MemLp.of_le_mul ((𝓕 f : SchwartzMap R2 ℂ).memLp 2) j0 (c := B) (Ev hbd)
 rw [Qt hg1 hg2]
 have hle : eLpNorm g 2 volume ≤
   ENNReal.ofReal B * eLpNorm (⇑(𝓕 f : SchwartzMap R2 ℂ)) 2 volume := by
  have hsm : eLpNorm (B • ⇑(𝓕 f : SchwartzMap R2 ℂ)) 2 volume =
    ENNReal.ofReal B * eLpNorm (⇑(𝓕 f : SchwartzMap R2 ℂ)) 2 volume := by
   rw [eLpNorm_const_smul, rEn hB]
  rw [← hsm]
  refine eLpNorm_mono fun ξ => ?_
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB]
  exact hbd ξ
 refine hle.trans ?_
 have hpl : eLpNorm (⇑(𝓕 f : SchwartzMap R2 ℂ)) 2 volume = eLpNorm (f : R2 → ℂ) 2 volume := by
  rw [← hF]
  exact Qu f.integrable (f.memLp 2)
 rw [hpl]
lemma Qw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : ℝ → E} {a b : ℝ} (hc : Continuous (deriv h)) (hsupp : ∀ t, t ∉ Ioo a b → h t = 0) :
  ∀ t, t ∉ Ioo a b → deriv h t = 0 := by
 intro t ht
 have j0 : t ≤ a ∨ b ≤ t := by
  simp only [mem_Ioo, not_and_or, not_lt] at ht; exact ht
 have j1 : ∀ s, s < a ∨ b < s → deriv h s = 0 := by
  intro s hs
  have hev : h =ᶠ[𝓝 s] 0 := by
   rcases hs with hsa | hbs
   ·
    filter_upwards [Iio_mem_nhds hsa] with u hu
    exact hsupp u (fun hmem => absurd hmem.1 (not_lt.mpr hu.le))
   ·
    filter_upwards [Ioi_mem_nhds hbs] with u hu
    exact hsupp u (fun hmem => absurd hmem.2 (not_lt.mpr hu.le))
  rw [hev.deriv_eq]; simp
 rcases j0 with hta | hbt
 ·
  rcases lt_or_eq_of_le hta with hlt | hteq
  · exact j1 t (Or.inl hlt)
  ·
   subst hteq
   have j2 : Tendsto (fun n : ℕ => t - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
     tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
   have h1 : Tendsto (fun n : ℕ => deriv h (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv h t)) :=
    (hc.tendsto t).comp j2
   have h2 : (fun n : ℕ => deriv h (t - 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
    ext n; apply j1; left
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
   rw [h2] at h1
   exact tendsto_nhds_unique h1 tendsto_const_nhds
 ·
  rcases lt_or_eq_of_le hbt with hlt | hteq
  · exact j1 t (Or.inr hlt)
  ·
   have htb : t = b := hteq.symm
   subst htb
   have j2 : Tendsto (fun n : ℕ => t + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
     tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
   have h1 : Tendsto (fun n : ℕ => deriv h (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv h t)) :=
    (hc.tendsto t).comp j2
   have h2 : (fun n : ℕ => deriv h (t + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
    ext n; apply j1; right
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
   rw [h2] at h1
   exact tendsto_nhds_unique h1 tendsto_const_nhds
lemma Qx {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
  (hd : ContDiff ℝ 1 h) (hsupp : ∀ t, t ∉ Ioo a b → h t = 0) (x : ℝ) :
  ((2 * π * x : ℝ) : ℂ) * I * (∫ t : ℝ, 𝐞 (x * t) • h t) =
   -(∫ t : ℝ, 𝐞 (x * t) • deriv h t) := by
 have j0 : ∀ (g : ℝ → ℂ),
   (∫ t : ℝ, 𝐞 (x * t) • g t) = ∫ t : ℝ, Complex.exp (↑(2 * π * x * t) * I) * g t := by
  intro g; congr 1; ext t
  simp only [Csm, sEq, rFc, mul_assoc]
 rw [j0, j0]
 have j1 : ∀ t, t ∉ Ioo a b → deriv h t = 0 :=
  Qw (hd.continuous_deriv le_rfl) hsupp
 have j2 : ∀ (g : ℝ → ℂ), (∀ t, t ∉ Ioo a b → g t = 0) →
   (∫ t : ℝ, Complex.exp (↑(2 * π * x * t) * I) * g t) =
    ∫ t in a..b, Complex.exp (↑(2 * π * x * t) * I) * g t := by
  intro g hg
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1; ext t
  by_cases ht : t ∈ Ioc a b
  · simp [ht]
  ·
   have j3 : t ∉ Ioo a b := fun hm => ht ⟨hm.1, hm.2.le⟩
   simp [ht, hg t j3]
 rw [j2 h hsupp, j2 (deriv h) j1]
 let E : ℝ → ℂ := fun t => Complex.exp (↑(2 * π * x * t) * I)
 have hEd : ∀ t, HasDerivAt E ((((2 * π * x : ℝ) : ℂ) * I) * E t) t := by
  intro t
  have h1 : HasDerivAt (fun s : ℝ => (↑(2 * π * x * s) : ℂ) * I) (((2 * π * x : ℝ) : ℂ) * I) t := by
   have hr : HasDerivAt (fun s : ℝ => 2 * π * x * s) (2 * π * x) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π * x)
   simpa using (hr.ofReal_comp).mul_const I
  simpa [E, mul_comm] using h1.cexp
 have hhd : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
  (hd.differentiable (by simp) t).hasDerivAt
 have j4 : ∀ t, HasDerivAt (fun s => E s * h s)
   (((((2 * π * x : ℝ) : ℂ) * I) * E t) * h t + E t * deriv h t) t :=
  fun t => (hEd t).mul (hhd t)
 have hc1 : Continuous (fun t => ((((2 * π * x : ℝ) : ℂ) * I) * E t) * h t) := by
  have hEc : Continuous E := by unfold E; fun_prop
  exact (cC.mul hEc).mul hd.continuous
 have hc2 : Continuous (fun t => E t * deriv h t) := by
  have hEc : Continuous E := by unfold E; fun_prop
  exact hEc.mul (hd.continuous_deriv le_rfl)
 have j5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => j4 t)
  ((hc1.add hc2).intervalIntegrable a b)
 have ha0 : h a = 0 := hsupp a (by simp)
 have hb0 : h b = 0 := hsupp b (by simp)
 rw [ha0, hb0, mul_zero, mul_zero, sub_self] at j5
 rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)] at j5
 have j6 : (∫ t in a..b, (((2 * π * x : ℝ) : ℂ) * I * E t) * h t) =
   (((2 * π * x : ℝ) : ℂ) * I) * ∫ t in a..b, E t * h t := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring
 rw [j6] at j5
 exact eq_neg_of_add_eq_zero_left j5
lemma Qy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : ℝ → E} (hd : ContDiff ℝ 2 h) : ContDiff ℝ 1 (deriv h) := by
 have h2' : ContDiff ℝ (((1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) h := hd
 exact (contDiff_succ_iff_deriv.mp h2').2.2
lemma Qz {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
  (hd : ContDiff ℝ 2 h) (hsupp : ∀ t, t ∉ Ioo a b → h t = 0) (x : ℝ) :
  (2 * π * x) ^ 2 * ‖∫ t : ℝ, 𝐞 (x * t) • h t‖ ≤ ∫ t : ℝ, ‖iteratedDeriv 2 h t‖ := by
 have hd1 : ContDiff ℝ 1 h := hd.of_le (by norm_num)
 have hdd : ContDiff ℝ 1 (deriv h) := Qy hd
 have j0 : ∀ t, t ∉ Ioo a b → deriv h t = 0 :=
  Qw (hd1.continuous_deriv le_rfl) hsupp
 have j1 := Qx hab hd1 hsupp x
 have j2 := Qx hab hdd j0 x
 have j3 : ((((2 * π * x : ℝ) : ℂ) * I) ^ 2) * (∫ t : ℝ, 𝐞 (x * t) • h t) =
   ∫ t : ℝ, 𝐞 (x * t) • deriv (deriv h) t := by
  calc
   ((((2 * π * x : ℝ) : ℂ) * I) ^ 2) * (∫ t : ℝ, 𝐞 (x * t) • h t)
    = (((2 * π * x : ℝ) : ℂ) * I) * ((((2 * π * x : ℝ) : ℂ) * I) *
     ∫ t : ℝ, 𝐞 (x * t) • h t) := by ring
   _ = (((2 * π * x : ℝ) : ℂ) * I) * (-(∫ t : ℝ, 𝐞 (x * t) • deriv h t)) := by rw [j1]
   _ = -((((2 * π * x : ℝ) : ℂ) * I) * (∫ t : ℝ, 𝐞 (x * t) • deriv h t)) := by ring
   _ = ∫ t : ℝ, 𝐞 (x * t) • deriv (deriv h) t := by rw [j2, neg_neg]
 have j4 : ‖((((2 * π * x : ℝ) : ℂ) * I) ^ 2) * (∫ t : ℝ, 𝐞 (x * t) • h t)‖ =
   (2 * π * x) ^ 2 * ‖∫ t : ℝ, 𝐞 (x * t) • h t‖ := by
  rw [norm_mul, norm_pow, norm_mul, cNr, Complex.norm_I, mul_one,
   rNa, sq_abs]
 rw [← j4, j3]
 have j5 : deriv (deriv h) = iteratedDeriv 2 h := by
  ext t; simp [iDs, iDz]
 rw [j5]
 refine (nI _).trans (lEq ?_)
 congr 1; ext t
 rw [Csm, sEq, norm_mul, cNc, one_mul]
lemma QA {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
  (hd : ContDiff ℝ 2 h) (hsupp : ∀ t, t ∉ Ioo a b → h t = 0) (x : ℝ) :
  ((((2 * π * x : ℝ) : ℂ) * I) ^ 2) * (∫ t : ℝ, 𝐞 (x * t) • h t) =
   ∫ t : ℝ, 𝐞 (x * t) • iteratedDeriv 2 h t := by
 have hd1 : ContDiff ℝ 1 h := hd.of_le (by norm_num)
 have hdd : ContDiff ℝ 1 (deriv h) := Qy hd
 have j0 : ∀ t, t ∉ Ioo a b → deriv h t = 0 :=
  Qw (hd1.continuous_deriv le_rfl) hsupp
 have j1 := Qx hab hd1 hsupp x
 have j2 := Qx hab hdd j0 x
 have j3 : deriv (deriv h) = iteratedDeriv 2 h := by
  ext t; simp [iDs, iDz]
 rw [← j3]
 calc
  ((((2 * π * x : ℝ) : ℂ) * I) ^ 2) * (∫ t : ℝ, 𝐞 (x * t) • h t)
   = (((2 * π * x : ℝ) : ℂ) * I) * ((((2 * π * x : ℝ) : ℂ) * I) *
    ∫ t : ℝ, 𝐞 (x * t) • h t) := by ring
  _ = (((2 * π * x : ℝ) : ℂ) * I) * (-(∫ t : ℝ, 𝐞 (x * t) • deriv h t)) := by rw [j1]
  _ = -((((2 * π * x : ℝ) : ℂ) * I) * (∫ t : ℝ, 𝐞 (x * t) • deriv h t)) := by ring
  _ = ∫ t : ℝ, 𝐞 (x * t) • deriv (deriv h) t := by rw [j2, neg_neg]
lemma QB (g : ℝ → ℝ) (t : ℝ) :
  deriv (fun s => (g s : ℂ)) t = ((deriv g t : ℝ) : ℂ) := by
 by_cases hd : DifferentiableAt ℝ g t
 · exact (hd.hasDerivAt.ofReal_comp).deriv
 ·
  rw [deriv_zero_of_not_differentiableAt hd, Complex.ofReal_zero]
  refine deriv_zero_of_not_differentiableAt fun h => hd ?_
  have hre := (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).differentiableAt
  simpa [Function.comp_def] using hre
lemma QC (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
  iteratedDeriv k (fun s => (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
 induction k generalizing t with
 | zero => simp [iDz]
 | succ k ih =>
  rw [iDs, iDs]
  have heq : iteratedDeriv k (fun s => (f s : ℂ)) = fun s => ((iteratedDeriv k f s : ℝ) : ℂ) :=
   funext ih
  rw [heq]
  exact QB _ t
lemma QD {A : ℝ → ℝ → ℝ}
  (hA : ContDiff ℝ ∞ (Function.uncurry A)) :
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v => A p.1 v) p.2) := by
 have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
   fderiv ℝ (Function.uncurry A) p (0, 1)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry A)) :=
   hA.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd
 have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
   fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (0, 1)) p (0, 1)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (0, 1))) :=
   h1.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd
 have heq : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v => A p.1 v) p.2) =
   fun p : ℝ × ℝ =>
    fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (0, 1)) p (0, 1) := by
  ext ⟨u, v⟩
  have hd1 : ∀ s : ℝ, deriv (fun w => A u w) s = fderiv ℝ (Function.uncurry A) (u, s) (0, 1) := by
   intro s
   have hfd := (hA.differentiable (by simp) (u, s)).hasFDerivAt
   have j0 := hfd.comp s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s)).hasFDerivAt
   have j1 := j0.hasDerivAt
   simpa [Function.comp_def, Function.uncurry] using j1.deriv
  have j2 := (h1.differentiable (by simp) (u, v)).hasFDerivAt
  have j3 := j2.comp v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasFDerivAt
  have j4 := j3.hasDerivAt
  rw [iDs, iDo]
  have j5 : deriv (fun w => A u w) = fun s => fderiv ℝ (Function.uncurry A) (u, s) (0, 1) :=
   funext hd1
  rw [j5]
  simpa [Function.comp_def] using j4.deriv
 rw [heq]; exact h2
lemma QE {A : ℝ → ℝ → ℝ}
  (hA : ContDiff ℝ ∞ (Function.uncurry A)) :
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u => A u p.2) p.1) := by
 have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
   fderiv ℝ (Function.uncurry A) p (1, 0)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry A)) :=
   hA.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd
 have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
   fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (1, 0)) p (1, 0)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (1, 0))) :=
   h1.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd
 have heq : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u => A u p.2) p.1) =
   fun p : ℝ × ℝ =>
    fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry A) q (1, 0)) p (1, 0) := by
  ext ⟨u, v⟩
  have hd1 : ∀ s : ℝ, deriv (fun w => A w v) s = fderiv ℝ (Function.uncurry A) (s, v) (1, 0) := by
   intro s
   have hfd := (hA.differentiable (by simp) (s, v)).hasFDerivAt
   have j0 := hfd.comp s ((hasDerivAt_id s).prodMk (hasDerivAt_const s v)).hasFDerivAt
   have j1 := j0.hasDerivAt
   simpa [Function.comp_def, Function.uncurry] using j1.deriv
  have j2 := (h1.differentiable (by simp) (u, v)).hasFDerivAt
  have j3 := j2.comp u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)).hasFDerivAt
  have j4 := j3.hasDerivAt
  rw [iDs, iDo]
  have j5 : deriv (fun w => A w v) = fun s => fderiv ℝ (Function.uncurry A) (s, v) (1, 0) :=
   funext hd1
  rw [j5]
  simpa [Function.comp_def] using j4.deriv
 rw [heq]; exact h2
lemma QF {E : Type*} [NormedAddCommGroup E]
  {g : ℝ → ℝ → E} {a₁ b₁ a₂ b₂ : ℝ} (hc : Continuous (Function.uncurry g))
  (hsupp : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → g u v = 0) :
  Integrable (Function.uncurry g) (volume.prod volume) := by
 refine hc.integrable_of_hasCompactSupport ?_
 refine HasCompactSupport.of_support_subset_isCompact
  ((isCompact_Icc (a := a₁) (b := b₁)).prod (isCompact_Icc (a := a₂) (b := b₂))) ?_
 intro p hp
 have hne : g p.1 p.2 ≠ 0 := hp
 have j0 : p.1 ∈ Ioo a₁ b₁ ∧ p.2 ∈ Ioo a₂ b₂ := by
  by_contra hnot
  rw [not_and_or] at hnot
  exact hne (hsupp p.1 p.2 hnot)
 exact ⟨⟨j0.1.1.le, j0.1.2.le⟩, ⟨j0.2.1.le, j0.2.2.le⟩⟩
lemma QG {g : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ M : ℝ}
  (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hM : 0 ≤ M)
  (hsupp : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → g u v = 0)
  (hbd : ∀ u v, |g u v| ≤ M) :
  ∫ u : ℝ, ∫ v : ℝ, |g u v| ≤ (b₁ - a₁) * (b₂ - a₂) * M := by
 have h1 : ∀ u : ℝ, ∫ v : ℝ, |g u v| ≤
   Set.indicator (Ioc a₁ b₁) (fun _ => (b₂ - a₂) * M) u := by
  intro u
  by_cases hu : u ∈ Ioc a₁ b₁
  ·
   simp only [Set.indicator_of_mem hu]
   have j0 : ∫ v : ℝ, |g u v| = ∫ v in Ioc a₂ b₂, |g u v| := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext v
    by_cases hv : v ∈ Ioc a₂ b₂
    · simp [hv]
    ·
     have j1 : v ∉ Ioo a₂ b₂ := fun hm => hv ⟨hm.1, hm.2.le⟩
     simp [hv, hsupp u v (Or.inr j1)]
   rw [j0]
   by_cases hint : IntegrableOn (fun v => |g u v|) (Ioc a₂ b₂) volume
   ·
    calc
     ∫ v in Ioc a₂ b₂, |g u v|
      ≤ ∫ _ in Ioc a₂ b₂, M := setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun v _ => hbd u v
     _ = (b₂ - a₂) * M := by
       rw [setIntegral_const, sEq, Real.volume_real_Ioc_of_le hab₂]
   ·
    rw [integral_undef hint]
    exact mN (sub_nonneg.mpr hab₂) hM
  ·
   simp only [Set.indicator_of_notMem hu]
   have j1 : u ∉ Ioo a₁ b₁ := fun hm => hu ⟨hm.1, hm.2.le⟩
   have h0 : (fun v => |g u v|) = fun _ => 0 := by ext v; simp [hsupp u v (Or.inl j1)]
   rw [h0]; simp
 by_cases hint_u : Integrable (fun u => ∫ v : ℝ, |g u v|) volume
 ·
  have j2 : Integrable (Set.indicator (Ioc a₁ b₁) (fun _ : ℝ => (b₂ - a₂) * M)) volume :=
   (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  calc
   ∫ u : ℝ, ∫ v : ℝ, |g u v|
    ≤ ∫ u : ℝ, Set.indicator (Ioc a₁ b₁) (fun _ => (b₂ - a₂) * M) u :=
     integral_mono hint_u j2 h1
   _ = (b₁ - a₁) * ((b₂ - a₂) * M) := by
     rw [integral_indicator measurableSet_Ioc, setIntegral_const, sEq,
      Real.volume_real_Ioc_of_le hab₁]
   _ = (b₁ - a₁) * (b₂ - a₂) * M := by ring
 ·
  rw [integral_undef hint_u]
  exact mN (mN (sub_nonneg.mpr hab₁) (sub_nonneg.mpr hab₂)) hM
lemma QH {A : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ S₁ S₂ M : ℝ}
  (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hM : 0 ≤ M)
  (hA : ContDiff ℝ ∞ (Function.uncurry A))
  (hsupp : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → A u v = 0)
  (h00 : ∀ u v, |A u v| ≤ M)
  (h20 : ∀ u v, |iteratedDeriv 2 (fun u' => A u' v) u| ≤ M * S₁ ^ 2)
  (h02 : ∀ u v, |iteratedDeriv 2 (fun v' => A u v') v| ≤ M * S₂ ^ 2)
  (h22 : ∀ u v, |iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) u| ≤
   M * S₁ ^ 2 * S₂ ^ 2)
  (x y : ℝ) :
  (1 + (S₁⁻¹ * x) ^ 2) * (1 + (S₂⁻¹ * y) ^ 2) *
   ‖∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖ ≤
    4 * (b₁ - a₁) * (b₂ - a₂) * M := by
 set j0 : ℂ := ∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)
 have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
 have j1 : ∀ u v (z : ℂ),
   𝐞 (x * u + y * v) • z = 𝐞 (x * u) • (𝐞 (y * v) • z) := by
  intro u v z
  simp only [Csm, sEq, rFc]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
 have j2 : ∀ (c : ℝ) (f : ℝ → ℂ),
   (∫ t : ℝ, 𝐞 c • f t) = 𝐞 c • ∫ t : ℝ, f t := fun c f => by
  simp only [Csm, sEq, integral_const_mul]
 have j3 : Integrable (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A p.1 p.2 : ℂ))
   (volume.prod volume) := by
  refine QF
   (g := fun u v => 𝐞 (x * u + y * v) • (A u v : ℂ))
   (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) ?_ ?_
  ·
   change Continuous (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A p.1 p.2 : ℂ))
   simp only [Csm, sEq, rFc]
   have hAc : Continuous (Function.uncurry A) := hA.continuous
   have j4 : Continuous (fun p : ℝ × ℝ =>
     Complex.exp (↑(2 * π * (x * p.1 + y * p.2)) * I)) :=
    cE.comp ((cR.comp
     (cC.mul ((cC.mul cFs).add
      (cC.mul cSn)))).mul cC)
   exact j4.mul (cR.comp hAc)
  · intro u v hnot; simp [hsupp u v hnot]
 have j5 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
 have j6 : ∀ u, ContDiff ℝ 2 (fun v => (A u v : ℂ)) := fun u =>
  Complex.ofRealCLM.contDiff.comp
   ((hA.comp (contDiff_const.prodMk contDiff_id)).of_le j5)
 have j7 : ∀ v, ContDiff ℝ 2 (fun u => (A u v : ℂ)) := fun v =>
  Complex.ofRealCLM.contDiff.comp
   ((hA.comp (contDiff_id.prodMk contDiff_const)).of_le j5)
 have hT00 : ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * M := by
  have h1 : ‖j0‖ ≤ ∫ u : ℝ, ∫ v : ℝ, |A u v| := by
   calc
    ‖j0‖ ≤ ∫ u : ℝ, ‖∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖ :=
      nI _
    _ ≤ ∫ u : ℝ, ∫ v : ℝ, |A u v| := by
      have j8 : Integrable (fun u : ℝ => ∫ v : ℝ, |A u v|) volume :=
       (QF (g := fun u v => |A u v|)
        (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (continuous_abs.comp hA.continuous) (fun u v h => by simp [hsupp u v h])).integral_prod_left
      refine integral_mono j3.integral_prod_left.norm j8 fun u => ?_
      refine (nI _).trans (lEq ?_)
      congr 1; ext v
      rw [Csm, sEq, norm_mul, cNc, one_mul, cNr,
       rNa]
  exact h1.trans (QG hab₁ hab₂ hM hsupp h00)
 have j9 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v => A p.1 v) p.2) :=
  QD hA
 have j10 : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ →
   iteratedDeriv 2 (fun v' => A u v') v = 0 := by
  intro u v hnot
  rcases hnot with hu | hv
  ·
   have hz : (fun v' => A u v') = fun _ => 0 := funext fun v' => hsupp u v' (Or.inl hu)
   rw [hz]; simp
  ·
   have j11 : ContDiff ℝ 2 (fun v' => A u v') :=
    (hA.comp (contDiff_const.prodMk contDiff_id)).of_le j5
   have j12 : ContDiff ℝ 1 (fun v' => A u v') := j11.of_le (by norm_num)
   have hdd : ContDiff ℝ 1 (deriv (fun v' => A u v')) := Qy j11
   have hs1 := Qw (j12.continuous_deriv le_rfl)
    (fun w hw => hsupp u w (Or.inr hw))
   have hs2 := Qw (hdd.continuous_deriv le_rfl) hs1
   rw [iDs, iDo]
   exact hs2 v hv
 have j13 : (2 * π * y) ^ 2 * ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * (M * S₂ ^ 2) := by
  have j14 : ‖j0‖ ≤ ∫ u : ℝ, ‖∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)‖ := by
   have heq : j0 = ∫ u : ℝ, 𝐞 (x * u) • (∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)) := by
    simp only [j0, j1, j2]
   rw [heq]
   refine (nI _).trans (lEq ?_)
   congr 1; ext u
   rw [Csm, sEq, norm_mul, cNc, one_mul]
  have j15 : (2 * π * y) ^ 2 * ‖j0‖ ≤
    ∫ u : ℝ, (2 * π * y) ^ 2 * ‖∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)‖ := by
   rw [integral_const_mul]
   exact mL j14 (sN _)
  have j16 : Integrable (fun u : ℝ => ∫ v : ℝ, |iteratedDeriv 2 (fun v' => A u v') v|) volume :=
   (QF (g := fun u v => |iteratedDeriv 2 (fun v' => A u v') v|)
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (continuous_abs.comp j9.continuous) (fun u v h => by simp [j10 u v h])).integral_prod_left
  have j17 : Integrable (fun u : ℝ =>
    (2 * π * y) ^ 2 * ‖∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)‖) volume := by
   have h1 : Integrable (fun u : ℝ => ‖∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖) volume :=
    j3.integral_prod_left.norm
   have heq : ∀ u : ℝ, ‖∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)‖ =
     ‖∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖ := fun u => by
    simp_rw [j1, j2]
    rw [Csm, sEq, norm_mul, cNc, one_mul]
   simp_rw [heq]; exact h1.const_mul _
  have j18 : (∫ u : ℝ, (2 * π * y) ^ 2 * ‖∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)‖) ≤
    ∫ u : ℝ, ∫ v : ℝ, |iteratedDeriv 2 (fun v' => A u v') v| := by
   refine integral_mono j17 j16 fun u => ?_
   have hb := Qz hab₂ (j6 u) (fun v hv => by simp [hsupp u v (Or.inr hv)]) y
   refine hb.trans (lEq ?_)
   congr 1; ext v
   rw [QC, cNr, rNa]
  exact (j15.trans j18).trans (QG hab₁ hab₂ (by positivity) j10 h02)
 have j19 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u => A u p.2) p.1) :=
  QE hA
 have j20 : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ →
   iteratedDeriv 2 (fun u' => A u' v) u = 0 := by
  intro u v hnot
  rcases hnot with hu | hv
  ·
   have j11 : ContDiff ℝ 2 (fun u' => A u' v) :=
    (hA.comp (contDiff_id.prodMk contDiff_const)).of_le j5
   have j12 : ContDiff ℝ 1 (fun u' => A u' v) := j11.of_le (by norm_num)
   have hdd : ContDiff ℝ 1 (deriv (fun u' => A u' v)) := Qy j11
   have hs1 := Qw (j12.continuous_deriv le_rfl)
    (fun w hw => hsupp w v (Or.inl hw))
   have hs2 := Qw (hdd.continuous_deriv le_rfl) hs1
   rw [iDs, iDo]
   exact hs2 u hu
  ·
   have hz : (fun u' => A u' v) = fun _ => 0 := funext fun u' => hsupp u' v (Or.inr hv)
   rw [hz]; simp
 have j21 : (2 * π * x) ^ 2 * ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * (M * S₁ ^ 2) := by
  have j22 : j0 = ∫ v : ℝ, 𝐞 (y * v) • (∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)) := by
   have hs := integral_integral_swap
    (f := fun u v => 𝐞 (x * u + y * v) • (A u v : ℂ)) j3
   change j0 = _
   rw [show j0 = ∫ v : ℝ, ∫ u : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ) from hs]
   congr 1; ext v
   rw [← j2]; congr 1; ext u
   rw [j1, Csm, Csm, Csm, Csm,
    sEq, sEq, sEq, sEq]
   ring
  have j14 : ‖j0‖ ≤ ∫ v : ℝ, ‖∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)‖ := by
   rw [j22]
   refine (nI _).trans (lEq ?_)
   congr 1; ext v
   rw [Csm, sEq, norm_mul, cNc, one_mul]
  have j15 : (2 * π * x) ^ 2 * ‖j0‖ ≤
    ∫ v : ℝ, (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)‖ := by
   rw [integral_const_mul]
   exact mL j14 (sN _)
  have j23 : Integrable (fun p : ℝ × ℝ => |iteratedDeriv 2 (fun u' => A u' p.2) p.1|)
    (volume.prod volume) :=
   QF (g := fun u v => |iteratedDeriv 2 (fun u' => A u' v) u|)
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (continuous_abs.comp j19.continuous) (fun u v h => by simp [j20 u v h])
  have j17 : Integrable (fun v : ℝ =>
    (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)‖) volume := by
   have h1 : Integrable (fun v : ℝ => ‖∫ u : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖) volume :=
    j3.integral_prod_right.norm
   have heq : ∀ v : ℝ, ‖∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)‖ =
     ‖∫ u : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖ := fun v => by
    have : (∫ u : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)) =
      𝐞 (y * v) • (∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)) := by
     rw [← j2]; congr 1; ext u
     rw [j1, Csm, Csm, Csm, Csm,
      sEq, sEq, sEq, sEq]; ring
    rw [this, Csm, sEq, norm_mul, cNc, one_mul]
   simp_rw [heq]; exact h1.const_mul _
  have j18 : (∫ v : ℝ, (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A u v : ℂ)‖) ≤
    ∫ v : ℝ, ∫ u : ℝ, |iteratedDeriv 2 (fun u' => A u' v) u| := by
   refine integral_mono j17 j23.integral_prod_right fun v => ?_
   have hb := Qz hab₁ (j7 v) (fun u hu => by simp [hsupp u v (Or.inl hu)]) x
   refine hb.trans (lEq ?_)
   congr 1; ext u
   rw [QC, cNr, rNa]
  have j24 := integral_integral_swap
   (f := fun u v => |iteratedDeriv 2 (fun u' => A u' v) u|) j23
  exact ((j15.trans j18).trans (lEq j24.symm)).trans
   (QG hab₁ hab₂ (by positivity) j20 h20)
 have j25 : ContDiff ℝ ∞
   (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') p.2) p.1) :=
  QE (A := fun u v => iteratedDeriv 2 (fun v' => A u v') v) j9
 have j26 : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ →
   iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) u = 0 := by
  intro u v hnot
  rcases hnot with hu | hv
  ·
   have j11 : ContDiff ℝ 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) :=
    (j9.comp (contDiff_id.prodMk contDiff_const)).of_le j5
   have j12 : ContDiff ℝ 1 (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) :=
    j11.of_le (by norm_num)
   have hdd : ContDiff ℝ 1 (deriv (fun u' => iteratedDeriv 2 (fun v' => A u' v') v)) :=
    Qy j11
   have hs1 := Qw (j12.continuous_deriv le_rfl)
    (fun w hw => j10 w v (Or.inl hw))
   have hs2 := Qw (hdd.continuous_deriv le_rfl) hs1
   rw [iDs, iDo]
   exact hs2 u hu
  ·
   have hz : (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) = fun _ => 0 :=
    funext fun u' => j10 u' v (Or.inr hv)
   rw [hz]; simp
 have j27 : (2 * π * x) ^ 2 * (2 * π * y) ^ 2 * ‖j0‖ ≤
   (b₁ - a₁) * (b₂ - a₂) * (M * S₁ ^ 2 * S₂ ^ 2) := by
  let A02 : ℝ → ℝ → ℝ := fun u v => iteratedDeriv 2 (fun v' => A u v') v
  have j28 : Integrable (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A02 p.1 p.2 : ℂ))
    (volume.prod volume) := by
   refine QF
    (g := fun u v => 𝐞 (x * u + y * v) • (A02 u v : ℂ))
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) ?_ ?_
   ·
    change Continuous (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A02 p.1 p.2 : ℂ))
    simp only [Csm, sEq, rFc]
    have j4 : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (↑(2 * π * (x * p.1 + y * p.2)) * I)) :=
     cE.comp ((cR.comp
      (cC.mul ((cC.mul cFs).add
       (cC.mul cSn)))).mul cC)
    exact j4.mul (cR.comp j9.continuous)
   · intro u v hnot; simp [A02, j10 u v hnot]
  have j29 : ((((2 * π * y : ℝ) : ℂ) * I) ^ 2) * j0 =
    ∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ) := by
   have h1 : ((((2 * π * y : ℝ) : ℂ) * I) ^ 2) * j0 =
     ∫ u : ℝ, 𝐞 (x * u) • ((((2 * π * y : ℝ) : ℂ) * I) ^ 2 *
      ∫ v : ℝ, 𝐞 (y * v) • (A u v : ℂ)) := by
    simp only [j0, j1, j2]
    rw [← integral_const_mul]
    congr 1; ext u
    simp only [Csm, sEq]; ring
   rw [h1]
   congr 1; ext u
   rw [QA hab₂ (j6 u) (fun v hv => by simp [hsupp u v (Or.inr hv)]) y]
   rw [← j2]
   congr 1; ext v
   rw [QC, ← j1]
  have j30 : (2 * π * y) ^ 2 * ‖j0‖ =
    ‖∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)‖ := by
   rw [← j29, norm_mul, norm_pow, norm_mul, cNr, Complex.norm_I, mul_one,
    rNa, sq_abs]
  rw [mul_assoc, j30]
  have j22 : (∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)) =
    ∫ v : ℝ, 𝐞 (y * v) • (∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)) := by
   rw [integral_integral_swap (f := fun u v => 𝐞 (x * u + y * v) • (A02 u v : ℂ)) j28]
   congr 1; ext v
   rw [← j2]; congr 1; ext u
   simp only [Csm, sEq, rFc]
   have : Complex.exp (↑(2 * π * (x * u + y * v)) * I) =
     Complex.exp (↑(2 * π * y * v) * I) * Complex.exp (↑(2 * π * x * u) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
   rw [this]; ring
  have j14 : ‖∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)‖ ≤
    ∫ v : ℝ, ‖∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)‖ := by
   rw [j22]
   refine (nI _).trans (lEq ?_)
   congr 1; ext v
   rw [Csm, sEq, norm_mul, cNc, one_mul]
  have j15 : (2 * π * x) ^ 2 * ‖∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)‖ ≤
    ∫ v : ℝ, (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)‖ := by
   rw [integral_const_mul]
   exact mL j14 (sN _)
  have j31 : Integrable
    (fun p : ℝ × ℝ => |iteratedDeriv 2 (fun u' => A02 u' p.2) p.1|) (volume.prod volume) :=
   QF (g := fun u v => |iteratedDeriv 2 (fun u' => A02 u' v) u|)
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (continuous_abs.comp j25.continuous) (fun u v h => by simp [A02, j26 u v h])
  have j17 : Integrable (fun v : ℝ =>
    (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)‖) volume := by
   have h1 : Integrable (fun v : ℝ => ‖∫ u : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)‖) volume :=
    j28.integral_prod_right.norm
   have heq : ∀ v : ℝ, ‖∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)‖ =
     ‖∫ u : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)‖ := fun v => by
    have : (∫ u : ℝ, 𝐞 (x * u + y * v) • (A02 u v : ℂ)) =
      𝐞 (y * v) • (∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)) := by
     rw [← j2]; congr 1; ext u
     simp only [Csm, sEq, rFc]
     have : Complex.exp (↑(2 * π * (x * u + y * v)) * I) =
       Complex.exp (↑(2 * π * y * v) * I) * Complex.exp (↑(2 * π * x * u) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
     rw [this]; ring
    rw [this, Csm, sEq, norm_mul, cNc, one_mul]
   simp_rw [heq]; exact h1.const_mul _
  have j32 : ∀ v, ContDiff ℝ 2 (fun u => (A02 u v : ℂ)) := fun v =>
   Complex.ofRealCLM.contDiff.comp
    ((j9.comp (contDiff_id.prodMk contDiff_const)).of_le j5)
  have j18 : (∫ v : ℝ, (2 * π * x) ^ 2 * ‖∫ u : ℝ, 𝐞 (x * u) • (A02 u v : ℂ)‖) ≤
    ∫ v : ℝ, ∫ u : ℝ, |iteratedDeriv 2 (fun u' => A02 u' v) u| := by
   refine integral_mono j17 j31.integral_prod_right fun v => ?_
   have hb := Qz hab₁ (j32 v)
    (fun u hu => by simp [A02, j10 u v (Or.inl hu)]) x
   refine hb.trans (lEq ?_)
   congr 1; ext u
   rw [QC, cNr, rNa]
  have j24 := integral_integral_swap
   (f := fun u v => |iteratedDeriv 2 (fun u' => A02 u' v) u|) j31
  exact ((j15.trans j18).trans (lEq j24.symm)).trans
   (QG hab₁ hab₂ (by positivity) j26 h22)
 have hB02 : (S₂⁻¹ * y) ^ 2 * ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * M := by
  have h1 : (S₂⁻¹ * y) ^ 2 * ‖j0‖ ≤ S₂⁻¹ ^ 2 * ((2 * π * y) ^ 2 * ‖j0‖) := by
   rw [← mul_assoc]
   refine mR ?_ (nN _)
   rw [mul_pow, mul_pow]
   have hy : y ^ 2 ≤ (2 * π) ^ 2 * y ^ 2 := by nlinarith [sN y, hpi]
   exact mL hy (sN S₂⁻¹)
  refine h1.trans ((mL j13 (sN S₂⁻¹)).trans (lEq ?_))
  field_simp [hS₂.ne']
 have hB20 : (S₁⁻¹ * x) ^ 2 * ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * M := by
  have h1 : (S₁⁻¹ * x) ^ 2 * ‖j0‖ ≤ S₁⁻¹ ^ 2 * ((2 * π * x) ^ 2 * ‖j0‖) := by
   rw [← mul_assoc]
   refine mR ?_ (nN _)
   rw [mul_pow, mul_pow]
   have hx : x ^ 2 ≤ (2 * π) ^ 2 * x ^ 2 := by nlinarith [sN x, hpi]
   exact mL hx (sN S₁⁻¹)
  refine h1.trans ((mL j21 (sN S₁⁻¹)).trans (lEq ?_))
  field_simp [hS₁.ne']
 have hB22 : (S₁⁻¹ * x) ^ 2 * (S₂⁻¹ * y) ^ 2 * ‖j0‖ ≤ (b₁ - a₁) * (b₂ - a₂) * M := by
  have h1 : (S₁⁻¹ * x) ^ 2 * (S₂⁻¹ * y) ^ 2 * ‖j0‖ ≤
    S₁⁻¹ ^ 2 * S₂⁻¹ ^ 2 * ((2 * π * x) ^ 2 * (2 * π * y) ^ 2 * ‖j0‖) := by
   rw [← mul_assoc]
   refine mR ?_ (nN _)
   have hx : (S₁⁻¹ * x) ^ 2 ≤ S₁⁻¹ ^ 2 * (2 * π * x) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mL (by nlinarith [sN x, hpi]) (sN S₁⁻¹)
   have hy : (S₂⁻¹ * y) ^ 2 ≤ S₂⁻¹ ^ 2 * (2 * π * y) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mL (by nlinarith [sN y, hpi]) (sN S₂⁻¹)
   have hprod := mul_le_mul hx hy (sN _) (by positivity)
   linarith
  refine h1.trans ((mL j27 (by positivity)).trans (lEq ?_))
  field_simp [hS₁.ne', hS₂.ne']
 linarith
lemma QI {S : ℝ} (hS : 0 < S) :
  Integrable (fun x : ℝ => (1 + (S⁻¹ * x) ^ 2)⁻¹) volume ∧
   (∫ x : ℝ, (1 + (S⁻¹ * x) ^ 2)⁻¹) = S * π := by
 have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
 have j0 : ∫ u : ℝ, (1 + u ^ 2)⁻¹ = π := integral_univ_inv_one_add_sq
 have j1 := (integrable_comp_mul_left_iff (g := fun u : ℝ => (1 + u ^ 2)⁻¹) (inv_ne_zero hS.ne')).mpr h1
 refine ⟨j1, ?_⟩
 rw [Measure.integral_comp_mul_left (g := fun u : ℝ => (1 + u ^ 2)⁻¹) S⁻¹,
  inv_inv, aOp hS, sEq, j0]
lemma QJ {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
  Integrable (fun p : R2 => (1 + (S₁⁻¹ * p 0) ^ 2)⁻¹ * (1 + (S₂⁻¹ * p 1) ^ 2)⁻¹) volume ∧
   (∫ p : R2, (1 + (S₁⁻¹ * p 0) ^ 2)⁻¹ * (1 + (S₂⁻¹ * p 1) ^ 2)⁻¹) =
    S₁ * S₂ * π ^ 2 := by
 obtain ⟨hi1, hv1⟩ := QI hS₁
 obtain ⟨hi2, hv2⟩ := QI hS₂
 have j0 : Integrable (fun p : ℝ × ℝ => (1 + (S₁⁻¹ * p.1) ^ 2)⁻¹ * (1 + (S₂⁻¹ * p.2) ^ 2)⁻¹)
   (volume.prod volume) := hi1.mul_prod hi2
 have j1 : Integrable (fun p : R2 => (1 + (S₁⁻¹ * p 0) ^ 2)⁻¹ * (1 + (S₂⁻¹ * p 1) ^ 2)⁻¹)
   volume := (Qo _).mpr j0
 refine ⟨j1, ?_⟩
 rw [Qn j1]
 simp only [Q1, mk2_apply_one, integral_const_mul, integral_mul_const, hv1, hv2]
 ring
def QK (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)
def QL (t : ℝ) : ℝ := QK t
def QM (t : ℝ) : ℝ := QK (2 * t) - QK t
lemma QN : ContDiff ℝ ∞ QK :=
 Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma QO : ContDiff ℝ ∞ QL := QN
lemma QP : ContDiff ℝ ∞ QM :=
 (QN.comp (contDiff_const.mul contDiff_id)).sub QN
lemma QQ (t : ℝ) : 0 ≤ QK t := sTn _
lemma QR (t : ℝ) : QK t ≤ 1 := sTl _
lemma QS {t : ℝ} (ht : t ≤ 1 / 4) : QK t = 0 :=
 Real.smoothTransition.zero_of_nonpos (by linarith)
lemma QT {t : ℝ} (ht : 1 / 2 ≤ t) : QK t = 1 :=
 Real.smoothTransition.one_of_one_le (by linarith)
lemma QU {t : ℝ} (ht : 0 ≤ t) : 0 ≤ QM t := by
 unfold QM QK
 have : 4 * t - 1 ≤ 4 * (2 * t) - 1 := by linarith
 linarith [Real.smoothTransition.monotone this]
lemma QV (t : ℝ) : QM t ≤ 1 := by
 unfold QM; linarith [QR (2 * t), QQ t]
lemma QW {t : ℝ} (ht : t ≤ 1 / 8) : QM t = 0 := by
 unfold QM
 rw [QS (by linarith), QS (by linarith), sub_self]
lemma QX {t : ℝ} (ht : 1 / 2 ≤ t) : QM t = 0 := by
 unfold QM
 rw [QT (by linarith), QT ht, sub_self]
lemma QY (t : ℝ) (J : ℕ) :
  QL t + ∑ j ∈ Finset.range J, QM ((2 : ℝ) ^ j * t) = QK ((2 : ℝ) ^ J * t) := by
 induction J with
 | zero => simp [QL]
 | succ J ih =>
  rw [Finset.sum_range_succ, ← add_assoc, ih]
  unfold QM
  have j0 : 2 * ((2 : ℝ) ^ J * t) = (2 : ℝ) ^ (J + 1) * t := by rw [pow_succ]; ring
  rw [j0]; ring
def QZ (δ t : ℝ) : ℝ := (max t 0) ^ δ * QM t
lemma Z0 (δ t : ℝ) (ht : t ∉ Ioo ((1 : ℝ) / 8) (1 / 2)) : QZ δ t = 0 := by
 simp only [mem_Ioo, not_and_or, not_lt] at ht
 unfold QZ
 rcases ht with h1 | h2
 · rw [QW h1, mul_zero]
 · rw [QX h2, mul_zero]
lemma Z1 {δ : ℝ} (t : ℝ) : 0 ≤ QZ δ t := by
 by_cases ht : t ≤ 1 / 8
 · rw [Z0 δ t (fun h => absurd h.1 (not_lt.mpr ht))]
 ·
  push Not at ht
  unfold QZ
  exact mN (rRn (lMr _ _) δ) (QU (by linarith))
lemma Z2 {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : QZ δ t ≤ 1 := by
 by_cases ht : t ∈ Ioo ((1 : ℝ) / 8) (1 / 2)
 ·
  unfold QZ
  have hm : max t 0 = t := max_eq_left (by linarith [ht.1])
  rw [hm]
  have hp1 : t ^ δ ≤ 1 := Real.rpow_le_one (by linarith [ht.1]) (by linarith [ht.2]) hδ.le
  have hp2 : QM t ≤ 1 := QV t
  have hnn : 0 ≤ QM t := QU (by linarith [ht.1])
  nlinarith [rRn (by linarith [ht.1] : (0 : ℝ) ≤ t) δ]
 · rw [Z0 δ t ht]; norm_num
lemma Z3 (δ : ℝ) : ContDiff ℝ ∞ (QZ δ) := by
 rw [contDiff_iff_contDiffAt]
 intro t
 by_cases ht : t ≤ 1 / 16
 ·
  have hev : QZ δ =ᶠ[𝓝 t] 0 := by
   filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 8)] with u hu
   exact Z0 δ u (fun hm => absurd hm.1 (not_lt.mpr hu.le))
  exact contDiffAt_const.congr_of_eventuallyEq hev
 ·
  push Not at ht
  have j0 : (0 : ℝ) < t := by linarith
  have hev : QZ δ =ᶠ[𝓝 t] (fun u => u ^ δ * QM u) := by
   filter_upwards [Ioi_mem_nhds j0] with u hu
   simp only [QZ, max_eq_left (mem_Ioi.mp hu).le]
  have hcd : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ δ * QM u) t :=
   (contDiffAt_id.rpow_const_of_ne j0.ne').mul QP.contDiffAt
  exact hcd.congr_of_eventuallyEq hev
def m0 (δ : ℝ) (ξ : R2) : ℝ := (max (1 - ‖ξ‖ ^ 2) 0) ^ δ * QL (1 - ‖ξ‖ ^ 2)
def mj (δ : ℝ) (j : ℕ) (ξ : R2) : ℝ := QZ δ ((2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2))
lemma Z4 (δ : ℝ) : ContDiff ℝ ∞ (m0 δ) := by
 have h1 : ContDiff ℝ ∞ (fun t : ℝ => (max t 0) ^ δ * QL t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ≤ 1 / 8
  ·
   have hev : (fun u : ℝ => (max u 0) ^ δ * QL u) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with u hu
    simp [QL, QS hu.le]
   exact contDiffAt_const.congr_of_eventuallyEq hev
  ·
   push Not at ht
   have j0 : (0 : ℝ) < t := by linarith
   have hev : (fun u : ℝ => (max u 0) ^ δ * QL u) =ᶠ[𝓝 t] (fun u => u ^ δ * QL u) := by
    filter_upwards [Ioi_mem_nhds j0] with u hu
    simp [max_eq_left (mem_Ioi.mp hu).le]
   exact ((contDiffAt_id.rpow_const_of_ne j0.ne').mul QO.contDiffAt).congr_of_eventuallyEq hev
 have j1 : ContDiff ℝ ∞ (fun ξ : R2 => 1 - ‖ξ‖ ^ 2) :=
  contDiff_const.sub (contDiff_id.norm_sq ℝ)
 exact h1.comp j1
lemma Z5 (δ : ℝ) {ξ : R2} (hξ : 3 / 4 ≤ ‖ξ‖ ^ 2) : m0 δ ξ = 0 := by
 unfold m0 QL
 rw [QS (by linarith), mul_zero]
lemma Z6 (δ : ℝ) (j : ℕ) : ContDiff ℝ ∞ (mj δ j) := by
 have j0 : ContDiff ℝ ∞ (fun ξ : R2 => (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2)) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
 exact (Z3 δ).comp j0
lemma Z7 (δ : ℝ) (j : ℕ) {ξ : R2}
  (hξ : ¬ (1 / 8 < (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) ∧ (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) < 1 / 2)) :
  mj δ j ξ = 0 :=
 Z0 δ _ hξ
lemma Z8 (δ : ℝ) (j : ℕ) (ξ : R2) : 0 ≤ mj δ j ξ := Z1 _
lemma Z9 {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (ξ : R2) : mj δ j ξ ≤ 1 := Z2 hδ _
lemma Za (δ : ℝ) (j : ℕ) (ξ : R2) : mj δ j (-ξ) = mj δ j ξ := by
 simp [mj, norm_neg]
lemma Zb (δ : ℝ) (j : ℕ) (θ : ℝ) (ξ : R2) : mj δ j (Qc θ ξ) = mj δ j ξ := by
 simp [mj]
lemma Zc (δ : ℝ) (J : ℕ) (ξ : R2) :
  m0 δ ξ + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(j : ℝ) * δ) * mj δ j ξ =
   (max (1 - ‖ξ‖ ^ 2) 0) ^ δ * QK ((2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2)) := by
 have j0 : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) * δ) * mj δ j ξ =
   (max (1 - ‖ξ‖ ^ 2) 0) ^ δ * QM ((2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2)) := by
  intro j
  unfold mj QZ
  have j1 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have j2 : max ((2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2)) 0 = (2 : ℝ) ^ j * max (1 - ‖ξ‖ ^ 2) 0 := by
   rw [mul_max_of_nonneg _ _ j1.le, mul_zero]
  rw [j2, Real.mul_rpow j1.le (lMr _ _)]
  have j3 : (2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ j) ^ δ = 1 := by
   rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
   have : -(j : ℝ) * δ + (j : ℝ) * δ = 0 := by ring
   rw [this, Real.rpow_zero]
  calc
   (2 : ℝ) ^ (-(j : ℝ) * δ) * (((2 : ℝ) ^ j) ^ δ * max (1 - ‖ξ‖ ^ 2) 0 ^ δ *
     QM ((2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2)))
    = ((2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ j) ^ δ) *
     (max (1 - ‖ξ‖ ^ 2) 0 ^ δ * QM ((2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2))) := by ring
   _ = _ := by rw [j3, one_mul]
 simp_rw [j0]
 rw [← Finset.mul_sum, show m0 δ ξ = (max (1 - ‖ξ‖ ^ 2) 0) ^ δ * QL (1 - ‖ξ‖ ^ 2) from rfl,
  ← mul_add, QY]
lemma Zd (δ : ℝ) :
  Integrable (𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ))) volume := by
 let A : ℝ → ℝ → ℝ := fun u v => m0 δ (Q0 u v)
 have hA : ContDiff ℝ ∞ (Function.uncurry A) := by
  have hmk : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Q0 p.1 p.2) := by
   let L : (ℝ × ℝ) →L[ℝ] R2 :=
    (LinearMap.toContinuousLinearMap
     {
      toFun := fun p => Q0 p.1 p.2
      map_add' := fun p q => (Q2 p.1 p.2 q.1 q.2).symm
      map_smul' := fun c p => (Q3 c p.1 p.2).symm })
   exact L.contDiff
  exact (Z4 δ).comp hmk
 have j0 : ∀ u v, u ∉ Ioo (-1 : ℝ) 1 ∨ v ∉ Ioo (-1 : ℝ) 1 → A u v = 0 := by
  intro u v hnot
  apply Z5
  rw [Q6]
  rcases hnot with hu | hv
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hu
   rcases hu with h1 | h1 <;> nlinarith [sN v]
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hv
   rcases hv with h1 | h1 <;> nlinarith [sN u]
 have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
 have j1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v' => A p.1 v') p.2) :=
  QD hA
 have j2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u' => A u' p.2) p.1) :=
  QE hA
 have j3 : ContDiff ℝ ∞
   (fun p : ℝ × ℝ => iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') p.2) p.1) :=
  QE (A := fun u v => iteratedDeriv 2 (fun v' => A u v') v) j1
 have j4 : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) →
   (∀ u v, u ∉ Ioo (-1 : ℝ) 1 ∨ v ∉ Ioo (-1 : ℝ) 1 → F u v = 0) →
   ∃ M : ℝ, 0 ≤ M ∧ ∀ u v, |F u v| ≤ M := by
  intro F hFc hFs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_abs.comp hFc).continuousOn
  refine ⟨max M 0, lMr _ _, fun u v => ?_⟩
  by_cases hmem : u ∈ Ioo (-1 : ℝ) 1 ∧ v ∈ Ioo (-1 : ℝ) 1
  ·
   have h1 := hM (u, v) ⟨⟨hmem.1.1.le, hmem.1.2.le⟩, ⟨hmem.2.1.le, hmem.2.2.le⟩⟩
   simp only [Function.comp_apply, Function.uncurry_apply_pair, rNa, abs_abs] at h1
   exact h1.trans (lMl _ _)
  ·
   rw [not_and_or] at hmem
   rw [hFs u v hmem, abs_zero]
   exact lMr _ _
 have j5 : ∀ (F : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry F) →
   (∀ u v, u ∉ Ioo (-1 : ℝ) 1 ∨ v ∉ Ioo (-1 : ℝ) 1 → F u v = 0) →
   (∀ u v, u ∉ Ioo (-1 : ℝ) 1 ∨ v ∉ Ioo (-1 : ℝ) 1 → iteratedDeriv 2 (fun v' => F u v') v = 0) ∧
   (∀ u v, u ∉ Ioo (-1 : ℝ) 1 ∨ v ∉ Ioo (-1 : ℝ) 1 → iteratedDeriv 2 (fun u' => F u' v) u = 0) := by
  intro F hF hFs
  have j6 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  constructor
  ·
   intro u v hnot
   rcases hnot with hu | hv
   ·
    have hz : (fun v' => F u v') = fun _ => 0 := funext fun v' => hFs u v' (Or.inl hu)
    rw [hz]; simp
   ·
    have j7 : ContDiff ℝ 2 (fun v' => F u v') :=
     (hF.comp (contDiff_const.prodMk contDiff_id)).of_le j6
    have j8 : ContDiff ℝ 1 (fun v' => F u v') := j7.of_le (by norm_num)
    have hdd : ContDiff ℝ 1 (deriv (fun v' => F u v')) := Qy j7
    have hs1 := Qw (j8.continuous_deriv le_rfl)
     (fun w hw => hFs u w (Or.inr hw))
    rw [iDs, iDo]
    exact Qw (hdd.continuous_deriv le_rfl) hs1 v hv
  ·
   intro u v hnot
   rcases hnot with hu | hv
   ·
    have j7 : ContDiff ℝ 2 (fun u' => F u' v) :=
     (hF.comp (contDiff_id.prodMk contDiff_const)).of_le j6
    have j8 : ContDiff ℝ 1 (fun u' => F u' v) := j7.of_le (by norm_num)
    have hdd : ContDiff ℝ 1 (deriv (fun u' => F u' v)) := Qy j7
    have hs1 := Qw (j8.continuous_deriv le_rfl)
     (fun w hw => hFs w v (Or.inl hw))
    rw [iDs, iDo]
    exact Qw (hdd.continuous_deriv le_rfl) hs1 u hu
   ·
    have hz : (fun u' => F u' v) = fun _ => 0 := funext fun u' => hFs u' v (Or.inr hv)
    rw [hz]; simp
 obtain ⟨hA02s, hA20s⟩ := j5 A hA j0
 obtain ⟨_, hA22s⟩ := j5 (fun u v => iteratedDeriv 2 (fun v' => A u v') v) j1 hA02s
 obtain ⟨M00, hM00, hb00⟩ := j4 A hA.continuous j0
 obtain ⟨M02, hM02, hb02⟩ := j4 (fun u v => iteratedDeriv 2 (fun v' => A u v') v)
  j1.continuous hA02s
 obtain ⟨M20, hM20, hb20⟩ := j4 (fun u v => iteratedDeriv 2 (fun u' => A u' v) u)
  j2.continuous hA20s
 obtain ⟨M22, hM22, hb22⟩ := j4
  (fun u v => iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => A u' v') v) u)
  j3.continuous hA22s
 let M : ℝ := max (max M00 M02) (max M20 M22)
 have hM : 0 ≤ M := lTr hM00 (lTr (lMl _ _) (lMl _ _))
 have j9 : Integrable (fun ξ : R2 => (m0 δ ξ : ℂ)) volume := by
  refine (Qo _).mpr ?_
  exact QF (g := fun u v => (A u v : ℂ))
   (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1)
   (cR.comp hA.continuous) (fun u v h => by simp [j0 u v h])
 have j10 : Continuous (𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ))) := by
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 j9)]
  exact bCc _
 obtain ⟨hdom_int, _⟩ := QJ (S₁ := 1) (S₂ := 1) zLt zLt
 refine (hdom_int.const_mul (16 * M)).mono' j10.aestronglyMeasurable (Ev fun x => ?_)
 have j11 : 𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ)) x =
   ∫ u : ℝ, ∫ v : ℝ, 𝐞 (x 0 * u + x 1 * v) • (A u v : ℂ) := by
  rw [rFi]
  have j12 : Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • (m0 δ ξ : ℂ)) volume := by
   refine j9.norm.mono' ?_ (Ev fun ξ => ?_)
   ·
    have hc : Continuous (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • (m0 δ ξ : ℂ)) := by
     simp only [Csm, sEq, rFc]
     have j13 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cId.inner cC))).mul cC)
     exact j13.mul (cR.comp (Z4 δ).continuous)
    exact hc.aestronglyMeasurable
   · rw [Csm, sEq, norm_mul, cNc, one_mul]
  rw [Qn j12]
  congr 1; ext u; congr 1; ext v
  rw [Q4, Q1, mk2_apply_one]
  congr 2; ring
 rw [j11]
 have j14 := QH (A := A) (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1)
  (S₁ := 1) (S₂ := 1) (M := M) (by norm_num) (by norm_num) zLt zLt hM
  hA j0
  (fun u v => (hb00 u v).trans (lTr (lMl _ _) (lMl _ _)))
  (fun u v => by
   rw [one_pow, mul_one]
   exact (hb20 u v).trans (lTr (lMl _ _) (lMr _ _)))
  (fun u v => by
   rw [one_pow, mul_one]
   exact (hb02 u v).trans (lTr (lMr _ _) (lMl _ _)))
  (fun u v => by
   rw [one_pow, mul_one, mul_one]
   exact (hb22 u v).trans (lTr (lMr _ _) (lMr _ _)))
  (x 0) (x 1)
 have j15 : (0 : ℝ) < 1 + (1⁻¹ * x 0) ^ 2 := by positivity
 have j16 : (0 : ℝ) < 1 + (1⁻¹ * x 1) ^ 2 := by positivity
 have j17 : (0 : ℝ) < (1 + (1⁻¹ * x 0) ^ 2) * (1 + (1⁻¹ * x 1) ^ 2) := mul_pos j15 j16
 rw [show 16 * M * ((1 + (1⁻¹ * x 0) ^ 2)⁻¹ * (1 + (1⁻¹ * x 1) ^ 2)⁻¹) =
   (4 * (1 - (-1 : ℝ)) * (1 - (-1 : ℝ)) * M) /
    ((1 + (1⁻¹ * x 0) ^ 2) * (1 + (1⁻¹ * x 1) ^ 2)) by
   rw [div_eq_mul_inv, mul_inv]; ring]
 rw [le_div_iff₀ j17, mul_comm]
 exact j14
def Ze (t : ℝ) : ℝ := Real.smoothTransition (1 + t) * (1 - Real.smoothTransition t)
lemma Zf : ContDiff ℝ ∞ Ze :=
 (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
  (contDiff_const.sub Real.smoothTransition.contDiff)
lemma Zg (t : ℝ) : 0 ≤ Ze t :=
 mN (sTn _) (sub_nonneg.mpr (sTl _))
lemma Zh {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : Ze t = 0 := by
 simp only [mem_Ioo, not_and_or, not_lt] at ht
 unfold Ze
 rcases ht with h1 | h2
 · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
 · rw [Real.smoothTransition.one_of_one_le h2, sub_self, mul_zero]
lemma Zi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < Ze t :=
 mul_pos (Real.smoothTransition.pos_of_pos (by linarith [ht.1]))
  (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one ht.2))
lemma Zj : Ze 0 = 1 := by
 unfold Ze
 rw [add_zero, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero, mul_one]
lemma Zk {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Ze t + Ze (t - 1) = 1 := by
 unfold Ze
 rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + t),
  show 1 + (t - 1) = t by ring,
  Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
 ring
lemma Zl {N : ℕ} {t : ℝ} (ht : |t| ≤ (N : ℝ)) :
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Ze (t - (k : ℝ)) = 1 := by
 have hle : -(N : ℝ) ≤ t ∧ t ≤ (N : ℝ) := abs_le.mp ht
 set n : ℤ := ⌊t⌋
 have j0 : (n : ℝ) ≤ t := Int.floor_le t
 have j1 : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
 have j2 : -(N : ℤ) ≤ n := Int.le_floor.mpr (by exact_mod_cast hle.1)
 have j3 : n ≤ (N : ℤ) := by
  have : (n : ℝ) ≤ ((N : ℤ) : ℝ) := j0.trans (by exact_mod_cast hle.2)
  exact_mod_cast this
 by_cases htop : n = (N : ℤ)
 ·
  have j4 : t = (N : ℝ) := by
   have h1 : (N : ℝ) ≤ t := by exact_mod_cast (htop ▸ j0)
   linarith [hle.2]
  rw [Finset.sum_eq_single (N : ℤ)]
  · simp [j4, Zj]
  ·
   intro k hk hne
   have j5 : k ≤ (N : ℤ) - 1 := by
    have h1 : k ≤ (N : ℤ) := (Finset.mem_Icc.mp hk).2
    omega
   have hk_r : (k : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast j5
   exact Zh (fun hm => by linarith [hm.2, j4])
  ·
   intro hnot
   exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
 ·
  have j6 : n + 1 ≤ (N : ℤ) := by omega
  have j7 : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨j2, j3⟩
  have j8 : n + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
   Finset.mem_Icc.mpr ⟨by omega, j6⟩
  have j9 : ({n, n + 1} : Finset ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
   intro k hk
   simp only [Finset.mem_insert, Finset.mem_singleton] at hk
   rcases hk with rfl | rfl <;> assumption
  rw [← Finset.sum_subset j9]
  ·
   rw [Finset.sum_pair (by omega : n ≠ n + 1)]
   have hsh : t - ((n + 1 : ℤ) : ℝ) = (t - (n : ℝ)) - 1 := by push_cast; ring
   rw [hsh]
   exact Zk (by linarith) (by linarith)
  ·
   intro k _ hk_not
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
   apply Zh
   intro hm
   have j10 : k ≤ n - 1 ∨ n + 2 ≤ k := by omega
   rcases j10 with h1 | h2
   ·
    have h1r : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h1
    linarith [hm.2, j0]
   ·
    have h2r : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith [hm.1, j1]
lemma Zm : ContDiff ℝ ∞ (fun v : R2 => v 0) := by
 let L : R2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {
   toFun := fun v => v 0
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 exact L.contDiff
lemma Zn : ContDiff ℝ ∞ (fun v : R2 => v 1) := by
 let L : R2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {
   toFun := fun v => v 1
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
 exact L.contDiff
lemma Zo : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Q0 p.1 p.2) := by
 let L : (ℝ × ℝ) →L[ℝ] R2 := LinearMap.toContinuousLinearMap
  {
   toFun := fun p => Q0 p.1 p.2
   map_add' := fun p q => (Q2 p.1 p.2 q.1 q.2).symm
   map_smul' := fun c p => (Q3 c p.1 p.2).symm }
 exact L.contDiff
def Zp (ξ : R2) : ℝ := Real.smoothTransition (4 * ‖ξ‖ ^ 2 - 1)
lemma Zq : ContDiff ℝ ∞ Zp :=
 Real.smoothTransition.contDiff.comp
  ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub contDiff_const)
lemma Zr (ξ : R2) : 0 ≤ Zp ξ := sTn _
lemma Zs (ξ : R2) : Zp ξ ≤ 1 := sTl _
lemma Zt (θ : ℝ) (ξ : R2) : Zp (Qc θ ξ) = Zp ξ := by
 simp [Zp]
lemma Zu {ξ : R2} (h : 1 / 2 ≤ ‖ξ‖ ^ 2) : Zp ξ = 1 :=
 Real.smoothTransition.one_of_one_le (by linarith)
lemma Zv {ξ : R2} (h : ‖ξ‖ ^ 2 ≤ 1 / 4) : Zp ξ = 0 :=
 Real.smoothTransition.zero_of_nonpos (by linarith)
def Zw (ξ : R2) : ℝ :=
 Zp ξ * (if 0 < ξ 0 then Ze (2 * (ξ 1 / ξ 0)) else 0)
lemma Zx (ξ : R2) : 0 ≤ Zw ξ := by
 unfold Zw
 split_ifs
 · exact mN (Zr ξ) (Zg _)
 · simp
lemma Zy : ContDiff ℝ ∞ Zw := by
 rw [contDiff_iff_contDiffAt]
 intro ξ
 by_cases h0 : 0 < ξ 0
 ·
  have j0 : IsOpen {v : R2 | 0 < v 0} :=
   isOpen_lt cC Zm.continuous
  have hev : Zw =ᶠ[𝓝 ξ] (fun v => Zp v * Ze (2 * (v 1 / v 0))) := by
   filter_upwards [j0.mem_nhds h0] with v hv
   simp [Zw, hv]
  have hcd : ContDiffAt ℝ ∞ (fun v : R2 => Zp v * Ze (2 * (v 1 / v 0))) ξ :=
   Zq.contDiffAt.mul
    (Zf.contDiffAt.comp ξ (contDiffAt_const.mul
     (Zn.contDiffAt.div Zm.contDiffAt h0.ne')))
  exact hcd.congr_of_eventuallyEq hev
 ·
  push Not at h0
  by_cases hneg : ξ 0 < 0
  ·
   have j0 : IsOpen {v : R2 | v 0 < 0} :=
    isOpen_lt Zm.continuous cC
   have hev : Zw =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [j0.mem_nhds hneg] with v hv
    simp [Zw, not_lt.mpr (le_of_lt hv)]
   exact contDiffAt_const.congr_of_eventuallyEq hev
  ·
   have j1 : ξ 0 = 0 := le_antisymm h0 (not_lt.mp hneg)
   by_cases hrad : ‖ξ‖ ^ 2 < 1 / 4
   ·
    have j0 : IsOpen {v : R2 | ‖v‖ ^ 2 < 1 / 4} :=
     isOpen_lt (continuous_norm.pow 2) cC
    have hev : Zw =ᶠ[𝓝 ξ] 0 := by
     filter_upwards [j0.mem_nhds hrad] with v hv
     simp [Zw, Zv (le_of_lt hv)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
   ·
    push Not at hrad
    have h1sq : (1 : ℝ) / 4 ≤ ξ 1 ^ 2 := by
     have := Q5 ξ; rw [j1] at this; linarith
    have j2 : (1 : ℝ) / 4 < |ξ 1| := by
     have hsq : (1 / 2 : ℝ) ^ 2 ≤ |ξ 1| ^ 2 := by rw [sq_abs]; linarith
     have hge : (1 : ℝ) / 2 ≤ |ξ 1| := by nlinarith [aN (ξ 1)]
     linarith
    have j0 : IsOpen {v : R2 | v 0 < 1 / 8 ∧ 1 / 4 < |v 1|} :=
     (isOpen_lt Zm.continuous cC).inter
      (isOpen_lt cC (continuous_abs.comp Zn.continuous))
    have hev : Zw =ᶠ[𝓝 ξ] 0 := by
     filter_upwards [j0.mem_nhds ⟨by linarith [j1], j2⟩] with v hv
     unfold Zw
     split_ifs with hv0
     ·
      have hgt : 1 < |2 * (v 1 / v 0)| := by
       rw [abs_mul, abs_div, aOp (by norm_num : (0 : ℝ) < 2), aOp hv0]
       have : 1 * v 0 < 2 * |v 1| := by linarith [hv.1, hv.2]
       rw [mul_div_assoc', lt_div_iff₀ hv0]; linarith
      have j3 : 2 * (v 1 / v 0) ∉ Ioo (-1 : ℝ) 1 := by
       intro hm; exact absurd hgt (not_lt.mpr (abs_le.mpr ⟨hm.1.le, hm.2.le⟩))
      rw [Zh j3, mul_zero]; rfl
     · simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
lemma Zz (θ : ℝ) (k : ℤ) (v : R2) :
  Qc (θ + (k : ℝ) * (2 * π)) v = Qc θ v := by
 ext i; fin_cases i <;>
  simp [Qd, Qe, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
def ZA (ξ : R2) : ℝ :=
 (1 - Zp ξ) + ∑ r : Fin 16, Zw (Qc (-(r : ℝ) * (π / 8)) ξ)
lemma ZB : ContDiff ℝ ∞ ZA := by
 refine (contDiff_const.sub Zq).add (ContDiff.sum fun r _ => ?_)
 exact Zy.comp (Qc (-(r : ℝ) * (π / 8))).toContinuousLinearEquiv.contDiff
lemma ZC (k : Fin 16) (ξ : R2) :
  ZA (Qc (-(k : ℝ) * (π / 8)) ξ) = ZA ξ := by
 unfold ZA
 rw [Zt]
 congr 1
 have j0 : ∀ r : Fin 16,
   Zw (Qc (-(r : ℝ) * (π / 8)) (Qc (-(k : ℝ) * (π / 8)) ξ)) =
    Zw (Qc (-(((r + k : Fin 16) : ℕ) : ℝ) * (π / 8)) ξ) := by
  intro r
  have j1 : Qc (-(r : ℝ) * (π / 8)) (Qc (-(k : ℝ) * (π / 8)) ξ) =
    Qc (-(r : ℝ) * (π / 8) + -(k : ℝ) * (π / 8)) ξ := by
   ext i; fin_cases i <;>
    simp [Qd, Qe, Real.cos_add, Real.sin_add] <;> ring
  rw [j1]
  have j2 : (r.val + k.val : ℕ) = (r + k).val ∨ (r.val + k.val : ℕ) = (r + k).val + 16 := by
   have hr := r.isLt; have hk := k.isLt
   have hval : (r + k).val = (r.val + k.val) % 16 := rfl
   omega
  rcases j2 with h1 | h2
  ·
   have heq : -(r : ℝ) * (π / 8) + -(k : ℝ) * (π / 8) =
     -(((r + k : Fin 16) : ℕ) : ℝ) * (π / 8) := by
    have h1r : ((r.val : ℝ) + (k.val : ℝ)) = ((r + k).val : ℝ) := by exact_mod_cast h1
    linear_combination -(π / 8) * h1r
   rw [heq]
  ·
   have heq : -(r : ℝ) * (π / 8) + -(k : ℝ) * (π / 8) =
     -(((r + k : Fin 16) : ℕ) : ℝ) * (π / 8) + ((-1 : ℤ) : ℝ) * (2 * π) := by
    have h2r : ((r.val : ℝ) + (k.val : ℝ)) = ((r + k).val : ℝ) + 16 := by exact_mod_cast h2
    push_cast; linear_combination -(π / 8) * h2r
   rw [heq, Zz]
 simp_rw [j0]
 exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)
lemma ZD (ξ : R2) : 0 < ZA ξ := by
 unfold ZA
 by_cases hrad : ‖ξ‖ ^ 2 < 1 / 2
 ·
  have h1 : 0 < 1 - Zp ξ :=
   sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by linarith))
  have h2 : 0 ≤ ∑ r : Fin 16, Zw (Qc (-(r : ℝ) * (π / 8)) ξ) :=
   Finset.sum_nonneg fun r _ => Zx _
  linarith
 ·
  push Not at hrad
  have j0 : 0 < ‖ξ‖ := by
   have : (0 : ℝ) < ‖ξ‖ ^ 2 := by linarith
   nlinarith [nN ξ]
  let z : ℂ := (ξ 0 : ℂ) + (ξ 1 : ℂ) * I
  have j1 : ‖z‖ = ‖ξ‖ := by
   have h1 : ‖z‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Q5]
    simp [z, sq]
   nlinarith [nN z, nN ξ]
  have j2 : z ≠ 0 := by
   intro hz; rw [hz, norm_zero] at j1; linarith
  set θ : ℝ := Complex.arg z
  have hξ0 : ξ 0 = ‖ξ‖ * Real.cos θ := by
   have := Complex.cos_arg j2
   simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, j1] at this
   rw [this, mul_div_cancel₀ _ j0.ne']
  have hξ1 : ξ 1 = ‖ξ‖ * Real.sin θ := by
   have := Complex.sin_arg z
   simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, j1] at this
   rw [this, mul_div_cancel₀ _ j0.ne']
  set k : ℤ := ⌊θ / (π / 8) + 1 / 2⌋
  have hk_le : (k : ℝ) ≤ θ / (π / 8) + 1 / 2 := Int.floor_le _
  have hk_lt : θ / (π / 8) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set α : ℝ := θ - (k : ℝ) * (π / 8)
  have hα_abs : |α| ≤ π / 16 := by
   have j3 : (0 : ℝ) < π / 8 := by positivity
   rw [abs_le]
   constructor
   ·
    have h1 := (le_div_iff₀ j3).mp (by linarith : (k : ℝ) - 1 / 2 ≤ θ / (π / 8))
    have hα_def : α = θ - (k : ℝ) * (π / 8) := rfl
    linarith
   ·
    have h1 := (div_lt_iff₀ j3).mp (by linarith : θ / (π / 8) < (k : ℝ) + 1 / 2)
    have hα_def : α = θ - (k : ℝ) * (π / 8) := rfl
    linarith
  let r : Fin 16 := ⟨(k % 16).toNat, by
   have h1 : 0 ≤ k % 16 := Int.emod_nonneg k (by norm_num)
   have h2 : k % 16 < 16 := Int.emod_lt_of_pos k (by norm_num)
   omega⟩
  have j4 : ∃ q : ℤ, (r.val : ℤ) = k + q * 16 := by
   refine ⟨-(k / 16), ?_⟩
   have h1 : 0 ≤ k % 16 := Int.emod_nonneg k (by norm_num)
   have h2 : (r.val : ℤ) = k % 16 := Int.toNat_of_nonneg h1
   omega
  obtain ⟨q, hq⟩ := j4
  set w : R2 := Qc (-(r : ℝ) * (π / 8)) ξ
  have j5 : w = Q0 (‖ξ‖ * Real.cos α) (‖ξ‖ * Real.sin α) := by
   have hq' : -(r : ℝ) * (π / 8) = -(k : ℝ) * (π / 8) + ((-q : ℤ) : ℝ) * (2 * π) := by
    have hqr : (r.val : ℝ) = (k : ℝ) + (q : ℝ) * 16 := by exact_mod_cast hq
    push_cast; linear_combination -(π / 8) * hqr
   have j6 : w = Qc (-(k : ℝ) * (π / 8)) ξ := by
    simp only [w, hq', Zz]
   rw [j6]
   ext i; fin_cases i
   ·
    change (Qc (-(k : ℝ) * (π / 8)) ξ) 0 = (Q0 (‖ξ‖ * Real.cos α) (‖ξ‖ * Real.sin α)) 0
    simp only [Qd, Q1, hξ0, hξ1]
    rw [neg_mul, Real.cos_neg, Real.sin_neg, show α = θ - (k : ℝ) * (π / 8) from rfl,
     Real.cos_sub]
    ring
   ·
    change (Qc (-(k : ℝ) * (π / 8)) ξ) 1 = (Q0 (‖ξ‖ * Real.cos α) (‖ξ‖ * Real.sin α)) 1
    simp only [Qe, mk2_apply_one, hξ0, hξ1]
    rw [neg_mul, Real.cos_neg, Real.sin_neg, show α = θ - (k : ℝ) * (π / 8) from rfl,
     Real.sin_sub]
    ring
  have j7 : |Real.sin α| < 1 / 4 := by
   have h1 := Real.abs_sin_le_abs (x := α)
   have h2 : π < 4 := Real.pi_lt_four
   linarith
  have j8 : 0 < Real.cos α := by
   apply Real.cos_pos_of_mem_Ioo
   have h1 := abs_le.mp hα_abs
   constructor <;> linarith [Real.pi_pos]
  have j9 : 3 / 4 < Real.cos α := by
   have hsq := Real.sin_sq_add_cos_sq α
   have j10 : Real.sin α ^ 2 < 1 / 16 := by
    rw [← sq_abs]
    nlinarith [aN (Real.sin α)]
   nlinarith
  have j11 : 0 < w 0 := by
   rw [j5, Q1]; exact mul_pos j0 j8
  have j12 : 2 * (w 1 / w 0) ∈ Ioo (-1 : ℝ) 1 := by
   rw [j5, Q1, mk2_apply_one]
   have j13 : ‖ξ‖ * Real.sin α / (‖ξ‖ * Real.cos α) = Real.sin α / Real.cos α :=
    mul_div_mul_left _ _ j0.ne'
   rw [j13]
   have j14 : |2 * (Real.sin α / Real.cos α)| < 1 := by
    rw [abs_mul, abs_div, aOp (by norm_num : (0 : ℝ) < 2), aOp j8,
     mul_div_assoc', div_lt_one j8]
    linarith
   exact abs_lt.mp j14
  have j15 : 0 < Zw w := by
   unfold Zw
   rw [Zt, Zu hrad, one_mul, if_pos j11]
   exact Zi j12
  have j16 : 0 < ∑ s : Fin 16, Zw (Qc (-(s : ℝ) * (π / 8)) ξ) :=
   lt_of_lt_of_le j15
    (Finset.single_le_sum (f := fun s : Fin 16 => Zw (Qc (-(s : ℝ) * (π / 8)) ξ))
     (fun s _ => Zx _) (Finset.mem_univ r))
  linarith [Zs ξ]
def ZE (ξ : R2) : ℝ := Zw ξ / ZA ξ
def omega (r : Fin 16) (ξ : R2) : ℝ := ZE (Qc (-(r : ℝ) * (π / 8)) ξ)
lemma ZF : ContDiff ℝ ∞ ZE :=
 Zy.div ZB (fun ξ => (ZD ξ).ne')
lemma ZG {ξ : R2} (hξ : 1 / 2 ≤ ‖ξ‖ ^ 2) :
  ∑ r : Fin 16, omega r ξ = 1 := by
 have j0 : ∀ r : Fin 16, ZA (Qc (-(r : ℝ) * (π / 8)) ξ) = ZA ξ :=
  fun r => ZC r ξ
 have j1 : ∑ r : Fin 16, omega r ξ =
   (∑ r : Fin 16, Zw (Qc (-(r : ℝ) * (π / 8)) ξ)) / ZA ξ := by
  simp only [omega, ZE, j0, Finset.sum_div]
 rw [j1]
 have j2 : ZA ξ = ∑ r : Fin 16, Zw (Qc (-(r : ℝ) * (π / 8)) ξ) := by
  unfold ZA; rw [Zu hξ]; ring
 rw [← j2, div_self (ZD ξ).ne']
lemma ZH {ξ : R2} (h1 : 1 / 2 ≤ ‖ξ‖ ^ 2) (h2 : ‖ξ‖ ^ 2 ≤ 1)
  (h3 : ZE ξ ≠ 0) : 3 / 5 ≤ ξ 0 ∧ |ξ 1| < 1 / 2 := by
 have j0 : Zw ξ ≠ 0 := by
  intro h; exact h3 (by simp [ZE, h])
 have hξ0_pos : 0 < ξ 0 := by
  by_contra hc
  exact j0 (by simp [Zw, hc])
 have j1 : Ze (2 * (ξ 1 / ξ 0)) ≠ 0 := by
  intro h; exact j0 (by simp [Zw, hξ0_pos, h])
 have j2 : 2 * (ξ 1 / ξ 0) ∈ Ioo (-1 : ℝ) 1 := by
  by_contra hnot; exact j1 (Zh hnot)
 have j3 : |ξ 1| < ξ 0 / 2 := by
  have j4 : |2 * (ξ 1 / ξ 0)| < 1 := abs_lt.mpr j2
  rw [abs_mul, abs_div, aOp (by norm_num : (0 : ℝ) < 2), aOp hξ0_pos,
   mul_div_assoc', div_lt_one hξ0_pos] at j4
  linarith
 have hsq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := Q5 ξ
 have h1sq : ξ 1 ^ 2 < (ξ 0 / 2) ^ 2 := by
  rw [← sq_abs]; nlinarith [aN (ξ 1), hξ0_pos]
 have h0sq : (2 : ℝ) / 5 ≤ ξ 0 ^ 2 := by nlinarith
 have j5 : 3 / 5 ≤ ξ 0 := by nlinarith
 have h0le : ξ 0 ≤ 1 := by nlinarith [sN (ξ 1)]
 exact ⟨j5, by linarith⟩
def ZI (j : ℕ) : ℕ := 8 * 2 ^ (j / 2)
def ZJ (j : ℕ) : ℕ := 4 * 2 ^ (j / 2) + 1
def ZK (j : ℕ) : ℝ := 8 * (2 : ℝ) ^ j
def ZL (j : ℕ) : ℝ := (ZI j : ℝ)
lemma ZM (j : ℕ) : (0 : ℝ) < (ZI j : ℝ) := by
 unfold ZI; positivity
lemma ZN (j : ℕ) : (8 : ℝ) ≤ (ZI j : ℝ) := by
 unfold ZI
 have h1 : (1 : ℕ) ≤ 2 ^ (j / 2) := Nat.one_le_pow _ _ (by norm_num)
 have h8 : 8 ≤ 8 * 2 ^ (j / 2) := by omega
 exact_mod_cast h8
lemma ZO (j : ℕ) :
  32 * (2 : ℝ) ^ j ≤ (ZI j : ℝ) ^ 2 ∧ (ZI j : ℝ) ^ 2 ≤ 64 * (2 : ℝ) ^ j := by
 unfold ZI
 have j0 : 2 ^ j ≤ 2 * (2 ^ (j / 2)) ^ 2 := by
  have h1 : j ≤ 2 * (j / 2) + 1 := by omega
  calc
   2 ^ j ≤ 2 ^ (2 * (j / 2) + 1) := Nat.pow_le_pow_right (by norm_num) h1
   _ = 2 * (2 ^ (j / 2)) ^ 2 := by rw [pow_succ', mul_comm 2 (j / 2), pow_mul]
 have j1 : (2 ^ (j / 2)) ^ 2 ≤ 2 ^ j := by
  have h1 : 2 * (j / 2) ≤ j := by omega
  calc
   (2 ^ (j / 2)) ^ 2 = 2 ^ (2 * (j / 2)) := by rw [mul_comm 2 (j / 2), pow_mul]
   _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h1
 have hlo_r : (2 : ℝ) ^ j ≤ 2 * ((2 : ℝ) ^ (j / 2)) ^ 2 := by exact_mod_cast j0
 have hhi_r : ((2 : ℝ) ^ (j / 2)) ^ 2 ≤ (2 : ℝ) ^ j := by exact_mod_cast j1
 push_cast
 constructor <;> nlinarith
lemma ZP (j : ℕ) : ZL j ≤ ZK j := by
 unfold ZL ZK ZI
 have hle : 2 ^ (j / 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self j 2)
 have hle_r : (2 : ℝ) ^ (j / 2) ≤ (2 : ℝ) ^ j := by exact_mod_cast hle
 push_cast; linarith
lemma ZQ (j : ℕ) {k : ℤ} (hk : k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)) :
  |(k : ℝ) / (ZI j : ℝ)| ≤ 5 / 8 := by
 rw [abs_div, aOp (ZM j), div_le_iff₀ (ZM j)]
 have hkm : |k| ≤ (ZJ j : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
 have hkr : |(k : ℝ)| ≤ (ZJ j : ℝ) := by exact_mod_cast hkm
 have h1 : (1 : ℕ) ≤ 2 ^ (j / 2) := Nat.one_le_pow _ _ (by norm_num)
 have h1r : (1 : ℝ) ≤ (2 : ℝ) ^ (j / 2) := by exact_mod_cast h1
 unfold ZJ at hkr
 unfold ZI at ⊢
 push_cast at hkr ⊢
 linarith
def ZR (j : ℕ) (k : ℤ) : ℝ := Real.arcsin ((k : ℝ) / (ZI j : ℝ))
def ZS (δ : ℝ) (j : ℕ) (k : ℤ) (ξ : R2) : ℝ :=
 mj δ j ξ * ZE ξ * Ze ((ZI j : ℝ) * ξ 1 - (k : ℝ))
lemma ZT (δ : ℝ) (j : ℕ) (k : ℤ) : ContDiff ℝ ∞ (ZS δ j k) :=
 ((Z6 δ j).mul ZF).mul
  (Zf.comp ((contDiff_const.mul Zn).sub contDiff_const))
lemma ZU (δ : ℝ) (j : ℕ) (ξ : R2) :
  ∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ), ZS δ j k ξ = mj δ j ξ * ZE ξ := by
 unfold ZS
 rw [← Finset.mul_sum]
 by_cases hz : mj δ j ξ * ZE ξ = 0
 · rw [hz, zero_mul]
 ·
  have hmj : mj δ j ξ ≠ 0 := left_ne_zero_of_mul hz
  have hom : ZE ξ ≠ 0 := right_ne_zero_of_mul hz
  have j0 : 1 / 8 < (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) ∧ (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) < 1 / 2 := by
   by_contra hnot; exact hmj (Z7 δ j hnot)
  have j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have j2 : 1 / 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [j0.2, j1]
  have j3 : ‖ξ‖ ^ 2 ≤ 1 := by
   have j4 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
   nlinarith [j0.1, j4]
  have hξ1 : |ξ 1| < 1 / 2 := (ZH j2 j3 hom).2
  have j5 : |(ZI j : ℝ) * ξ 1| ≤ (ZJ j : ℝ) := by
   rw [abs_mul, aOp (ZM j)]
   unfold ZI ZJ; push_cast
   have hpos : (0 : ℝ) < (2 : ℝ) ^ (j / 2) := by positivity
   nlinarith
  rw [Zl j5, mul_one]
lemma ZV (δ : ℝ) (j : ℕ) (ξ : R2) :
  ∑ r : Fin 16, mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) *
    ZE (Qc (-(r : ℝ) * (π / 8)) ξ) = mj δ j ξ := by
 simp_rw [Zb, ← Finset.mul_sum]
 by_cases hmj : mj δ j ξ = 0
 · rw [hmj, zero_mul]
 ·
  have j0 : 1 / 8 < (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) ∧ (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) < 1 / 2 := by
   by_contra hnot; exact hmj (Z7 δ j hnot)
  have j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have j2 : 1 / 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [j0.2, j1]
  change mj δ j ξ * (∑ r : Fin 16, omega r ξ) = mj δ j ξ
  rw [ZG j2, mul_one]
lemma ZW (δ : ℝ) (j : ℕ) {k : ℤ}
  (hk : k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)) (s t : ℝ)
  (hnot : s ∉ Ioo (1 - 2 * ((2 : ℝ) ^ j)⁻¹) 1 ∨
   t ∉ Ioo (-5 / (ZI j : ℝ)) (5 / (ZI j : ℝ))) :
  ZS δ j k (Qc (ZR j k) (Q0 s t)) = 0 := by
 by_contra hne
 set θ := ZR j k
 set ξ := Qc θ (Q0 s t)
 have hmj : mj δ j ξ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
 have hom : ZE ξ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
 have j0 : Ze ((ZI j : ℝ) * ξ 1 - (k : ℝ)) ≠ 0 := right_ne_zero_of_mul hne
 have j1 : 1 / 8 < (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) ∧ (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) < 1 / 2 := by
  by_contra hc; exact hmj (Z7 δ j hc)
 have j2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
 have j3 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
 have j4 : 1 / 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [j1.2, j3]
 have j5 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [j1.1, j2]
 have j6 : s ^ 2 + t ^ 2 = ‖ξ‖ ^ 2 := by
  have : ‖ξ‖ ^ 2 = ‖Q0 s t‖ ^ 2 := by simp [ξ]
  rw [this, Q6]
 obtain ⟨hξ0_ge, hξ1_lt⟩ := ZH j4 j5 hom
 have j7 : |(k : ℝ) / (ZI j : ℝ)| ≤ 5 / 8 := ZQ j hk
 set sk : ℝ := (k : ℝ) / (ZI j : ℝ)
 set ck : ℝ := √(1 - sk ^ 2)
 have j8 : Real.sin θ = sk := Real.sin_arcsin (by linarith [(abs_le.mp j7).1])
  (by linarith [(abs_le.mp j7).2])
 have j9 : Real.cos θ = ck := Real.cos_arcsin sk
 have j10 : 3 / 4 ≤ ck := by
  have j11 : sk ^ 2 ≤ 25 / 64 := by
   rw [← sq_abs]; nlinarith [aN sk]
  have h1 : (9 : ℝ) / 16 ≤ 1 - sk ^ 2 := by linarith
  have h2 : (3 / 4 : ℝ) = √(9 / 16) := by norm_num
  rw [h2]; exact Real.sqrt_le_sqrt h1
 have j12 : ck ≤ 1 := by
  have : 1 - sk ^ 2 ≤ 1 := by nlinarith [sN sk]
  calc
   ck ≤ √1 := Real.sqrt_le_sqrt this
   _ = 1 := Real.sqrt_one
 have j13 : (0 : ℝ) < (ZI j : ℝ) := ZM j
 have hM8 : (8 : ℝ) ≤ (ZI j : ℝ) := ZN j
 have j14 := ZO j
 have hξ1_diff : |ξ 1 - sk| < 1 / (ZI j : ℝ) := by
  have j15 : (ZI j : ℝ) * ξ 1 - (k : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
   by_contra hc; exact j0 (Zh hc)
  have j16 : |(ZI j : ℝ) * (ξ 1 - sk)| < 1 := by
   have : (ZI j : ℝ) * (ξ 1 - sk) = (ZI j : ℝ) * ξ 1 - (k : ℝ) := by
    simp only [sk]; field_simp [j13.ne']
   rw [this]; exact abs_lt.mpr j15
  rw [abs_mul, aOp j13] at j16
  rw [lt_div_iff₀ j13, mul_comm]; exact j16
 have j17 : Q0 s t = Qc (-θ) ξ := by
  have := (Qc θ).symm_apply_apply (Q0 s t)
  rw [Qf] at this
  exact this.symm
 have j18 : s = ck * ξ 0 + sk * ξ 1 := by
  have := congr_arg (fun v : R2 => v 0) j17
  simp only [Q1, Qd, Real.cos_neg, Real.sin_neg, j9, j8] at this
  linarith
 have j19 : t = -sk * (ξ 0 - ck) + ck * (ξ 1 - sk) := by
  have := congr_arg (fun v : R2 => v 1) j17
  simp only [mk2_apply_one, Qe, Real.cos_neg, Real.sin_neg, j9, j8] at this
  linarith
 have hξ0_diff : |ξ 0 - ck| ≤ 6 / (ZI j : ℝ) := by
  have j20 : ξ 0 ^ 2 - ck ^ 2 = (‖ξ‖ ^ 2 - 1) + (sk ^ 2 - ξ 1 ^ 2) := by
   have j21 : ck ^ 2 = 1 - sk ^ 2 := Real.sq_sqrt (by
    have : sk ^ 2 ≤ 25 / 64 := by rw [← sq_abs]; nlinarith [aN sk]
    linarith)
   rw [Q5, j21]; ring
  have j22 : |‖ξ‖ ^ 2 - 1| ≤ 1 / (2 * (2 : ℝ) ^ j) := by
   have hnn : (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ j) := by positivity
   rw [abs_le]
   constructor
   ·
    have : 1 - ‖ξ‖ ^ 2 < 1 / (2 * (2 : ℝ) ^ j) := by
     rw [lt_div_iff₀ (by positivity)]; linarith [j1.2]
    linarith
   · linarith
  have j23 : 1 / (2 * (2 : ℝ) ^ j) ≤ 4 / (ZI j : ℝ) := by
   rw [div_le_div_iff₀ (by positivity) j13]
   have h1 : (ZI j : ℝ) ≤ 8 * (2 : ℝ) ^ j := ZP j
   linarith
  have j24 : |sk ^ 2 - ξ 1 ^ 2| ≤ (9 / 8) / (ZI j : ℝ) := by
   have j25 : sk ^ 2 - ξ 1 ^ 2 = (sk - ξ 1) * (sk + ξ 1) := by ring
   rw [j25, abs_mul, abs_sub_comm]
   have j26 : |sk + ξ 1| ≤ 9 / 8 := by
    calc
     |sk + ξ 1| ≤ |sk| + |ξ 1| := aAd _ _
     _ ≤ 5 / 8 + 1 / 2 := by linarith
     _ = 9 / 8 := by norm_num
   have j27 := mul_le_mul hξ1_diff.le j26 (aN _) (by positivity)
   exact j27.trans (lEq (by ring))
  have j28 : |ξ 0 ^ 2 - ck ^ 2| ≤ 6 / (ZI j : ℝ) := by
   rw [j20]
   calc
    |(‖ξ‖ ^ 2 - 1) + (sk ^ 2 - ξ 1 ^ 2)|
     ≤ |‖ξ‖ ^ 2 - 1| + |sk ^ 2 - ξ 1 ^ 2| := aAd _ _
    _ ≤ 4 / (ZI j : ℝ) + (9 / 8) / (ZI j : ℝ) := by linarith
    _ ≤ 6 / (ZI j : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) j13.le
  have j29 : (1 : ℝ) ≤ ξ 0 + ck := by linarith
  have j30 : |ξ 0 - ck| * (ξ 0 + ck) = |ξ 0 ^ 2 - ck ^ 2| := by
   rw [show ξ 0 ^ 2 - ck ^ 2 = (ξ 0 - ck) * (ξ 0 + ck) by ring, abs_mul,
    aOp (by linarith : 0 < ξ 0 + ck)]
  calc
   |ξ 0 - ck| ≤ |ξ 0 - ck| * (ξ 0 + ck) := le_mul_of_one_le_right (aN _) j29
   _ = |ξ 0 ^ 2 - ck ^ 2| := j30
   _ ≤ 6 / (ZI j : ℝ) := j28
 have j31 : |t| < 5 / (ZI j : ℝ) := by
  rw [j19]
  calc
   |-sk * (ξ 0 - ck) + ck * (ξ 1 - sk)|
    ≤ |-sk * (ξ 0 - ck)| + |ck * (ξ 1 - sk)| := aAd _ _
   _ = |sk| * |ξ 0 - ck| + ck * |ξ 1 - sk| := by
     rw [abs_mul, abs_neg, abs_mul, aOp (by linarith : 0 < ck)]
   _ < (5 / 8) * (6 / (ZI j : ℝ)) + 1 * (1 / (ZI j : ℝ)) := by
     have h1 : |sk| * |ξ 0 - ck| ≤ (5 / 8) * (6 / (ZI j : ℝ)) :=
      mul_le_mul j7 hξ0_diff (aN _) (by norm_num)
     have h2 : ck * |ξ 1 - sk| < 1 * (1 / (ZI j : ℝ)) := by
      calc
       ck * |ξ 1 - sk| ≤ 1 * |ξ 1 - sk| := mR j12 (aN _)
       _ < 1 * (1 / (ZI j : ℝ)) := by linarith
     linarith
   _ ≤ 5 / (ZI j : ℝ) := by
     have : (5 / 8 : ℝ) * (6 / (ZI j : ℝ)) + 1 * (1 / (ZI j : ℝ)) =
       (19 / 4) / (ZI j : ℝ) := by ring
     rw [this]
     exact div_le_div_of_nonneg_right (by norm_num) j13.le
 have j32 : t ∈ Ioo (-5 / (ZI j : ℝ)) (5 / (ZI j : ℝ)) := by
  have h1 := abs_lt.mp j31
  rw [← neg_div] at h1
  exact h1
 have j33 : 0 < s := by
  rw [j18]
  have h1 : (3 / 4) * (3 / 5) ≤ ck * ξ 0 :=
   mul_le_mul j10 hξ0_ge (by norm_num) (by linarith)
  have h2 : -(5 / 8) * (1 / 2) ≤ sk * ξ 1 := by
   have h3 : |sk * ξ 1| ≤ (5 / 8) * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul j7 hξ1_lt.le (aN _) (by norm_num)
   linarith [(abs_le.mp h3).1]
  linarith
 have j34 : s < 1 := by
  have h1 : s ^ 2 < 1 := by
   have h1m : (0 : ℝ) < 1 - ‖ξ‖ ^ 2 :=
    pos_of_mul_pos_right (lt_trans (by norm_num) j1.1) j2.le
   linarith [sN t, j6]
  have hsq : s ^ 2 < 1 ^ 2 := by simpa using h1
  have := abs_lt_of_sq_lt_sq hsq (by norm_num : (0 : ℝ) ≤ 1)
  exact (abs_lt.mp this).2
 have j35 : 1 - 2 * ((2 : ℝ) ^ j)⁻¹ < s := by
  have j36 : t ^ 2 < 25 / (ZI j : ℝ) ^ 2 := by
   have j37 : (5 / (ZI j : ℝ)) ^ 2 = 25 / (ZI j : ℝ) ^ 2 := by ring
   rw [← sq_abs, ← j37]
   exact sq_lt_sq' (by linarith [aN t, div_pos (by norm_num : (0 : ℝ) < 5) j13]) j31
  have j38 : t ^ 2 < ((2 : ℝ) ^ j)⁻¹ := by
   have h1 : 25 / (ZI j : ℝ) ^ 2 ≤ 1 / (2 : ℝ) ^ j := by
    rw [div_le_div_iff₀ (by positivity) j2]
    linarith [j14.1]
   rw [one_div] at h1
   exact j36.trans_le h1
  have j39 : 1 - ‖ξ‖ ^ 2 < (1 / 2) * ((2 : ℝ) ^ j)⁻¹ := by
   have h1 := mul_lt_mul_of_pos_right j1.2 (inv_pos.mpr j2)
   have hlhs : (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) * ((2 : ℝ) ^ j)⁻¹ = 1 - ‖ξ‖ ^ 2 := by
    field_simp [j2.ne']
   linarith
  have h1ms2 : 1 - s ^ 2 < 2 * ((2 : ℝ) ^ j)⁻¹ := by
   have j40 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
   linarith [j6]
  have h1ms : 1 - s ≤ (1 - s) * (1 + s) := le_mul_of_one_le_right (by linarith) (by linarith)
  have j25 : (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
  linarith
 rcases hnot with hs_not | ht_not
 · exact hs_not ⟨j35, j34⟩
 · exact ht_not j32
lemma ZX {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
  iteratedDeriv 2 (fun t => f t * g t) x =
   iteratedDeriv 2 f x * g x + 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x := by
 have hd1 : deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t := by
  ext t
  exact ((hf.differentiable (by simp) t).hasDerivAt.mul
   (hg.differentiable (by simp) t).hasDerivAt).deriv
 have hdf := (Qy hf).differentiable (by simp) x
 have hdg := (Qy hg).differentiable (by simp) x
 have hf' := hf.differentiable (by simp) x
 have hg' := hg.differentiable (by simp) x
 have hd2 := ((hdf.hasDerivAt.mul hg'.hasDerivAt).add (hf'.hasDerivAt.mul hdg.hasDerivAt)).deriv
 rw [iDs, iDo, hd1,
  show (fun t => deriv f t * g t + f t * deriv g t) = deriv f * g + f * deriv g from rfl, hd2,
  iDs, iDo, iDs, iDo]
 ring
lemma ZY (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
  iteratedDeriv 2 (fun t => c * f t) x = c * iteratedDeriv 2 f x := by
 rw [iDs, iDo, iDs, iDo]
 have h1 : deriv (fun t => c * f t) = fun t => c * deriv f t :=
  funext fun t => deriv_const_mul_field c
 rw [h1, deriv_const_mul_field c]
lemma ZZ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
  ContDiff ℝ ∞ (iteratedDeriv n f) := by
 induction n with
 | zero => simpa using hf
 | succ n ih =>
  rw [iDs]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (iteratedDeriv n f)) := ih.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => fderiv ℝ (iteratedDeriv n f) x 1) :=
   (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
  have heq : deriv (iteratedDeriv n f) = fun x : ℝ => fderiv ℝ (iteratedDeriv n f) x 1 := by
   ext x; exact (ih.differentiable (by simp) x).hasFDerivAt.hasDerivAt.deriv
  rw [heq]; exact h1
lemma W0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
  ContDiff ℝ ∞ (fun p : E × ℝ => deriv (fun t => F p.1 t) p.2) := by
 have hfd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := hF.fderiv_right (by simp)
 have h1 : ContDiff ℝ ∞ (fun p : E × ℝ => fderiv ℝ (Function.uncurry F) p (0, 1)) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).contDiff.comp hfd
 have heq : (fun p : E × ℝ => deriv (fun t => F p.1 t) p.2) =
   fun p : E × ℝ => fderiv ℝ (Function.uncurry F) p (0, 1) := by
  ext ⟨e, s⟩
  have hfd' := (hF.differentiable (by simp) (e, s)).hasFDerivAt
  have j0 := hfd'.comp s ((hasDerivAt_const s e).prodMk (hasDerivAt_id s)).hasFDerivAt
  simpa [Function.comp_def, Function.uncurry] using j0.hasDerivAt.deriv
 rw [heq]; exact h1
structure W1 (F : ℝ → ℝ → ℝ) (B S₁ S₂ : ℝ) (U : Set (ℝ × ℝ)) : Prop where
 cd : ContDiff ℝ ∞ (Function.uncurry F)
 b00 : ∀ u v, (u, v) ∈ U → |F u v| ≤ B
 b10 : ∀ u v, (u, v) ∈ U → |deriv (fun u' => F u' v) u| ≤ B * S₁
 b20 : ∀ u v, (u, v) ∈ U → |iteratedDeriv 2 (fun u' => F u' v) u| ≤ B * S₁ ^ 2
 b01 : ∀ u v, (u, v) ∈ U → |deriv (fun v' => F u v') v| ≤ B * S₂
 b11 : ∀ u v, (u, v) ∈ U → |deriv (fun u' => deriv (fun v' => F u' v') v) u| ≤ B * S₁ * S₂
 b21 : ∀ u v, (u, v) ∈ U →
  |iteratedDeriv 2 (fun u' => deriv (fun v' => F u' v') v) u| ≤ B * S₁ ^ 2 * S₂
 b02 : ∀ u v, (u, v) ∈ U → |iteratedDeriv 2 (fun v' => F u v') v| ≤ B * S₂ ^ 2
 b12 : ∀ u v, (u, v) ∈ U →
  |deriv (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u| ≤ B * S₁ * S₂ ^ 2
 b22 : ∀ u v, (u, v) ∈ U →
  |iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u| ≤ B * S₁ ^ 2 * S₂ ^ 2
lemma W1.mul {F G : ℝ → ℝ → ℝ} {BF BG S₁ S₂ : ℝ} {U : Set (ℝ × ℝ)}
  (hBF : 0 ≤ BF) (hBG : 0 ≤ BG) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
  (hF : W1 F BF S₁ S₂ U) (hG : W1 G BG S₁ S₂ U) :
  W1 (fun u v => F u v * G u v) (16 * BF * BG) S₁ S₂ U := by
 have j0 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
 have j1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun v' => F p.1 v') p.2) :=
  W0 hF.cd
 have j2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun v' => G p.1 v') p.2) :=
  W0 hG.cd
 have j3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v' => F p.1 v') p.2) :=
  QD hF.cd
 have j4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv 2 (fun v' => G p.1 v') p.2) :=
  QD hG.cd
 have j5 : ∀ v, ContDiff ℝ 2 (fun u => F u v) := fun v =>
  (hF.cd.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j6 : ∀ v, ContDiff ℝ 2 (fun u => G u v) := fun v =>
  (hG.cd.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j7 : ∀ u, ContDiff ℝ 2 (fun v => F u v) := fun u =>
  (hF.cd.comp (contDiff_const.prodMk contDiff_id)).of_le j0
 have j8 : ∀ u, ContDiff ℝ 2 (fun v => G u v) := fun u =>
  (hG.cd.comp (contDiff_const.prodMk contDiff_id)).of_le j0
 have j9 : ∀ v, ContDiff ℝ 2 (fun u => deriv (fun v' => F u v') v) := fun v =>
  (j1.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j10 : ∀ v, ContDiff ℝ 2 (fun u => deriv (fun v' => G u v') v) := fun v =>
  (j2.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j11 : ∀ v, ContDiff ℝ 2 (fun u => iteratedDeriv 2 (fun v' => F u v') v) := fun v =>
  (j3.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j12 : ∀ v, ContDiff ℝ 2 (fun u => iteratedDeriv 2 (fun v' => G u v') v) := fun v =>
  (j4.comp (contDiff_id.prodMk contDiff_const)).of_le j0
 have j13 : ∀ {a b : ℝ → ℝ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ∀ u,
   deriv (fun u' => a u' * b u') u = deriv a u * b u + a u * deriv b u := fun ha hb u =>
  ((ha.differentiable (by simp) u).hasDerivAt.mul
   (hb.differentiable (by simp) u).hasDerivAt).deriv
 have j14 : ∀ {a b : ℝ → ℝ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ∀ u,
   iteratedDeriv 2 (fun u' => a u' + b u') u = iteratedDeriv 2 a u + iteratedDeriv 2 b u := by
  intro a b ha hb u
  have h1 : deriv (fun u' => a u' + b u') = fun u' => deriv a u' + deriv b u' := by
   ext t
   exact ((ha.differentiable (by simp) t).hasDerivAt.add
    (hb.differentiable (by simp) t).hasDerivAt).deriv
  rw [iDs, iDo, h1,
   show (fun u' => deriv a u' + deriv b u') = deriv a + deriv b from rfl,
   (((Qy ha).differentiable (by simp) u).hasDerivAt.add
    ((Qy hb).differentiable (by simp) u).hasDerivAt).deriv,
   iDs, iDo, iDs, iDo]
 have j15 : ∀ {a b : ℝ → ℝ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ∀ u,
   deriv (fun u' => a u' + b u') u = deriv a u + deriv b u := fun ha hb u =>
  ((ha.differentiable (by simp) u).hasDerivAt.add
   (hb.differentiable (by simp) u).hasDerivAt).deriv
 have j16 : ∀ (c : ℝ) {a : ℝ → ℝ}, ContDiff ℝ 2 a → ∀ u,
   deriv (fun u' => c * a u') u = c * deriv a u := fun c _ ha u =>
  ((ha.differentiable (by simp) u).hasDerivAt.const_mul c).deriv
 have j17 : ∀ (c : ℝ) {a : ℝ → ℝ}, ContDiff ℝ 2 a → ∀ u,
   iteratedDeriv 2 (fun u' => c * a u') u = c * iteratedDeriv 2 a u := fun c a _ u =>
  ZY c a u
 have j18 : ∀ {x y a b : ℝ}, |x| ≤ a → |y| ≤ b → |x * y| ≤ a * b := fun hx hy => by
  rw [abs_mul]; exact mul_le_mul hx hy (aN _) (lTr (aN _) hx)
 have j19 : ∀ u v, deriv (fun v' => F u v' * G u v') v =
   deriv (fun v' => F u v') v * G u v + F u v * deriv (fun v' => G u v') v :=
  fun u v => j13 (j7 u) (j8 u) v
 have j20 : ∀ u v, iteratedDeriv 2 (fun v' => F u v' * G u v') v =
   iteratedDeriv 2 (fun v' => F u v') v * G u v +
   2 * (deriv (fun v' => F u v') v * deriv (fun v' => G u v') v) +
   F u v * iteratedDeriv 2 (fun v' => G u v') v := fun u v => by
  rw [ZX (j7 u) (j8 u) v]; ring
 have j21 : 0 ≤ BF * BG := mN hBF hBG
 have j22 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
  (aAd (a + b) c).trans (by linarith [aAd a b])
 refine
  {
   cd := hF.cd.mul hG.cd
   b00 := fun u v h => by
    have := j18 (hF.b00 u v h) (hG.b00 u v h)
    linarith [j21]
   b10 := fun u v h => by
    rw [j13 (j5 v) (j6 v) u]
    have h1 : |deriv (fun u' => F u' v) u * G u v| ≤ BF * BG * S₁ :=
     (j18 (hF.b10 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |F u v * deriv (fun u' => G u' v) u| ≤ BF * BG * S₁ :=
     (j18 (hF.b00 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 := aAd (deriv (fun u' => F u' v) u * G u v)
     (F u v * deriv (fun u' => G u' v) u)
    have hnn : 0 ≤ BF * BG * S₁ := mN j21 hS₁
    linarith
   b20 := fun u v h => by
    rw [ZX (j5 v) (j6 v) u]
    have h1 : |iteratedDeriv 2 (fun u' => F u' v) u * G u v| ≤ BF * BG * S₁ ^ 2 :=
     (j18 (hF.b20 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |deriv (fun u' => F u' v) u * deriv (fun u' => G u' v) u| ≤ BF * BG * S₁ ^ 2 :=
     (j18 (hF.b10 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 : |F u v * iteratedDeriv 2 (fun u' => G u' v) u| ≤ BF * BG * S₁ ^ 2 :=
     (j18 (hF.b00 u v h) (hG.b20 u v h)).trans (lEq (by ring))
    have h4 : |2 * deriv (fun u' => F u' v) u * deriv (fun u' => G u' v) u| ≤
      2 * (BF * BG * S₁ ^ 2) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]
     linarith
    have j23 := j22 (iteratedDeriv 2 (fun u' => F u' v) u * G u v)
     (2 * deriv (fun u' => F u' v) u * deriv (fun u' => G u' v) u)
     (F u v * iteratedDeriv 2 (fun u' => G u' v) u)
    have hnn : 0 ≤ BF * BG * S₁ ^ 2 := mN j21 (sN S₁)
    linarith
   b01 := fun u v h => by
    rw [j19 u v]
    have h1 : |deriv (fun v' => F u v') v * G u v| ≤ BF * BG * S₂ :=
     (j18 (hF.b01 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |F u v * deriv (fun v' => G u v') v| ≤ BF * BG * S₂ :=
     (j18 (hF.b00 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h3 := aAd (deriv (fun v' => F u v') v * G u v)
     (F u v * deriv (fun v' => G u v') v)
    have hnn : 0 ≤ BF * BG * S₂ := mN j21 hS₂
    linarith
   b11 := fun u v h => by
    simp_rw [j19 _ v]
    rw [j15 ((j9 v).mul (j6 v)) ((j5 v).mul (j10 v)) u,
     j13 (j9 v) (j6 v) u, j13 (j5 v) (j10 v) u]
    have h1 : |deriv (fun u' => deriv (fun v' => F u' v') v) u * G u v| ≤ BF * BG * S₁ * S₂ :=
     (j18 (hF.b11 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |deriv (fun v' => F u v') v * deriv (fun u' => G u' v) u| ≤ BF * BG * S₁ * S₂ :=
     (j18 (hF.b01 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 : |deriv (fun u' => F u' v) u * deriv (fun v' => G u v') v| ≤ BF * BG * S₁ * S₂ :=
     (j18 (hF.b10 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h4 : |F u v * deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤ BF * BG * S₁ * S₂ :=
     (j18 (hF.b00 u v h) (hG.b11 u v h)).trans (lEq (by ring))
    have h5 := aAd (deriv (fun u' => deriv (fun v' => F u' v') v) u * G u v +
      deriv (fun v' => F u v') v * deriv (fun u' => G u' v) u)
     (deriv (fun u' => F u' v) u * deriv (fun v' => G u v') v +
      F u v * deriv (fun u' => deriv (fun v' => G u' v') v) u)
    have h6 := aAd (deriv (fun u' => deriv (fun v' => F u' v') v) u * G u v)
     (deriv (fun v' => F u v') v * deriv (fun u' => G u' v) u)
    have h7 := aAd (deriv (fun u' => F u' v) u * deriv (fun v' => G u v') v)
     (F u v * deriv (fun u' => deriv (fun v' => G u' v') v) u)
    have hnn : 0 ≤ BF * BG * S₁ * S₂ := by positivity
    linarith
   b21 := fun u v h => by
    simp_rw [j19 _ v]
    rw [j14 ((j9 v).mul (j6 v)) ((j5 v).mul (j10 v)) u,
     ZX (j9 v) (j6 v) u, ZX (j5 v) (j10 v) u]
    have h1 : |iteratedDeriv 2 (fun u' => deriv (fun v' => F u' v') v) u * G u v| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b21 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |deriv (fun u' => deriv (fun v' => F u' v') v) u * deriv (fun u' => G u' v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b11 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 : |deriv (fun v' => F u v') v * iteratedDeriv 2 (fun u' => G u' v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b01 u v h) (hG.b20 u v h)).trans (lEq (by ring))
    have h4 : |iteratedDeriv 2 (fun u' => F u' v) u * deriv (fun v' => G u v') v| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b20 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h5 : |deriv (fun u' => F u' v) u * deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b10 u v h) (hG.b11 u v h)).trans (lEq (by ring))
    have h6 : |F u v * iteratedDeriv 2 (fun u' => deriv (fun v' => G u' v') v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ :=
     (j18 (hF.b00 u v h) (hG.b21 u v h)).trans (lEq (by ring))
    have h2a : |2 * deriv (fun u' => deriv (fun v' => F u' v') v) u *
      deriv (fun u' => G u' v) u| ≤ 2 * (BF * BG * S₁ ^ 2 * S₂) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    have h5a : |2 * deriv (fun u' => F u' v) u *
      deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤
      2 * (BF * BG * S₁ ^ 2 * S₂) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    refine ((aAd _ _).trans (add_le_add (j22 _ _ _) (j22 _ _ _))).trans ?_
    have hnn : 0 ≤ BF * BG * S₁ ^ 2 * S₂ := by positivity
    linarith
   b02 := fun u v h => by
    rw [j20 u v]
    have h1 : |iteratedDeriv 2 (fun v' => F u v') v * G u v| ≤ BF * BG * S₂ ^ 2 :=
     (j18 (hF.b02 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |deriv (fun v' => F u v') v * deriv (fun v' => G u v') v| ≤ BF * BG * S₂ ^ 2 :=
     (j18 (hF.b01 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h3 : |F u v * iteratedDeriv 2 (fun v' => G u v') v| ≤ BF * BG * S₂ ^ 2 :=
     (j18 (hF.b00 u v h) (hG.b02 u v h)).trans (lEq (by ring))
    have h2a : |2 * (deriv (fun v' => F u v') v * deriv (fun v' => G u v') v)| ≤
      2 * (BF * BG * S₂ ^ 2) := by
     rw [abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    have j23 := j22 (iteratedDeriv 2 (fun v' => F u v') v * G u v)
     (2 * (deriv (fun v' => F u v') v * deriv (fun v' => G u v') v))
     (F u v * iteratedDeriv 2 (fun v' => G u v') v)
    have hnn : 0 ≤ BF * BG * S₂ ^ 2 := by positivity
    linarith
   b12 := fun u v h => by
    simp_rw [j20 _ v]
    rw [j15 (((j11 v).mul (j6 v)).add (contDiff_const.mul ((j9 v).mul (j10 v))))
       ((j5 v).mul (j12 v)) u,
     j15 ((j11 v).mul (j6 v)) (contDiff_const.mul ((j9 v).mul (j10 v))) u,
     j16 2 ((j9 v).mul (j10 v)) u,
     j13 (j11 v) (j6 v) u, j13 (j9 v) (j10 v) u, j13 (j5 v) (j12 v) u]
    have h1 : |deriv (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u * G u v| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b12 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |iteratedDeriv 2 (fun v' => F u v') v * deriv (fun u' => G u' v) u| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b02 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 : |deriv (fun u' => deriv (fun v' => F u' v') v) u * deriv (fun v' => G u v') v| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b11 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h4 : |deriv (fun v' => F u v') v * deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b01 u v h) (hG.b11 u v h)).trans (lEq (by ring))
    have h5 : |deriv (fun u' => F u' v) u * iteratedDeriv 2 (fun v' => G u v') v| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b10 u v h) (hG.b02 u v h)).trans (lEq (by ring))
    have h6 : |F u v * deriv (fun u' => iteratedDeriv 2 (fun v' => G u' v') v) u| ≤
      BF * BG * S₁ * S₂ ^ 2 :=
     (j18 (hF.b00 u v h) (hG.b12 u v h)).trans (lEq (by ring))
    have j24 : ∀ a b : ℝ, |2 * (a + b)| ≤ 2 * (|a| + |b|) := fun a b => by
     rw [abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]
     exact mL (aAd a b) (by norm_num)
    refine ((j22 _ _ _).trans (add_le_add (add_le_add (aAd _ _) (j24 _ _))
     (aAd _ _))).trans ?_
    have hnn : 0 ≤ BF * BG * S₁ * S₂ ^ 2 := by positivity
    linarith
   b22 := fun u v h => by
    simp_rw [j20 _ v]
    rw [j14 (((j11 v).mul (j6 v)).add (contDiff_const.mul ((j9 v).mul (j10 v))))
       ((j5 v).mul (j12 v)) u,
     j14 ((j11 v).mul (j6 v)) (contDiff_const.mul ((j9 v).mul (j10 v))) u,
     j17 2 ((j9 v).mul (j10 v)) u,
     ZX (j11 v) (j6 v) u,
     ZX (j9 v) (j10 v) u,
     ZX (j5 v) (j12 v) u]
    have h1 : |iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u * G u v| ≤
      BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b22 u v h) (hG.b00 u v h)).trans (lEq (by ring))
    have h2 : |deriv (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u *
      deriv (fun u' => G u' v) u| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b12 u v h) (hG.b10 u v h)).trans (lEq (by ring))
    have h3 : |iteratedDeriv 2 (fun v' => F u v') v * iteratedDeriv 2 (fun u' => G u' v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b02 u v h) (hG.b20 u v h)).trans (lEq (by ring))
    have h4 : |iteratedDeriv 2 (fun u' => deriv (fun v' => F u' v') v) u *
      deriv (fun v' => G u v') v| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b21 u v h) (hG.b01 u v h)).trans (lEq (by ring))
    have h5 : |deriv (fun u' => deriv (fun v' => F u' v') v) u *
      deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b11 u v h) (hG.b11 u v h)).trans (lEq (by ring))
    have h6 : |deriv (fun v' => F u v') v *
      iteratedDeriv 2 (fun u' => deriv (fun v' => G u' v') v) u| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b01 u v h) (hG.b21 u v h)).trans (lEq (by ring))
    have h7 : |iteratedDeriv 2 (fun u' => F u' v) u *
      iteratedDeriv 2 (fun v' => G u v') v| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b20 u v h) (hG.b02 u v h)).trans (lEq (by ring))
    have h8 : |deriv (fun u' => F u' v) u *
      deriv (fun u' => iteratedDeriv 2 (fun v' => G u' v') v) u| ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b10 u v h) (hG.b12 u v h)).trans (lEq (by ring))
    have h9 : |F u v *
      iteratedDeriv 2 (fun u' => iteratedDeriv 2 (fun v' => G u' v') v) u| ≤
      BF * BG * S₁ ^ 2 * S₂ ^ 2 :=
     (j18 (hF.b00 u v h) (hG.b22 u v h)).trans (lEq (by ring))
    have h2a : |2 * deriv (fun u' => iteratedDeriv 2 (fun v' => F u' v') v) u *
      deriv (fun u' => G u' v) u| ≤ 2 * (BF * BG * S₁ ^ 2 * S₂ ^ 2) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    have h5a : |2 * deriv (fun u' => deriv (fun v' => F u' v') v) u *
      deriv (fun u' => deriv (fun v' => G u' v') v) u| ≤
      2 * (BF * BG * S₁ ^ 2 * S₂ ^ 2) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    have h8a : |2 * deriv (fun u' => F u' v) u *
      deriv (fun u' => iteratedDeriv 2 (fun v' => G u' v') v) u| ≤
      2 * (BF * BG * S₁ ^ 2 * S₂ ^ 2) := by
     rw [mul_assoc, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]; linarith
    have j25 : ∀ a b c : ℝ, |2 * (a + b + c)| ≤ 2 * (|a| + |b| + |c|) := fun a b c => by
     rw [abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]
     exact mL (j22 a b c) (by norm_num)
    refine ((j22 _ _ _).trans (add_le_add (add_le_add (j22 _ _ _) (j25 _ _ _))
     (j22 _ _ _))).trans ?_
    have hnn : 0 ≤ BF * BG * S₁ ^ 2 * S₂ ^ 2 := by positivity
    linarith }
lemma W2 {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f)
  (hsupp : ∀ t, t ∉ Ioo a b → f t = 0) :
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ 4, ∀ t : ℝ, |iteratedDeriv n f t| ≤ B := by
 have j0 : ∀ n : ℕ, ∀ t, t ∉ Ioo a b → iteratedDeriv n f t = 0 := by
  intro n
  induction n with
  | zero => simpa using hsupp
  | succ n ih =>
   intro t ht
   rw [iDs]
   have hcd : ContDiff ℝ 1 (iteratedDeriv n f) :=
    (ZZ hf n).of_le (WithTop.coe_le_coe.mpr le_top)
   exact Qw (hcd.continuous_deriv le_rfl) ih t ht
 have j1 : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |iteratedDeriv n f t| ≤ B := by
  intro n
  have j2 : Continuous (fun t => |iteratedDeriv n f t|) :=
   continuous_abs.comp (ZZ hf n).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn j2.continuousOn
  refine ⟨max M 0, lMr _ _, fun t => ?_⟩
  by_cases ht : t ∈ Ioo a b
  ·
   have h1 := hM t ⟨ht.1.le, ht.2.le⟩
   simp only [rNa, abs_abs] at h1
   exact h1.trans (lMl _ _)
  · rw [j0 n t ht, abs_zero]; exact lMr _ _
 obtain ⟨B0, hB0, hb0⟩ := j1 0
 obtain ⟨B1, _, hb1⟩ := j1 1
 obtain ⟨B2, _, hb2⟩ := j1 2
 obtain ⟨B3, _, hb3⟩ := j1 3
 obtain ⟨B4, _, hb4⟩ := j1 4
 refine ⟨max (max (max B0 B1) (max B2 B3)) B4,
  lTr hB0 (lTr (lMl _ _) (lTr (lMl _ _) (lMl _ _))),
  fun n hn t => ?_⟩
 interval_cases n
 · exact (hb0 t).trans (lTr (lMl _ _) (lTr (lMl _ _) (lMl _ _)))
 · exact (hb1 t).trans (lTr (lMr _ _) (lTr (lMl _ _) (lMl _ _)))
 · exact (hb2 t).trans (lTr (lMl _ _) (lTr (lMr _ _) (lMl _ _)))
 · exact (hb3 t).trans (lTr (lMr _ _) (lTr (lMr _ _) (lMl _ _)))
 · exact (hb4 t).trans (lMr _ _)
lemma W3 (δ : ℝ) :
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ,
   W1 (fun s t => QZ δ ((2 : ℝ) ^ j * (1 - s ^ 2 - t ^ 2)))
    B (ZK j) (ZL j)
    (Icc (-1 : ℝ) 1 ×ˢ Icc (-5 / (ZI j : ℝ)) (5 / (ZI j : ℝ))) := by
 obtain ⟨BF, hBF, hFbd⟩ := W2 (Z3 δ) (Z0 δ)
 refine ⟨4 * BF, by linarith, fun j => ?_⟩
 set c : ℝ := (2 : ℝ) ^ j
 set S₁ : ℝ := ZK j
 set S₂ : ℝ := ZL j
 set F : ℝ → ℝ := QZ δ
 set u : ℝ → ℝ → ℝ := fun s t => c * (1 - s ^ 2 - t ^ 2)
 have j0 : ContDiff ℝ ∞ F := Z3 δ
 have j1 : ∀ n : ℕ, ∀ x : ℝ, HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F x) x := by
  intro n x
  have hd := ((ZZ j0 n).differentiable (by simp) x).hasDerivAt
  rwa [← iDs] at hd
 have j2 : ∀ s t, HasDerivAt (fun s' => u s' t) (-2 * c * s) s := by
  intro s t
  have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).sub
   (hasDerivAt_const s (t ^ 2))).const_mul c
  have hd : c * (0 - (2 : ℕ) * s ^ (2 - 1) - 0) = -2 * c * s := by norm_num; ring
  rw [← hd]; exact h1
 have j3 : ∀ s t, HasDerivAt (fun t' => u s t') (-2 * c * t) t := by
  intro s t
  have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_const t (s ^ 2))).sub
   (hasDerivAt_pow 2 t)).const_mul c
  have hd : c * (0 - 0 - (2 : ℕ) * t ^ (2 - 1)) = -2 * c * t := by norm_num; ring
  rw [← hd]; exact h1
 have j4 : ∀ n s t,
   HasDerivAt (fun s' => iteratedDeriv n F (u s' t))
    (iteratedDeriv (n + 1) F (u s t) * (-2 * c * s)) s := fun n s t => by
  simpa only [Function.comp_def] using (j1 n (u s t)).comp s (j2 s t)
 have j5 : ∀ n s t,
   HasDerivAt (fun t' => iteratedDeriv n F (u s t'))
    (iteratedDeriv (n + 1) F (u s t) * (-2 * c * t)) t := fun n s t => by
  simpa only [Function.comp_def] using (j1 n (u s t)).comp t (j3 s t)
 have h10 : ∀ s t, deriv (fun s' => F (u s' t)) s = iteratedDeriv 1 F (u s t) * (-2 * c * s) :=
  fun s t => by simpa [iDz] using (j4 0 s t).deriv
 have h20 : ∀ s t, iteratedDeriv 2 (fun s' => F (u s' t)) s =
   iteratedDeriv 2 F (u s t) * (-2 * c * s) ^ 2 + iteratedDeriv 1 F (u s t) * (-2 * c) := by
  intro s t
  rw [iDs, iDo]
  have j6 : deriv (fun s' => F (u s' t)) =
    (fun s' => iteratedDeriv 1 F (u s' t)) * (fun s' => -2 * c * s') :=
   funext fun s' => h10 s' t
  rw [j6]
  have j7 : HasDerivAt (fun s' => -2 * c * s') (-2 * c) s := by
   simpa using (hasDerivAt_id s).const_mul (-2 * c)
  rw [((j4 1 s t).mul j7).deriv]; ring
 have h01 : ∀ s t, deriv (fun t' => F (u s t')) t = iteratedDeriv 1 F (u s t) * (-2 * c * t) :=
  fun s t => by simpa [iDz] using (j5 0 s t).deriv
 have h11 : ∀ s t, deriv (fun s' => deriv (fun t' => F (u s' t')) t) s =
   iteratedDeriv 2 F (u s t) * (-2 * c * s) * (-2 * c * t) := by
  intro s t
  simp_rw [h01 _ t]
  exact ((j4 1 s t).mul_const (-2 * c * t)).deriv
 have h21 : ∀ s t, iteratedDeriv 2 (fun s' => deriv (fun t' => F (u s' t')) t) s =
   (iteratedDeriv 3 F (u s t) * (-2 * c * s) ^ 2 + iteratedDeriv 2 F (u s t) * (-2 * c)) *
    (-2 * c * t) := by
  intro s t
  rw [iDs, iDo]
  have j6 : deriv (fun s' => deriv (fun t' => F (u s' t')) t) =
    fun s' => ((fun s'' => iteratedDeriv 2 F (u s'' t)) * (fun s'' => -2 * c * s'')) s' *
      (-2 * c * t) :=
   funext fun s' => h11 s' t
  rw [j6]
  have j7 : HasDerivAt (fun s' => -2 * c * s') (-2 * c) s := by
   simpa using (hasDerivAt_id s).const_mul (-2 * c)
  rw [(((j4 2 s t).mul j7).mul_const (-2 * c * t)).deriv]; ring
 have h02 : ∀ s t, iteratedDeriv 2 (fun t' => F (u s t')) t =
   iteratedDeriv 2 F (u s t) * (-2 * c * t) ^ 2 + iteratedDeriv 1 F (u s t) * (-2 * c) := by
  intro s t
  rw [iDs, iDo]
  have j6 : deriv (fun t' => F (u s t')) =
    (fun t' => iteratedDeriv 1 F (u s t')) * (fun t' => -2 * c * t') :=
   funext fun t' => h01 s t'
  rw [j6]
  have j7 : HasDerivAt (fun t' => -2 * c * t') (-2 * c) t := by
   simpa using (hasDerivAt_id t).const_mul (-2 * c)
  rw [((j5 1 s t).mul j7).deriv]; ring
 have h12 : ∀ s t, deriv (fun s' => iteratedDeriv 2 (fun t' => F (u s' t')) t) s =
   (iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 + iteratedDeriv 2 F (u s t) * (-2 * c)) *
    (-2 * c * s) := by
  intro s t
  have j6 : (fun s' => iteratedDeriv 2 (fun t' => F (u s' t')) t) =
    (fun s' => iteratedDeriv 2 F (u s' t) * (-2 * c * t) ^ 2) +
    (fun s' => iteratedDeriv 1 F (u s' t) * (-2 * c)) :=
   funext fun s' => h02 s' t
  rw [j6, (((j4 2 s t).mul_const ((-2 * c * t) ^ 2)).add
   ((j4 1 s t).mul_const (-2 * c))).deriv]
  ring
 have h22 : ∀ s t, iteratedDeriv 2 (fun s' => iteratedDeriv 2 (fun t' => F (u s' t')) t) s =
   (iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2 + iteratedDeriv 3 F (u s t) * (-2 * c)) *
    (-2 * c * s) ^ 2 +
   (iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 + iteratedDeriv 2 F (u s t) * (-2 * c)) *
    (-2 * c) := by
  intro s t
  rw [iDs, iDo]
  have j6 : deriv (fun s' => iteratedDeriv 2 (fun t' => F (u s' t')) t) =
    ((fun s' => iteratedDeriv 3 F (u s' t) * (-2 * c * t) ^ 2) +
     (fun s' => iteratedDeriv 2 F (u s' t) * (-2 * c))) * (fun s' => -2 * c * s') :=
   funext fun s' => h12 s' t
  rw [j6]
  have j7 : HasDerivAt (fun s' => -2 * c * s') (-2 * c) s := by
   simpa using (hasDerivAt_id s).const_mul (-2 * c)
  have j8 := ((j4 3 s t).mul_const ((-2 * c * t) ^ 2)).add
   ((j4 2 s t).mul_const (-2 * c))
  rw [(j8.mul j7).deriv]; simp only [Pi.add_apply]; ring
 have j9 : 0 < c := by positivity
 have j10 : 1 ≤ S₁ := by
  have : (1 : ℝ) ≤ c := one_le_pow₀ (by norm_num)
  simp only [S₁, ZK]; linarith
 have j11 : 0 < S₂ := ZM j
 have j12 := ZO j
 have j13 : 2 * c ≤ S₁ := by simp only [S₁, ZK]; linarith
 have j14 : 2 * c ≤ S₁ ^ 2 := by nlinarith
 have j15 : 2 * c ≤ S₂ ^ 2 := by simp only [S₂, ZL]; linarith [j12.1]
 have j16 : |-2 * c| = 2 * c := by
  rw [neg_mul, abs_neg, aOp (by positivity : 0 < 2 * c)]
 have j17 : ∀ s, s ∈ Icc (-1 : ℝ) 1 → |-2 * c * s| ≤ S₁ := fun s hs => by
  rw [abs_mul, j16]
  have : |s| ≤ 1 := abs_le.mpr hs
  nlinarith
 have j18 : ∀ t, t ∈ Icc (-5 / (ZI j : ℝ)) (5 / (ZI j : ℝ)) → |-2 * c * t| ≤ S₂ := fun t ht => by
  rw [abs_mul, j16]
  have j19 : |t| ≤ 5 / S₂ := by
   rw [abs_le]
   exact ⟨by rw [← neg_div]; exact ht.1, ht.2⟩
  have h1 : 2 * c * |t| ≤ 10 * c / S₂ := by
   calc
    2 * c * |t| ≤ 2 * c * (5 / S₂) := mL j19 (by positivity)
    _ = 10 * c / S₂ := by ring
  refine h1.trans ?_
  rw [div_le_iff₀ j11]
  simp only [S₂, ZL]; linarith [j12.1]
 have hF0 : ∀ x, |F x| ≤ BF := fun x => by simpa using hFbd 0 (by norm_num) x
 have hF1 : ∀ x, |iteratedDeriv 1 F x| ≤ BF := fun x => hFbd 1 (by norm_num) x
 have hF2 : ∀ x, |iteratedDeriv 2 F x| ≤ BF := fun x => hFbd 2 (by norm_num) x
 have hF3 : ∀ x, |iteratedDeriv 3 F x| ≤ BF := fun x => hFbd 3 (by norm_num) x
 have hF4 : ∀ x, |iteratedDeriv 4 F x| ≤ BF := fun x => hFbd 4 (by norm_num) x
 have j20 : ContDiff ℝ ∞ (Function.uncurry (fun s t => F (u s t))) :=
  j0.comp (contDiff_const.mul ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)))
 refine
  {
   cd := j20
   b00 := fun s t _ => by linarith [hF0 (u s t)]
   b10 := fun s t h => by
    rw [h10, abs_mul]
    have := mul_le_mul (hF1 (u s t)) (j17 s h.1) (aN _) hBF
    nlinarith [mN hBF (by linarith : 0 ≤ S₁)]
   b20 := fun s t h => by
    rw [h20]
    have h1 : |iteratedDeriv 2 F (u s t) * (-2 * c * s) ^ 2| ≤ BF * S₁ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF2 (u s t))
       (pow_le_pow_left₀ (aN _) (j17 s h.1) 2) (by positivity) hBF
    have h2 : |iteratedDeriv 1 F (u s t) * (-2 * c)| ≤ BF * S₁ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF1 (u s t)) j14 (by positivity) hBF
    have j21 := aAd (iteratedDeriv 2 F (u s t) * (-2 * c * s) ^ 2)
      (iteratedDeriv 1 F (u s t) * (-2 * c))
    have hnn : 0 ≤ BF * S₁ ^ 2 := by positivity
    linarith
   b01 := fun s t h => by
    rw [h01, abs_mul]
    have := mul_le_mul (hF1 (u s t)) (j18 t h.2) (aN _) hBF
    have hnn : 0 ≤ BF * S₂ := by positivity
    linarith
   b11 := fun s t h => by
    rw [h11, abs_mul, abs_mul]
    have h1 := mul_le_mul (hF2 (u s t)) (j17 s h.1) (aN _) hBF
    have h2 := mul_le_mul h1 (j18 t h.2) (aN _) (mN hBF (by linarith))
    have hnn : 0 ≤ BF * S₁ * S₂ := by positivity
    linarith
   b21 := fun s t h => by
    rw [h21, abs_mul]
    have h1 : |iteratedDeriv 3 F (u s t) * (-2 * c * s) ^ 2| ≤ BF * S₁ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF3 (u s t))
       (pow_le_pow_left₀ (aN _) (j17 s h.1) 2) (by positivity) hBF
    have h2 : |iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ BF * S₁ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF2 (u s t)) j14 (by positivity) hBF
    have j22 : |iteratedDeriv 3 F (u s t) * (-2 * c * s) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ 2 * BF * S₁ ^ 2 := by
      have j21 := aAd (iteratedDeriv 3 F (u s t) * (-2 * c * s) ^ 2)
       (iteratedDeriv 2 F (u s t) * (-2 * c))
      linarith
    have j23 := mul_le_mul j22 (j18 t h.2) (aN _) (by positivity)
    have hnn : 0 ≤ BF * S₁ ^ 2 * S₂ := by positivity
    linarith
   b02 := fun s t h => by
    rw [h02]
    have h1 : |iteratedDeriv 2 F (u s t) * (-2 * c * t) ^ 2| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF2 (u s t))
       (pow_le_pow_left₀ (aN _) (j18 t h.2) 2) (by positivity) hBF
    have h2 : |iteratedDeriv 1 F (u s t) * (-2 * c)| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF1 (u s t)) j15 (by positivity) hBF
    have j21 := aAd (iteratedDeriv 2 F (u s t) * (-2 * c * t) ^ 2)
      (iteratedDeriv 1 F (u s t) * (-2 * c))
    have hnn : 0 ≤ BF * S₂ ^ 2 := by positivity
    linarith
   b12 := fun s t h => by
    rw [h12, abs_mul]
    have h1 : |iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF3 (u s t))
       (pow_le_pow_left₀ (aN _) (j18 t h.2) 2) (by positivity) hBF
    have h2 : |iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF2 (u s t)) j15 (by positivity) hBF
    have j22 : |iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ 2 * BF * S₂ ^ 2 := by
      have j21 := aAd (iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2)
       (iteratedDeriv 2 F (u s t) * (-2 * c))
      linarith
    have j23 : |iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)| * |-2 * c * s| ≤ 2 * BF * S₁ * S₂ ^ 2 :=
      (mul_le_mul j22 (j17 s h.1) (aN _) (by positivity)).trans (lEq (by ring))
    have hnn : 0 ≤ BF * S₁ * S₂ ^ 2 := by positivity
    linarith
   b22 := fun s t h => by
    rw [h22]
    have ha1 : |iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF4 (u s t))
       (pow_le_pow_left₀ (aN _) (j18 t h.2) 2) (by positivity) hBF
    have ha2 : |iteratedDeriv 3 F (u s t) * (-2 * c)| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF3 (u s t)) j15 (by positivity) hBF
    have hb1 : |iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hF3 (u s t))
       (pow_le_pow_left₀ (aN _) (j18 t h.2) 2) (by positivity) hBF
    have hb2 : |iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ BF * S₂ ^ 2 := by
      rw [abs_mul, j16]
      exact mul_le_mul (hF2 (u s t)) j15 (by positivity) hBF
    have j24 : |iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 3 F (u s t) * (-2 * c)| ≤ 2 * BF * S₂ ^ 2 := by
      have j21 := aAd (iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2)
       (iteratedDeriv 3 F (u s t) * (-2 * c))
      linarith
    have j25 : |iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)| ≤ 2 * BF * S₂ ^ 2 := by
      have j21 := aAd (iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2)
       (iteratedDeriv 2 F (u s t) * (-2 * c))
      linarith
    have hA : |(iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 3 F (u s t) * (-2 * c)) * (-2 * c * s) ^ 2| ≤ 2 * BF * S₁ ^ 2 * S₂ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul j24
       (pow_le_pow_left₀ (aN _) (j17 s h.1) 2) (by positivity) (by positivity)).trans
       (lEq (by ring))
    have hB : |(iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)) * (-2 * c)| ≤ 2 * BF * S₁ ^ 2 * S₂ ^ 2 := by
      rw [abs_mul, j16]
      exact (mul_le_mul j25 j14 (by positivity) (by positivity)).trans
       (lEq (by ring))
    have j21 := aAd
      ((iteratedDeriv 4 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 3 F (u s t) * (-2 * c)) * (-2 * c * s) ^ 2)
      ((iteratedDeriv 3 F (u s t) * (-2 * c * t) ^ 2 +
       iteratedDeriv 2 F (u s t) * (-2 * c)) * (-2 * c))
    linarith }
lemma W4 (θ s t : ℝ) :
  Qc θ (Q0 s t) = Q0 (Real.cos θ * s - Real.sin θ * t) (Real.sin θ * s + Real.cos θ * t) := by
 ext i; fin_cases i <;> rfl
lemma W5 {H : ℝ → ℝ → ℝ → ℝ}
  (hH_cd : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2)) :
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (θ : ℝ) (j : ℕ), θ ∈ Icc (-π) π →
   W1 (fun s t => H θ s t)
    B (ZK j) (ZL j) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
 have j0 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.2), p.1.2)) :=
  ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
 have j1 : ∀ {G : ℝ → ℝ → ℝ → ℝ},
   ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) →
   ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (fun t' => G p.1.1 p.1.2 t') p.2) := fun {G} hG =>
  W0 (F := fun (q : ℝ × ℝ) (t : ℝ) => G q.1 q.2 t) hG
 have j2 : ∀ {G : ℝ → ℝ → ℝ → ℝ},
   ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) →
   ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (fun s' => G p.1.1 s' p.2) p.1.2) := fun {G} hG => by
  have hG' : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.2 p.1.2) := hG.comp j0
  have hD := W0 (F := fun (q : ℝ × ℝ) (s : ℝ) => G q.1 s q.2) hG'
  exact hD.comp j0
 have h01 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (fun t' => H p.1.1 p.1.2 t') p.2) :=
  j1 (G := H) hH_cd
 have h02 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv 2 (fun t' => H p.1.1 p.1.2 t') p.2) := by
  have h2 := j1 (G := fun θ s t => deriv (fun t' => H θ s t') t) h01
  have heq : (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv 2 (fun t' => H p.1.1 p.1.2 t') p.2) =
    fun p : (ℝ × ℝ) × ℝ => deriv (fun t' => deriv (fun t'' => H p.1.1 p.1.2 t'') t') p.2 := by
   ext p; rw [iDs, iDo]
  rw [heq]; exact h2
 have h10 := j2 (G := H) hH_cd
 have h20 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv 2 (fun s' => H p.1.1 s' p.2) p.1.2) := by
  have h2 := j2 (G := fun θ s t => deriv (fun s' => H θ s' t) s) h10
  have heq : (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv 2 (fun s' => H p.1.1 s' p.2) p.1.2) =
    fun p : (ℝ × ℝ) × ℝ => deriv (fun s' => deriv (fun s'' => H p.1.1 s'' p.2) s') p.1.2 := by
   ext p; rw [iDs, iDo]
  rw [heq]; exact h2
 have h11 := j2 (G := fun θ s t => deriv (fun t' => H θ s t') t) h01
 have h21 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
   iteratedDeriv 2 (fun s' => deriv (fun t' => H p.1.1 s' t') p.2) p.1.2) := by
  have h2 := j2 (G := fun θ s t => deriv (fun s' => deriv (fun t' => H θ s' t') t) s) h11
  have heq : (fun p : (ℝ × ℝ) × ℝ =>
     iteratedDeriv 2 (fun s' => deriv (fun t' => H p.1.1 s' t') p.2) p.1.2) =
    fun p : (ℝ × ℝ) × ℝ =>
     deriv (fun s' => deriv (fun s'' => deriv (fun t' => H p.1.1 s'' t') p.2) s') p.1.2 := by
   ext p; rw [iDs, iDo]
  rw [heq]; exact h2
 have h12 := j2 (G := fun θ s t => iteratedDeriv 2 (fun t' => H θ s t') t) h02
 have h22 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
   iteratedDeriv 2 (fun s' => iteratedDeriv 2 (fun t' => H p.1.1 s' t') p.2) p.1.2) := by
  have h2 := j2 (G := fun θ s t => deriv (fun s' => iteratedDeriv 2 (fun t' => H θ s' t') t) s) h12
  have heq : (fun p : (ℝ × ℝ) × ℝ =>
     iteratedDeriv 2 (fun s' => iteratedDeriv 2 (fun t' => H p.1.1 s' t') p.2) p.1.2) =
    fun p : (ℝ × ℝ) × ℝ =>
     deriv (fun s' => deriv (fun s'' =>
      iteratedDeriv 2 (fun t' => H p.1.1 s'' t') p.2) s') p.1.2 := by
   ext p; rw [iDs, iDo]
  rw [heq]; exact h2
 let K : Set ((ℝ × ℝ) × ℝ) := (Icc (-π) π ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1
 have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
 have hbd : ∀ (G : (ℝ × ℝ) × ℝ → ℝ), Continuous G →
   ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, |G p| ≤ M := fun G hGc => by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_abs.comp hGc).continuousOn
  refine ⟨max M 0, lMr _ _, fun p hp => ?_⟩
  have h1 := hM p hp
  simp only [Function.comp_apply, rNa, abs_abs] at h1
  exact h1.trans (lMl _ _)
 obtain ⟨M00, hM00, hb00⟩ := hbd _ hH_cd.continuous
 obtain ⟨M10, _, hb10⟩ := hbd _ h10.continuous
 obtain ⟨M20, _, hb20⟩ := hbd _ h20.continuous
 obtain ⟨M01, _, hb01⟩ := hbd _ h01.continuous
 obtain ⟨M11, _, hb11⟩ := hbd _ h11.continuous
 obtain ⟨M21, _, hb21⟩ := hbd _ h21.continuous
 obtain ⟨M02, _, hb02⟩ := hbd _ h02.continuous
 obtain ⟨M12, _, hb12⟩ := hbd _ h12.continuous
 obtain ⟨M22, _, hb22⟩ := hbd _ h22.continuous
 let B : ℝ := max (max (max M00 M10) (max M20 M01))
  (max (max M11 M21) (max M02 (max M12 M22)))
 have hB : 0 ≤ B := lTr hM00 (lTr (lMl _ _) (lTr (lMl _ _) (lMl _ _)))
 refine ⟨B, hB, fun θ j hθ => ?_⟩
 have j3 : 1 ≤ ZK j := by
  have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  simp only [ZK]; linarith
 have j4 : 1 ≤ ZL j := lTr (by norm_num) (ZN j)
 have hcd_θ : ContDiff ℝ ∞ (Function.uncurry (fun s t => H θ s t)) :=
  hH_cd.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
 have j5 : ∀ s t, (s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → ((θ, s), t) ∈ K :=
  fun s t h => ⟨⟨hθ, h.1⟩, h.2⟩
 have j6 : 1 ≤ ZK j ^ 2 := by nlinarith
 have j7 : 1 ≤ ZL j ^ 2 := by nlinarith
 have j8 : 1 ≤ ZK j * ZL j := by nlinarith
 have j9 : 1 ≤ ZK j ^ 2 * ZL j := by nlinarith
 have j10 : 1 ≤ ZK j * ZL j ^ 2 := by nlinarith
 have j11 : 1 ≤ ZK j ^ 2 * ZL j ^ 2 := by nlinarith
 have j12 : ∀ {x y : ℝ}, x ≤ B → 1 ≤ y → x ≤ B * y := fun hx hy =>
  hx.trans (le_mul_of_one_le_right hB hy)
 refine
  {
   cd := hcd_θ
   b00 := fun s t h => (hb00 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMl _ _) (lTr (lMl _ _) (lMl _ _)))
   b10 := fun s t h => j12 ((hb10 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMr _ _) (lTr (lMl _ _) (lMl _ _)))) j3
   b20 := fun s t h => j12 ((hb20 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMl _ _) (lTr (lMr _ _) (lMl _ _)))) j6
   b01 := fun s t h => j12 ((hb01 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMr _ _) (lTr (lMr _ _) (lMl _ _)))) j4
   b11 := fun s t h => (j12 ((hb11 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMl _ _) (lTr (lMl _ _) (lMr _ _)))) j8).trans
    (lEq (mul_assoc _ _ _).symm)
   b21 := fun s t h => (j12 ((hb21 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMr _ _) (lTr (lMl _ _) (lMr _ _)))) j9).trans
    (lEq (mul_assoc _ _ _).symm)
   b02 := fun s t h => j12 ((hb02 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMl _ _) (lTr (lMr _ _) (lMr _ _)))) j7
   b12 := fun s t h => (j12 ((hb12 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMl _ _) (lTr (lMr _ _)
     (lTr (lMr _ _) (lMr _ _))))) j10).trans
    (lEq (mul_assoc _ _ _).symm)
   b22 := fun s t h => (j12 ((hb22 ((θ, s), t) (j5 s t h)).trans
    (lTr (lMr _ _) (lTr (lMr _ _)
     (lTr (lMr _ _) (lMr _ _))))) j11).trans
    (lEq (mul_assoc _ _ _).symm) }
lemma W6 :
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (θ : ℝ) (j : ℕ), θ ∈ Icc (-π) π →
   W1 (fun s t => ZE (Qc θ (Q0 s t)))
     B (ZK j) (ZL j) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
 have j0 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
   Q0 (Real.cos p.1.1 * p.1.2 - Real.sin p.1.1 * p.2)
      (Real.sin p.1.1 * p.1.2 + Real.cos p.1.1 * p.2)) :=
  Zo.comp
   ((((Real.contDiff_cos.comp (contDiff_fst.comp contDiff_fst)).mul
      (contDiff_snd.comp contDiff_fst)).sub
     ((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_snd)).prodMk
    (((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)).mul
      (contDiff_snd.comp contDiff_fst)).add
     ((Real.contDiff_cos.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_snd)))
 have j1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ZE (Qc p.1.1 (Q0 p.1.2 p.2))) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ => ZE (Qc p.1.1 (Q0 p.1.2 p.2))) =
     fun p => ZE (Q0 (Real.cos p.1.1 * p.1.2 - Real.sin p.1.1 * p.2)
      (Real.sin p.1.1 * p.1.2 + Real.cos p.1.1 * p.2)) := by
   ext p; rw [W4]
  rw [heq]; exact ZF.comp j0
 exact W5 (H := fun θ s t => ZE (Qc θ (Q0 s t))) j1
lemma W7 :
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (θ : ℝ) (j : ℕ) (k : ℤ),
   W1 (fun s t => Ze ((ZI j : ℝ) * (Real.sin θ * s + Real.cos θ * t) - (k : ℝ)))
    B (ZK j) (ZL j) univ := by
 obtain ⟨Be, hBe, hebd⟩ := W2 Zf (fun _ => Zh)
 refine ⟨Be, hBe, fun θ j k => ?_⟩
 set a : ℝ := (ZI j : ℝ) * Real.sin θ
 set b : ℝ := (ZI j : ℝ) * Real.cos θ
 set L : ℝ → ℝ → ℝ := fun s t => a * s + b * t - (k : ℝ)
 have j0 : ∀ s t, (ZI j : ℝ) * (Real.sin θ * s + Real.cos θ * t) - (k : ℝ) = L s t :=
  fun s t => by simp only [L, a, b]; ring
 simp_rw [j0]
 have j1 : ∀ n : ℕ, ∀ x : ℝ, HasDerivAt (iteratedDeriv n Ze) (iteratedDeriv (n + 1) Ze x) x := by
  intro n x
  have hd := ((ZZ Zf n).differentiable (by simp) x).hasDerivAt
  rwa [← iDs] at hd
 have hds : ∀ n s t, deriv (fun s' => iteratedDeriv n Ze (L s' t)) s =
   a * iteratedDeriv (n + 1) Ze (L s t) := by
  intro n s t
  have hL : HasDerivAt (fun s' => L s' t) a s := by
   have h1 := (((hasDerivAt_id s).const_mul a).add (hasDerivAt_const s (b * t))).sub
    (hasDerivAt_const s (k : ℝ))
   have hd : a * 1 + 0 - 0 = a := by ring
   rw [← hd]; exact h1
  have hc := ((j1 n (L s t)).comp s hL).deriv
  simp only [Function.comp_def] at hc
  rw [hc]; ring
 have hdt : ∀ n s t, deriv (fun t' => iteratedDeriv n Ze (L s t')) t =
   b * iteratedDeriv (n + 1) Ze (L s t) := by
  intro n s t
  have hL : HasDerivAt (fun t' => L s t') b t := by
   have h1 := ((hasDerivAt_const t (a * s)).add ((hasDerivAt_id t).const_mul b)).sub
    (hasDerivAt_const t (k : ℝ))
   have hd : 0 + b * 1 - 0 = b := by ring
   rw [← hd]; exact h1
  have hc := ((j1 n (L s t)).comp t hL).deriv
  simp only [Function.comp_def] at hc
  rw [hc]; ring
 have j2 : ∀ n s t, iteratedDeriv 2 (fun s' => iteratedDeriv n Ze (L s' t)) s =
   a ^ 2 * iteratedDeriv (n + 2) Ze (L s t) := by
  intro n s t
  rw [iDs, iDo]
  have j3 : deriv (fun s' => iteratedDeriv n Ze (L s' t)) =
    fun s' => a * iteratedDeriv (n + 1) Ze (L s' t) := funext fun s' => hds n s' t
  rw [j3, deriv_const_mul_field a, hds (n + 1) s t]; ring
 have j4 : ∀ n s t, iteratedDeriv 2 (fun t' => iteratedDeriv n Ze (L s t')) t =
   b ^ 2 * iteratedDeriv (n + 2) Ze (L s t) := by
  intro n s t
  rw [iDs, iDo]
  have j3 : deriv (fun t' => iteratedDeriv n Ze (L s t')) =
    fun t' => b * iteratedDeriv (n + 1) Ze (L s t') := funext fun t' => hdt n s t'
  rw [j3, deriv_const_mul_field b, hdt (n + 1) s t]; ring
 have j5 : |a| ≤ ZK j := by
  rw [abs_mul, aOp (ZM j)]
  calc
   (ZI j : ℝ) * |Real.sin θ| ≤ (ZI j : ℝ) * 1 :=
     mL (Real.abs_sin_le_one θ) (ZM j).le
   _ = ZL j := by simp [ZL]
   _ ≤ ZK j := ZP j
 have j6 : |b| ≤ ZL j := by
  rw [abs_mul, aOp (ZM j)]
  calc
   (ZI j : ℝ) * |Real.cos θ| ≤ (ZI j : ℝ) * 1 :=
     mL (Real.abs_cos_le_one θ) (ZM j).le
   _ = ZL j := by simp [ZL]
 have j7 : ContDiff ℝ ∞ (Function.uncurry (fun s t => Ze (L s t))) :=
  Zf.comp
   (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).sub contDiff_const)
 have j8 : 0 ≤ ZK j := by unfold ZK; positivity
 have j9 : 0 ≤ ZL j := (ZM j).le
 refine
  {
   cd := j7
   b00 := fun s t _ => by simpa using hebd 0 (by norm_num) (L s t)
   b10 := fun s t _ => by
    have h := hds 0 s t; simp only [iDz] at h
    rw [h, abs_mul, mul_comm]
    exact mul_le_mul (hebd 1 (by norm_num) (L s t)) j5 (aN _) hBe
   b20 := fun s t _ => by
    have h := j2 0 s t; simp only [iDz] at h
    rw [h, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul (hebd 2 (by norm_num) (L s t))
     (pow_le_pow_left₀ (aN _) j5 2) (by positivity) hBe
   b01 := fun s t _ => by
    have h := hdt 0 s t; simp only [iDz] at h
    rw [h, abs_mul, mul_comm]
    exact mul_le_mul (hebd 1 (by norm_num) (L s t)) j6 (aN _) hBe
   b11 := fun s t _ => by
    have h1 : ∀ s', deriv (fun t' => Ze (L s' t')) t = b * iteratedDeriv 1 Ze (L s' t) :=
     fun s' => by simpa [iDz] using hdt 0 s' t
    simp_rw [h1]
    rw [deriv_const_mul_field b, hds 1 s t, abs_mul b, abs_mul a]
    have h2 := mul_le_mul (hebd 2 (by norm_num) (L s t)) j5 (aN _) hBe
    have h3 := mul_le_mul h2 j6 (aN _) (mN hBe j8)
    calc
     |b| * (|a| * |iteratedDeriv 2 Ze (L s t)|)
      = |iteratedDeriv 2 Ze (L s t)| * |a| * |b| := by ring
     _ ≤ Be * ZK j * ZL j := h3
   b21 := fun s t _ => by
    have h1 : ∀ s', deriv (fun t' => Ze (L s' t')) t = b * iteratedDeriv 1 Ze (L s' t) :=
     fun s' => by simpa [iDz] using hdt 0 s' t
    simp_rw [h1]
    rw [ZY b (fun s' => iteratedDeriv 1 Ze (L s' t)) s,
     j2 1 s t, abs_mul b, abs_mul (a ^ 2), abs_pow]
    have h3 := mul_le_mul (hebd 3 (by norm_num) (L s t))
     (pow_le_pow_left₀ (aN _) j5 2) (by positivity) hBe
    have h4 := mul_le_mul h3 j6 (aN _) (by positivity)
    calc
     |b| * (|a| ^ 2 * |iteratedDeriv 3 Ze (L s t)|)
      = |iteratedDeriv 3 Ze (L s t)| * |a| ^ 2 * |b| := by ring
     _ ≤ Be * ZK j ^ 2 * ZL j := h4
   b02 := fun s t _ => by
    have h := j4 0 s t; simp only [iDz] at h
    rw [h, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul (hebd 2 (by norm_num) (L s t))
     (pow_le_pow_left₀ (aN _) j6 2) (by positivity) hBe
   b12 := fun s t _ => by
    have h1 : ∀ s', iteratedDeriv 2 (fun t' => Ze (L s' t')) t =
      b ^ 2 * iteratedDeriv 2 Ze (L s' t) :=
     fun s' => by simpa [iDz] using j4 0 s' t
    simp_rw [h1]
    rw [deriv_const_mul_field (b ^ 2), hds 2 s t, abs_mul (b ^ 2), abs_mul a, abs_pow]
    have h2 := mul_le_mul (hebd 3 (by norm_num) (L s t)) j5 (aN _) hBe
    have h3 := mul_le_mul h2 (pow_le_pow_left₀ (aN _) j6 2) (by positivity)
     (mN hBe j8)
    calc
     |b| ^ 2 * (|a| * |iteratedDeriv 3 Ze (L s t)|)
      = |iteratedDeriv 3 Ze (L s t)| * |a| * |b| ^ 2 := by ring
     _ ≤ Be * ZK j * ZL j ^ 2 := h3
   b22 := fun s t _ => by
    have h1 : ∀ s', iteratedDeriv 2 (fun t' => Ze (L s' t')) t =
      b ^ 2 * iteratedDeriv 2 Ze (L s' t) :=
     fun s' => by simpa [iDz] using j4 0 s' t
    simp_rw [h1]
    rw [ZY (b ^ 2) (fun s' => iteratedDeriv 2 Ze (L s' t)) s,
     j2 2 s t, abs_mul (b ^ 2), abs_mul (a ^ 2), abs_pow, abs_pow]
    have h3 := mul_le_mul (hebd 4 (by norm_num) (L s t))
     (pow_le_pow_left₀ (aN _) j5 2) (by positivity) hBe
    have h4 := mul_le_mul h3 (pow_le_pow_left₀ (aN _) j6 2) (by positivity)
     (by positivity)
    calc
     |b| ^ 2 * (|a| ^ 2 * |iteratedDeriv 4 Ze (L s t)|)
      = |iteratedDeriv 4 Ze (L s t)| * |a| ^ 2 * |b| ^ 2 := by ring
     _ ≤ Be * ZK j ^ 2 * ZL j ^ 2 := h4 }
lemma W8 (δ : ℝ) :
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (k : ℤ),
   k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ) →
   ∀ (x y : ℝ),
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (ZR j k) (Q0 x y))‖ ≤
     C * ((ZK j * ZL j)⁻¹ *
      (1 + ((ZK j)⁻¹ * x) ^ 2)⁻¹ * (1 + ((ZL j)⁻¹ * y) ^ 2)⁻¹) := by
 obtain ⟨B1, hB1, hb1⟩ := W3 δ
 obtain ⟨B2, hB2, hb2⟩ := W6
 obtain ⟨B3, hB3, hb3⟩ := W7
 let M : ℝ := 16 * (16 * B1 * B2) * B3
 have hM : 0 ≤ M := by positivity
 refine ⟨max (640 * M) 1, lt_of_lt_of_le zLt (lMr _ _), fun j k hk x y => ?_⟩
 set θ := ZR j k
 set S₁ := ZK j
 set S₂ := ZL j
 have j0 : 0 < S₁ := by unfold S₁ ZK; positivity
 have j1 : 0 < S₂ := ZM j
 set a₁ : ℝ := 1 - 2 * ((2 : ℝ) ^ j)⁻¹
 set b₁ : ℝ := 1
 set a₂ : ℝ := -5 / (ZI j : ℝ)
 set b₂ : ℝ := 5 / (ZI j : ℝ)
 have hab₁ : a₁ ≤ b₁ := by
  have j2 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  show 1 - 2 * ((2 : ℝ) ^ j)⁻¹ ≤ 1; linarith
 have hab₂ : a₂ ≤ b₂ := by
  have j2 : (0 : ℝ) < 5 / (ZI j : ℝ) := div_pos (by norm_num) (ZM j)
  show -5 / (ZI j : ℝ) ≤ 5 / (ZI j : ℝ); rw [neg_div]; linarith
 let A : ℝ → ℝ → ℝ := fun s t => ZS δ j k (Qc θ (Q0 s t))
 have hθ_mem : θ ∈ Icc (-π) π := by
  have hlo : -(π / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin ((k : ℝ) / (ZI j : ℝ))
  have hhi : θ ≤ π / 2 := Real.arcsin_le_pi_div_two ((k : ℝ) / (ZI j : ℝ))
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
 have j3 : Icc (-1 : ℝ) 1 ×ˢ Icc a₂ b₂ ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  have hM8 := ZN j
  have h5le : 5 / (ZI j : ℝ) ≤ 1 := by rw [div_le_one (ZM j)]; linarith
  have j4 : -5 / (ZI j : ℝ) ≤ p.2 := hp.2.1
  have hp22 : p.2 ≤ 5 / (ZI j : ℝ) := hp.2.2
  rw [neg_div] at j4
  exact ⟨by linarith, by linarith⟩
 have j5 : W1 (fun s t => ZE (Qc θ (Q0 s t))) B2 S₁ S₂
   (Icc (-1 : ℝ) 1 ×ˢ Icc a₂ b₂) :=
  let h := hb2 θ j hθ_mem
  {
   cd := h.cd
   b00 := fun u v hp => h.b00 u v (j3 hp)
   b10 := fun u v hp => h.b10 u v (j3 hp)
   b20 := fun u v hp => h.b20 u v (j3 hp)
   b01 := fun u v hp => h.b01 u v (j3 hp)
   b11 := fun u v hp => h.b11 u v (j3 hp)
   b21 := fun u v hp => h.b21 u v (j3 hp)
   b02 := fun u v hp => h.b02 u v (j3 hp)
   b12 := fun u v hp => h.b12 u v (j3 hp)
   b22 := fun u v hp => h.b22 u v (j3 hp) }
 have j6 : W1
   (fun s t => Ze ((ZI j : ℝ) * (Real.sin θ * s + Real.cos θ * t) - (k : ℝ))) B3 S₁ S₂
   (Icc (-1 : ℝ) 1 ×ˢ Icc a₂ b₂) :=
  let h := hb3 θ j k
  {
   cd := h.cd
   b00 := fun u v _ => h.b00 u v trivial
   b10 := fun u v _ => h.b10 u v trivial
   b20 := fun u v _ => h.b20 u v trivial
   b01 := fun u v _ => h.b01 u v trivial
   b11 := fun u v _ => h.b11 u v trivial
   b21 := fun u v _ => h.b21 u v trivial
   b02 := fun u v _ => h.b02 u v trivial
   b12 := fun u v _ => h.b12 u v trivial
   b22 := fun u v _ => h.b22 u v trivial }
 have j7 : A = fun s t =>
   (QZ δ ((2 : ℝ) ^ j * (1 - s ^ 2 - t ^ 2)) * ZE (Qc θ (Q0 s t))) *
    Ze ((ZI j : ℝ) * (Real.sin θ * s + Real.cos θ * t) - (k : ℝ)) := by
  ext s t
  simp only [A, ZS, mj, LinearIsometryEquiv.norm_map, Q6, Qe,
   Q1, mk2_apply_one]
  congr 2; ring
 have j8 : W1 A M S₁ S₂ (Icc (-1 : ℝ) 1 ×ˢ Icc a₂ b₂) := by
  rw [j7]
  exact ((hb1 j).mul hB1 hB2 j0.le j1.le j5).mul
   (by positivity) hB3 j0.le j1.le j6
 have j9 : ∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → A u v = 0 := ZW δ j hk
 have j10 : ∀ u v, u ∈ Ioo a₁ b₁ → v ∈ Ioo a₂ b₂ → (u, v) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a₂ b₂ := by
  intro u v hu hv
  have j11 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact ⟨⟨by linarith [hu.1], hu.2.le⟩, ⟨hv.1.le, hv.2.le⟩⟩
 have j12 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
 have j13 : ∀ (F : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry F) →
   (∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → F u v = 0) →
   (∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → iteratedDeriv 2 (fun v' => F u v') v = 0) ∧
   (∀ u v, u ∉ Ioo a₁ b₁ ∨ v ∉ Ioo a₂ b₂ → iteratedDeriv 2 (fun u' => F u' v) u = 0) := by
  intro F hF hFs
  constructor
  ·
   intro u v hnot
   rcases hnot with hu | hv
   ·
    have hz : (fun v' => F u v') = fun _ => 0 := funext fun v' => hFs u v' (Or.inl hu)
    rw [hz]; simp
   ·
    have j14 : ContDiff ℝ 2 (fun v' => F u v') :=
     (hF.comp (contDiff_const.prodMk contDiff_id)).of_le j12
    have j15 : ContDiff ℝ 1 (fun v' => F u v') := j14.of_le (by norm_num)
    have hdd : ContDiff ℝ 1 (deriv (fun v' => F u v')) := Qy j14
    have hs1 := Qw (j15.continuous_deriv le_rfl)
     (fun w hw => hFs u w (Or.inr hw))
    rw [iDs, iDo]
    exact Qw (hdd.continuous_deriv le_rfl) hs1 v hv
  ·
   intro u v hnot
   rcases hnot with hu | hv
   ·
    have j14 : ContDiff ℝ 2 (fun u' => F u' v) :=
     (hF.comp (contDiff_id.prodMk contDiff_const)).of_le j12
    have j15 : ContDiff ℝ 1 (fun u' => F u' v) := j14.of_le (by norm_num)
    have hdd : ContDiff ℝ 1 (deriv (fun u' => F u' v)) := Qy j14
    have hs1 := Qw (j15.continuous_deriv le_rfl)
     (fun w hw => hFs w v (Or.inl hw))
    rw [iDs, iDo]
    exact Qw (hdd.continuous_deriv le_rfl) hs1 u hu
   ·
    have hz : (fun u' => F u' v) = fun _ => 0 := funext fun u' => hFs u' v (Or.inr hv)
    rw [hz]; simp
 obtain ⟨hA02s, hA20s⟩ := j13 A j8.cd j9
 obtain ⟨_, hA22s⟩ := j13 (fun u v => iteratedDeriv 2 (fun v' => A u v') v)
  (QD j8.cd) hA02s
 have j16 := QH hab₁ hab₂ j0 j1 hM j8.cd j9
  (fun u v => by
   by_cases hm : u ∈ Ioo a₁ b₁ ∧ v ∈ Ioo a₂ b₂
   · exact j8.b00 u v (j10 u v hm.1 hm.2)
   · rw [not_and_or] at hm; rw [j9 u v hm, abs_zero]; exact hM)
  (fun u v => by
   by_cases hm : u ∈ Ioo a₁ b₁ ∧ v ∈ Ioo a₂ b₂
   · exact j8.b20 u v (j10 u v hm.1 hm.2)
   · rw [not_and_or] at hm; rw [hA20s u v hm, abs_zero]; positivity)
  (fun u v => by
   by_cases hm : u ∈ Ioo a₁ b₁ ∧ v ∈ Ioo a₂ b₂
   · exact j8.b02 u v (j10 u v hm.1 hm.2)
   · rw [not_and_or] at hm; rw [hA02s u v hm, abs_zero]; positivity)
  (fun u v => by
   by_cases hm : u ∈ Ioo a₁ b₁ ∧ v ∈ Ioo a₂ b₂
   · exact j8.b22 u v (j10 u v hm.1 hm.2)
   · rw [not_and_or] at hm; rw [hA22s u v hm, abs_zero]; positivity)
  x y
 have j17 : 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc θ (Q0 x y)) =
   ∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ) := by
  rw [← Qi θ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Q0 x y), rFi]
  have j18 : Integrable (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A p.1 p.2 : ℂ))
    (volume.prod volume) := by
   refine QF
    (g := fun u v => 𝐞 (x * u + y * v) • (A u v : ℂ))
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) ?_ (fun u v h => by simp [j9 u v h])
   change Continuous (fun p : ℝ × ℝ => 𝐞 (x * p.1 + y * p.2) • (A p.1 p.2 : ℂ))
   simp only [Csm, sEq, rFc]
   have j19 : Continuous (fun p : ℝ × ℝ => Complex.exp (↑(2 * π * (x * p.1 + y * p.2)) * I)) :=
    cE.comp ((cR.comp
     (cC.mul ((cC.mul cFs).add
      (cC.mul cSn)))).mul cC)
   exact j19.mul (cR.comp j8.cd.continuous)
  have j20 : Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ (Q0 x y)) • (ZS δ j k (Qc θ ξ) : ℂ))
    volume := by
   refine (Qo _).mpr ?_
   convert j18 using 1; ext ⟨u, v⟩
   rw [Q4, Q1, mk2_apply_one, Q1, mk2_apply_one]
   congr 2; ring
  rw [Qn j20]
  congr 1; ext u; congr 1; ext v
  rw [Q4, Q1, mk2_apply_one, Q1, mk2_apply_one]
  congr 2; ring
 rw [j17]
 have j21 : 4 * (b₁ - a₁) * (b₂ - a₂) * M = 640 * M * (S₁ * S₂)⁻¹ := by
  simp only [a₁, b₁, a₂, b₂, S₁, S₂, ZK, ZL]
  have j22 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  field_simp [j22.ne', (ZM j).ne']
  ring
 rw [j21] at j16
 have j23 : (0 : ℝ) < 1 + (S₁⁻¹ * x) ^ 2 := by positivity
 have j24 : (0 : ℝ) < 1 + (S₂⁻¹ * y) ^ 2 := by positivity
 have j2 : (0 : ℝ) < (1 + (S₁⁻¹ * x) ^ 2) * (1 + (S₂⁻¹ * y) ^ 2) := mul_pos j23 j24
 have j25 : ‖∫ u : ℝ, ∫ v : ℝ, 𝐞 (x * u + y * v) • (A u v : ℂ)‖ ≤
   (640 * M * (S₁ * S₂)⁻¹) / ((1 + (S₁⁻¹ * x) ^ 2) * (1 + (S₂⁻¹ * y) ^ 2)) := by
  rw [le_div_iff₀ j2, mul_comm]; exact j16
 refine j25.trans ?_
 have hrw : (640 * M * (S₁ * S₂)⁻¹) / ((1 + (S₁⁻¹ * x) ^ 2) * (1 + (S₂⁻¹ * y) ^ 2)) =
   (640 * M) * ((S₁ * S₂)⁻¹ * (1 + (S₁⁻¹ * x) ^ 2)⁻¹ * (1 + (S₂⁻¹ * y) ^ 2)⁻¹) := by
  rw [div_eq_mul_inv, mul_inv (1 + (S₁⁻¹ * x) ^ 2)]; ring
 rw [hrw]
 exact mR (lMl _ _) (by positivity)
lemma W9 (δ : ℝ) (j : ℕ) (k : ℤ) :
  Integrable (fun ξ : R2 => (ZS δ j k ξ : ℂ)) volume := by
 refine (Qo _).mpr ?_
 refine QF (g := fun u v => (ZS δ j k (Q0 u v) : ℂ))
  (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1)
  (cR.comp ((ZT δ j k).comp Zo).continuous) ?_
 intro u v hnot
 have hnsq : 1 ≤ ‖Q0 u v‖ ^ 2 := by
  rw [Q6]
  rcases hnot with hu | hv
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hu
   rcases hu with h1 | h1 <;> nlinarith [sN v]
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hv
   rcases hv with h1 | h1 <;> nlinarith [sN u]
 have hmj : mj δ j (Q0 u v) = 0 := by
  apply Z7
  intro hc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  nlinarith [hc.1]
 simp [ZS, hmj]
lemma Wa (δ : ℝ) (j : ℕ) :
  Integrable (fun ξ : R2 => (mj δ j ξ : ℂ)) volume := by
 refine (Qo _).mpr ?_
 refine QF (g := fun u v => (mj δ j (Q0 u v) : ℂ))
  (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1)
  (cR.comp ((Z6 δ j).comp Zo).continuous) ?_
 intro u v hnot
 have hnsq : 1 ≤ ‖Q0 u v‖ ^ 2 := by
  rw [Q6]
  rcases hnot with hu | hv
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hu
   rcases hu with h1 | h1 <;> nlinarith [sN v]
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hv
   rcases hv with h1 | h1 <;> nlinarith [sN u]
 have hmj : mj δ j (Q0 u v) = 0 := by
  apply Z7
  intro hc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  nlinarith [hc.1]
 simp [hmj]
lemma Wb (δ : ℝ) :
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (k : ℤ),
   k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ) →
   Integrable (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))) volume ∧
    (∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) x‖) ≤ C := by
 obtain ⟨C0, hC0, hdec⟩ := W8 δ
 refine ⟨C0 * π ^ 2, by positivity, fun j k hk => ?_⟩
 set θ := ZR j k
 set S₁ := ZK j
 set S₂ := ZL j
 have hS1 : 0 < S₁ := by unfold S₁ ZK; positivity
 have hS2 : 0 < S₂ := ZM j
 set K : R2 → ℂ := 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))
 have j0 : Continuous K := by
  change Continuous (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)))
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 (W9 δ j k))]
  exact bCc _
 obtain ⟨hdom_int, hdom_val⟩ := QJ hS1 hS2
 have j1 : Integrable (fun p : R2 => K (Qc θ p)) volume := by
  refine (hdom_int.const_mul (C0 * (S₁ * S₂)⁻¹)).mono'
   (j0.comp (Qc θ).continuous).aestronglyMeasurable (Ev fun p => ?_)
  have hp := hdec j k hk (p 0) (p 1)
  rw [mk2_eta] at hp
  simpa [K, mul_assoc] using hp
 have j2 : Integrable K volume := by
  have hmp := Qg (-θ)
  have j3 := (Qc (-θ)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have j4 := (hmp.integrable_comp_emb j3 (g := fun p => K (Qc θ p))).2 j1
  have heq : ((fun p : R2 => K (Qc θ p)) ∘ Qc (-θ)) = K := by
   ext p; simp only [Function.comp_apply]; rw [← Qf, LinearIsometryEquiv.apply_symm_apply]
  rwa [heq] at j4
 refine ⟨j2, ?_⟩
 have j3 := (Qc θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
 rw [← (Qg θ).integral_comp j3 (fun x => ‖K x‖)]
 calc
  ∫ p : R2, ‖K (Qc θ p)‖
   ≤ ∫ p : R2, C0 * (S₁ * S₂)⁻¹ *
     ((1 + (S₁⁻¹ * p 0) ^ 2)⁻¹ * (1 + (S₂⁻¹ * p 1) ^ 2)⁻¹) := by
    refine integral_mono j1.norm (hdom_int.const_mul _) fun p => ?_
    have hp := hdec j k hk (p 0) (p 1)
    rw [mk2_eta] at hp
    simpa [K, mul_assoc] using hp
  _ = C0 * (S₁ * S₂)⁻¹ * (S₁ * S₂ * π ^ 2) := by rw [integral_const_mul, hdom_val]
  _ = C0 * π ^ 2 := by field_simp [hS1.ne', hS2.ne']
lemma Wc (δ : ℝ) :
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
   Integrable (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) volume ∧
    (∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) x‖) ≤
     C * (2 : ℝ) ^ ((j : ℝ) / 2) := by
 obtain ⟨Ccap, hCcap, hcap⟩ := Wb δ
 refine ⟨176 * Ccap, by positivity, fun j => ?_⟩
 set idx := Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)
 have j0 : ∀ x : R2,
   𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) x =
    ∑ r : Fin 16, ∑ k ∈ idx,
     𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x) := by
  intro x
  have j1 : (fun ξ : R2 => (mj δ j ξ : ℂ)) =
    fun ξ => ∑ r : Fin 16, ∑ k ∈ idx,
     (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ) := by
   ext ξ
   have h1 := (ZV δ j ξ).symm
   have h2 : ∀ r : Fin 16,
     mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) =
      ∑ k ∈ idx, ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) :=
    fun r => (ZU δ j _).symm
   simp_rw [h2] at h1
   exact_mod_cast h1
  rw [j1, rFi]
  have j2 : ∀ ξ : R2,
    𝐞 (inner ℝ ξ x) • (∑ r : Fin 16, ∑ k ∈ idx, (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ)) =
     ∑ r : Fin 16, ∑ k ∈ idx,
      𝐞 (inner ℝ ξ x) • (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ) := by
   intro ξ; simp only [Finset.smul_sum]
  simp_rw [j2]
  have j3 : ∀ r : Fin 16, ∀ k ∈ idx,
    Integrable (fun ξ : R2 =>
     𝐞 (inner ℝ ξ x) • (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ)) volume := by
   intro r k _
   have hi1 : Integrable (fun ξ : R2 => (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ))
     volume :=
    ((Qg _).integrable_comp_emb
     (Qc _).toHomeomorph.toMeasurableEquiv.measurableEmbedding
     (g := fun ξ => (ZS δ j k ξ : ℂ))).2 (W9 δ j k)
   refine hi1.norm.mono' ?_ (Ev fun ξ => ?_)
   ·
    have j4 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have hc : Continuous (fun ξ : R2 =>
      𝐞 (inner ℝ ξ x) • (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ)) := by
     simp only [Csm, sEq, rFc]
     exact j4.mul (cR.comp
      ((ZT δ j k).continuous.comp (Qc _).continuous))
    exact hc.aestronglyMeasurable
   · rw [Csm, sEq, norm_mul, cNc, one_mul]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (j3 r))]
  congr 1; ext r
  rw [integral_finsetSum _ (j3 r)]
  congr 1; ext k
  rw [← rFi]
  exact Qi (-(r : ℝ) * (π / 8)) (fun ξ : R2 => (ZS δ j k ξ : ℂ)) x
 have j5 : ∀ r : Fin 16, ∀ k ∈ idx,
   Integrable (fun x : R2 =>
    𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x)) volume :=
  fun r k hk => ((Qg _).integrable_comp_emb
   (Qc _).toHomeomorph.toMeasurableEquiv.measurableEmbedding
   (g := 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)))).2 (hcap j k hk).1
 have j6 : Integrable (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) volume := by
  have j1 : 𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) =
    fun x => ∑ r : Fin 16, ∑ k ∈ idx,
     𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x) :=
   funext j0
  rw [j1]
  exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ (j5 r)
 refine ⟨j6, ?_⟩
 have hpt : ∀ x : R2,
   ‖𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) x‖ ≤
    ∑ r : Fin 16, ∑ k ∈ idx,
     ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x)‖ := by
  intro x
  rw [j0 x]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => norm_sum_le _ _)
 have j7 : Integrable (fun x : R2 =>
   ∑ r : Fin 16, ∑ k ∈ idx,
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x)‖) volume :=
  integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun k hk => (j5 r k hk).norm
 have j8 : (∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) x‖) ≤
   ∑ r : Fin 16, ∑ k ∈ idx,
    ∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x)‖ := by
  refine (integral_mono j6.norm j7 hpt).trans (lEq ?_)
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun k hk => (j5 r k hk).norm)]
  congr 1; ext r
  exact integral_finsetSum _ (fun k hk => (j5 r k hk).norm)
 have hcard : (idx.card : ℝ) ≤ 11 * (2 : ℝ) ^ ((j : ℝ) / 2) := by
  have j9 : idx.card = 2 * ZJ j + 1 := by
   simp only [idx, Int.card_Icc]
   omega
  have h1 : (1 : ℕ) ≤ 2 ^ (j / 2) := Nat.one_le_pow _ _ (by norm_num)
  have h11 : 2 * ZJ j + 1 ≤ 11 * 2 ^ (j / 2) := by unfold ZJ; omega
  have hpow : ((2 ^ (j / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by
   rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
   refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
   have j10 : 2 * (j / 2) ≤ j := by omega
   have j11 : (2 : ℝ) * ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast j10
   linarith
  calc
   (idx.card : ℝ) = ((2 * ZJ j + 1 : ℕ) : ℝ) := by exact_mod_cast j9
   _ ≤ ((11 * 2 ^ (j / 2) : ℕ) : ℝ) := by exact_mod_cast h11
   _ = 11 * ((2 ^ (j / 2) : ℕ) : ℝ) := by push_cast; ring
   _ ≤ 11 * (2 : ℝ) ^ ((j : ℝ) / 2) := by linarith
 refine j8.trans ?_
 have j12 : ∀ (r : Fin 16) (k : ℤ),
   (∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (Qc (-(r : ℝ) * (π / 8)) x)‖) =
    ∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) x‖ := fun r k =>
  (Qg _).integral_comp
   (Qc _).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x => ‖_‖)
 simp_rw [j12]
 calc
  ∑ _r : Fin 16, ∑ k ∈ idx, ∫ x : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) x‖
   ≤ ∑ _r : Fin 16, ∑ _k ∈ idx, Ccap :=
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun k hk => (hcap j k hk).2
  _ = 16 * ((idx.card : ℝ) * Ccap) := by simp
  _ ≤ 176 * Ccap * (2 : ℝ) ^ ((j : ℝ) / 2) := by nlinarith
lemma Wd {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
  (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
 by_cases heq : a = b
 · subst heq; simp
 ·
  have hlt : a < b := lt_of_le_of_ne hab heq
  set I1 : ℝ := ∫ t in a..b, f t
  set I2 : ℝ := ∫ t in a..b, (f t) ^ 2
  set c : ℝ := I1 / (b - a)
  have hnn : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
   intervalIntegral.integral_nonneg hab fun t _ => sN _
  have j0 : (∫ t in a..b, (f t - c) ^ 2) = I2 - 2 * c * I1 + c ^ 2 * (b - a) := by
   have h1 : (fun t => (f t - c) ^ 2) = fun t => ((f t) ^ 2 - (2 * c) * f t) + c ^ 2 := by
    ext t; ring
   have hi1 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
   have hi2 : IntervalIntegrable (fun t => (2 * c) * f t) volume a b :=
    (cC.mul hf).intervalIntegrable a b
   have hi3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
    cC.intervalIntegrable a b
   rw [h1, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sEq]
   ring
  have hba : 0 < b - a := sub_pos.mpr hlt
  have j1 : I2 - 2 * c * I1 + c ^ 2 * (b - a) = (I2 * (b - a) - I1 ^ 2) / (b - a) := by
   simp only [c]; field_simp [hba.ne']; ring
  rw [j0, j1, div_nonneg_iff] at hnn
  rcases hnn with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith
lemma We {F F' : ℝ → ℂ} {h : ℝ} (hh0 : 0 < h) (hh2 : h ≤ 2 * π)
  (hderiv : ∀ t, HasDerivAt F (F' t) t) (hcont' : Continuous F')
  (hper : Function.Periodic F (2 * π)) (hper' : Function.Periodic F' (2 * π)) (θ₀ : ℝ) :
  ‖F θ₀‖ ^ 2 ≤ (2 / h) * (∫ θ in (0 : ℝ)..(2 * π), ‖F θ‖ ^ 2) +
   2 * h * (∫ θ in (0 : ℝ)..(2 * π), ‖F' θ‖ ^ 2) := by
 have j0 : Continuous F := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
 have hpt : ∀ θ ∈ Icc θ₀ (θ₀ + h),
   ‖F θ₀‖ ^ 2 ≤ 2 * ‖F θ‖ ^ 2 + 2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2) := by
  intro θ hθ
  have j1 : (∫ s in θ₀..θ, F' s) = F θ - F θ₀ :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont'.intervalIntegrable _ _)
  have j2 : ‖F θ₀‖ ≤ ‖F θ‖ + ‖∫ s in θ₀..θ, F' s‖ := by
   have j3 : F θ₀ = F θ - ∫ s in θ₀..θ, F' s := by rw [j1]; abel
   rw [j3]; exact norm_sub_le _ _
  have j4 : ‖∫ s in θ₀..θ, F' s‖ ≤ ∫ s in θ₀..θ, ‖F' s‖ :=
   intervalIntegral.norm_integral_le_integral_norm hθ.1
  have hcs : (∫ s in θ₀..θ, ‖F' s‖) ^ 2 ≤ (θ - θ₀) * ∫ s in θ₀..θ, ‖F' s‖ ^ 2 :=
   Wd hθ.1 hcont'.norm
  have j5 : ∫ s in θ₀..θ, ‖F' s‖ ^ 2 ≤ ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 := by
   have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((hcont'.norm.pow 2).intervalIntegrable (μ := volume) θ₀ θ)
    ((hcont'.norm.pow 2).intervalIntegrable (μ := volume) θ (θ₀ + h))
   simp only [Pi.pow_apply] at h1
   have h2 : 0 ≤ ∫ s in θ..(θ₀ + h), ‖F' s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hθ.2 fun _ _ => sN _
   linarith
  have j6 : 0 ≤ ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 :=
   intervalIntegral.integral_nonneg (by linarith) fun _ _ => sN _
  have hcs2 : (∫ s in θ₀..θ, ‖F' s‖) ^ 2 ≤ h * ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 := by
   have h1 : (θ - θ₀) * ∫ s in θ₀..θ, ‖F' s‖ ^ 2 ≤ (θ - θ₀) * ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 :=
    mL j5 (sub_nonneg.mpr hθ.1)
   have h2 : (θ - θ₀) * ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 ≤ h * ∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2 :=
    mR (by linarith [hθ.2]) j6
   exact hcs.trans (h1.trans h2)
  have hsq1 : ‖F θ₀‖ ^ 2 ≤ (‖F θ‖ + ∫ s in θ₀..θ, ‖F' s‖) ^ 2 := by
   have : ‖F θ₀‖ ≤ ‖F θ‖ + ∫ s in θ₀..θ, ‖F' s‖ := j2.trans (by linarith)
   nlinarith [nN (F θ₀)]
  have hsq2 : (‖F θ‖ + ∫ s in θ₀..θ, ‖F' s‖) ^ 2 ≤
    2 * ‖F θ‖ ^ 2 + 2 * (∫ s in θ₀..θ, ‖F' s‖) ^ 2 := by
   nlinarith [sN (‖F θ‖ - ∫ s in θ₀..θ, ‖F' s‖)]
  linarith
 have j7 : h * ‖F θ₀‖ ^ 2 ≤
   2 * (∫ θ in θ₀..(θ₀ + h), ‖F θ‖ ^ 2) +
    h * (2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2)) := by
  have j8 : Continuous (fun θ : ℝ => 2 * ‖F θ‖ ^ 2) :=
   cC.mul (continuous_pow 2 |>.comp j0.norm)
  have j9 : Continuous (fun θ : ℝ => 2 * ‖F θ‖ ^ 2 +
    2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2)) := j8.add cC
  have hle := intervalIntegral.integral_mono_on (by linarith : θ₀ ≤ θ₀ + h)
   (cC.intervalIntegrable (μ := volume) _ _)
   (j9.intervalIntegrable (μ := volume) _ _)
   hpt
  rw [intervalIntegral.integral_const, sEq,
   intervalIntegral.integral_add (j8.intervalIntegrable (μ := volume) _ _)
    (cC.intervalIntegrable (μ := volume) _ _),
   intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sEq] at hle
  have j3 : θ₀ + h - θ₀ = h := by ring
  rw [j3] at hle
  exact hle
 have j10 : ∀ {g : ℝ → ℝ}, Continuous g → (∀ t, 0 ≤ g t) → Function.Periodic g (2 * π) →
   (∫ θ in θ₀..(θ₀ + h), g θ) ≤ ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  intro g hg hgnn hgper
  have h1 := intervalIntegral.integral_add_adjacent_intervals
   (hg.intervalIntegrable (μ := volume) θ₀ (θ₀ + h))
   (hg.intervalIntegrable (μ := volume) (θ₀ + h) (θ₀ + 2 * π))
  have h2 : 0 ≤ ∫ θ in (θ₀ + h)..(θ₀ + 2 * π), g θ :=
   intervalIntegral.integral_nonneg (by linarith) fun t _ => hgnn t
  have h3 : (∫ θ in θ₀..(θ₀ + 2 * π), g θ) = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
   simpa using hgper.intervalIntegral_add_eq θ₀ 0
  linarith
 have j11 := j10 (g := fun θ => ‖F θ‖ ^ 2) (j0.norm.pow 2) (fun _ => sN _)
  (fun t => by simp [hper t])
 have j12 := j10 (g := fun θ => ‖F' θ‖ ^ 2) (hcont'.norm.pow 2) (fun _ => sN _)
  (fun t => by simp [hper' t])
 have hdiv : ‖F θ₀‖ ^ 2 ≤ (2 / h) * (∫ θ in θ₀..(θ₀ + h), ‖F θ‖ ^ 2) +
   2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2) := by
  have h1 := mL j7 (inv_pos.mpr hh0).le
  have hlhs : h⁻¹ * (h * ‖F θ₀‖ ^ 2) = ‖F θ₀‖ ^ 2 := by field_simp [hh0.ne']
  have hrhs : h⁻¹ * (2 * (∫ θ in θ₀..(θ₀ + h), ‖F θ‖ ^ 2) +
    h * (2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2))) =
    (2 / h) * (∫ θ in θ₀..(θ₀ + h), ‖F θ‖ ^ 2) +
    2 * h * (∫ s in θ₀..(θ₀ + h), ‖F' s‖ ^ 2) := by field_simp [hh0.ne']
  linarith
 have h1 := mL j11 (by positivity : (0 : ℝ) ≤ 2 / h)
 have h2 := mL j12 (by positivity : (0 : ℝ) ≤ 2 * h)
 linarith
lemma Wf {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (α : ℝ) :
  (∫ θ in (0 : ℝ)..(2 * π), Real.exp (-c * u ^ 2 * Real.cos (θ - α) ^ 2)) ≤
   2 * π * √(π / c) / u := by
 have j0 : Function.Periodic (fun θ : ℝ => Real.exp (-c * u ^ 2 * Real.cos (θ - α) ^ 2)) (2 * π) := by
  intro θ
  change Real.exp (-c * u ^ 2 * Real.cos (θ + 2 * π - α) ^ 2) =
   Real.exp (-c * u ^ 2 * Real.cos (θ - α) ^ 2)
  have j1 : Real.cos (θ + 2 * π - α) = Real.cos (θ - α) := by
   rw [show θ + 2 * π - α = (θ - α) + 2 * π by ring, Real.cos_add_two_pi]
  rw [j1]
 have j2 : (∫ θ in (0 : ℝ)..(2 * π), Real.exp (-c * u ^ 2 * Real.cos (θ - α) ^ 2)) =
   ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-c * u ^ 2 * Real.sin θ ^ 2) := by
  have h1 := (j0.intervalIntegral_add_eq (α - π / 2) 0).symm
  simp only [zero_add] at h1
  have h2 := intervalIntegral.integral_comp_add_right
   (fun θ : ℝ => Real.exp (-c * u ^ 2 * Real.cos (θ - α) ^ 2)) (α - π / 2) (a := 0) (b := 2 * π)
  rw [zero_add, add_comm (2 * π) (α - π / 2)] at h2
  rw [h1, ← h2]
  congr 1; ext θ
  have j1 : Real.cos (θ + (α - π / 2) - α) = Real.sin θ := by
   rw [show θ + (α - π / 2) - α = θ - π / 2 by ring, Real.cos_sub_pi_div_two]
  rw [j1]
 rw [j2]
 set g : ℝ → ℝ := fun θ => Real.exp (-c * u ^ 2 * Real.sin θ ^ 2)
 have j3 : Continuous g :=
  rEc.comp (cC.mul (rSc.pow 2))
 have j4 : (∫ θ in (0 : ℝ)..(2 * π), g θ) =
   (∫ θ in (0 : ℝ)..(π / 2), g θ) + (∫ θ in (π / 2)..π, g θ) +
   (∫ θ in π..(3 * π / 2), g θ) + (∫ θ in (3 * π / 2)..(2 * π), g θ) := by
  symm
  rw [intervalIntegral.integral_add_adjacent_intervals (j3.intervalIntegrable (μ := volume) 0 (π / 2))
     (j3.intervalIntegrable (μ := volume) (π / 2) π),
    intervalIntegral.integral_add_adjacent_intervals (j3.intervalIntegrable (μ := volume) 0 π)
     (j3.intervalIntegrable (μ := volume) π (3 * π / 2)),
    intervalIntegral.integral_add_adjacent_intervals (j3.intervalIntegrable (μ := volume) 0 (3 * π / 2))
     (j3.intervalIntegrable (μ := volume) (3 * π / 2) (2 * π))]
 have hq2 : (∫ θ in (π / 2)..π, g θ) = ∫ θ in (0 : ℝ)..(π / 2), g θ := by
  have h := intervalIntegral.integral_comp_sub_left g π (a := 0) (b := π / 2)
  have j5 : π - π / 2 = π / 2 := by ring
  rw [sub_zero, j5] at h
  rw [← h]
  congr 1; ext θ; simp [g, Real.sin_pi_sub]
 have hq3 : (∫ θ in π..(3 * π / 2), g θ) = ∫ θ in (0 : ℝ)..(π / 2), g θ := by
  have h := intervalIntegral.integral_comp_add_right g π (a := 0) (b := π / 2)
  have j6 : π / 2 + π = 3 * π / 2 := by ring
  rw [zero_add, j6] at h
  rw [← h]
  congr 1; ext θ; simp [g, Real.sin_add_pi]
 have hq4 : (∫ θ in (3 * π / 2)..(2 * π), g θ) = ∫ θ in (0 : ℝ)..(π / 2), g θ := by
  have h := intervalIntegral.integral_comp_sub_left g (2 * π) (a := 0) (b := π / 2)
  have j5 : 2 * π - π / 2 = 3 * π / 2 := by ring
  rw [sub_zero, j5] at h
  rw [← h]
  congr 1; ext θ; simp [g, Real.sin_two_pi_sub]
 set b : ℝ := c * u ^ 2 * (2 / π) ^ 2
 have j7 : 0 < b := by positivity
 have hq1 : (∫ θ in (0 : ℝ)..(π / 2), g θ) ≤ √(π / b) := by
  have j8 : (∫ θ in (0 : ℝ)..(π / 2), g θ) ≤ ∫ θ in (0 : ℝ)..(π / 2), Real.exp (-b * θ ^ 2) := by
   refine intervalIntegral.integral_mono_on (by positivity) (j3.intervalIntegrable _ _)
    ((rEc.comp (cC.mul (continuous_pow 2))).intervalIntegrable _ _) ?_
   intro θ hθ
   apply Real.exp_le_exp.mpr
   have j9 : (2 / π) * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1 hθ.2
   have hsq : ((2 / π) * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
    pow_le_pow_left₀ (mN (by positivity) hθ.1) j9 2
   have hcu : 0 ≤ c * u ^ 2 := by positivity
   have hmul := mL hsq hcu
   simp only [b]; linarith
  have j10 : (∫ θ in (0 : ℝ)..(π / 2), Real.exp (-b * θ ^ 2)) ≤ ∫ θ : ℝ, Real.exp (-b * θ ^ 2) := by
   rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
   exact setIntegral_le_integral (integrable_exp_neg_mul_sq j7)
    (Ev fun _ => (rEp _).le)
  exact (j8.trans j10).trans (lEq (integral_gaussian b))
 have hsqrt : 4 * √(π / b) = 2 * π * √(π / c) / u := by
  have h1 : π / b = (π / (2 * u)) ^ 2 * (π / c) := by
   simp only [b]; field_simp [Real.pi_ne_zero, hc.ne', hu.ne']
  rw [h1, Real.sqrt_mul (sN _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ π / (2 * u))]
  field_simp [hu.ne']; ring
 linarith
def Wg (L W θ : ℝ) (p : R2) : ℝ :=
 (L * W)⁻¹ * Real.exp (-π * ((L⁻¹ * Qc (-θ) p 0) ^ 2 + (W⁻¹ * Qc (-θ) p 1) ^ 2))
def Wh (L W θ : ℝ) (ξ : R2) : ℝ :=
 Real.exp (-π * ((L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2))
def Wi (L W θ : ℝ) (ξ : R2) : ℝ :=
 -2 * π * (L ^ 2 - W ^ 2) * (Qc (-θ) ξ 0) * (Qc (-θ) ξ 1) * Wh L W θ ξ
lemma Wj {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (θ : ℝ) (p : R2) :
  0 ≤ Wg L W θ p :=
 mN (inv_nonneg.mpr (mul_pos hL hW).le) (rEp _).le
lemma Wk (L W θ : ℝ) (p : R2) :
  Wg L W θ p = Wg W L (θ + π / 2) p := by
 unfold Wg
 have h0 : Qc (-(θ + π / 2)) p 0 = Qc (-θ) p 1 := by
  simp only [Qd, Qe]
  rw [show -(θ + π / 2) = -θ - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring
 have h1 : Qc (-(θ + π / 2)) p 1 = -(Qc (-θ) p 0) := by
  simp only [Qd, Qe]
  rw [show -(θ + π / 2) = -θ - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring
 rw [h0, h1, mul_neg, neg_sq, mul_comm W L, add_comm]
lemma Wl {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (θ : ℝ) :
  Integrable (fun ξ : R2 => (Wh L W θ ξ : ℂ)) volume := by
 have j0 : Integrable (fun q : R2 =>
   (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) volume := by
  refine (Qo _).mpr ?_
  have h1 : Integrable (fun x : ℝ => Real.exp (-(π * L ^ 2) * x ^ 2)) volume :=
   integrable_exp_neg_mul_sq (by positivity)
  have h2 : Integrable (fun y : ℝ => Real.exp (-(π * W ^ 2) * y ^ 2)) volume :=
   integrable_exp_neg_mul_sq (by positivity)
  have j1 := h1.mul_prod h2
  have heq : (fun p : ℝ × ℝ =>
    (Real.exp (-π * ((L * Q0 p.1 p.2 0) ^ 2 + (W * Q0 p.1 p.2 1) ^ 2)) : ℂ)) =
    fun p : ℝ × ℝ => (((Real.exp (-(π * L ^ 2) * p.1 ^ 2) *
     Real.exp (-(π * W ^ 2) * p.2 ^ 2)) : ℝ) : ℂ) := by
   ext ⟨x, y⟩
   simp only [Q1, mk2_apply_one, ← rEa]
   congr 2; ring
  rw [heq]
  exact j1.ofReal
 exact ((Qg (-θ)).integrable_comp_emb
  (Qc (-θ)).toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 j0
lemma Wm {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (θ : ℝ) (x : R2) :
  𝓕⁻ (fun ξ : R2 => (Wh L W θ ξ : ℂ)) x = (Wg L W θ x : ℂ) := by
 have j0 := Qi (-θ)
  (fun q : R2 => (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) x
 change 𝓕⁻ (fun ξ : R2 =>
   (Real.exp (-π * ((L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2)) : ℂ)) x = _
 rw [j0]
 set y : R2 := Qc (-θ) x
 have j1 : Integrable (fun q : R2 =>
   𝐞 (inner ℝ q y) • (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) volume := by
  have h0 := (Wl hL hW 0)
  have h0' : Integrable (fun q : R2 =>
    (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) volume := by
   convert h0 using 1; ext q; simp [Wh, Qd, Qe]
  refine h0'.norm.mono' ?_ (Ev fun q => ?_)
  ·
   have j2 : Continuous (fun q : R2 => Complex.exp (↑(2 * π * inner ℝ q y) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cId.inner cC))).mul cC)
   have hg : Continuous (fun q : R2 =>
     (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) :=
    cR.comp (rEc.comp (cC.mul
     (((cC.mul (PiLp.continuous_apply 2 _ 0)).pow 2).add
      ((cC.mul (PiLp.continuous_apply 2 _ 1)).pow 2))))
   have hc : Continuous (fun q : R2 =>
     𝐞 (inner ℝ q y) • (Real.exp (-π * ((L * q 0) ^ 2 + (W * q 1) ^ 2)) : ℂ)) := by
    simp only [Csm, sEq, rFc]
    exact j2.mul hg
   exact hc.aestronglyMeasurable
  · rw [Csm, sEq, norm_mul, cNc, one_mul]
 rw [rFi, Qn j1]
 have h1d : ∀ (a t : ℝ), 0 < a →
   (∫ s : ℝ, 𝐞 (s * t) • (Real.exp (-π * (a * s) ^ 2) : ℂ)) =
    ((a⁻¹ * Real.exp (-π * (a⁻¹ * t) ^ 2) : ℝ) : ℂ) := by
  intro a t ha
  have hb : (0 : ℝ) < ((a ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact sq_pos_of_pos ha
  have hg := congr_fun (fourier_gaussian_pi hb) (-t)
  simp only [Real.fourier_real_eq_integral_exp_smul] at hg
  have j3 : (∫ s : ℝ, 𝐞 (s * t) • (Real.exp (-π * (a * s) ^ 2) : ℂ)) =
    ∫ s : ℝ, Complex.exp (↑(-2 * π * s * (-t)) * I) •
     Complex.exp (-↑π * ↑(a ^ 2) * ↑s ^ 2) := by
   congr 1; ext s
   simp only [Csm, sEq, rFc, Complex.ofReal_exp]
   congr 2 <;> (push_cast; ring)
  rw [j3, hg]
  have hpow' : ((a ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (a : ℂ) := by
   rw [← Complex.ofReal_cpow (sN a), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hpow',
   Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, one_div]
  congr 2; push_cast; field_simp [ha.ne']
 have j4 : ∀ u v : ℝ,
   𝐞 (inner ℝ (Q0 u v) y) • (Real.exp (-π * ((L * Q0 u v 0) ^ 2 + (W * Q0 u v 1) ^ 2)) : ℂ) =
    (𝐞 (u * y 0) • (Real.exp (-π * (L * u) ^ 2) : ℂ)) *
    (𝐞 (v * y 1) • (Real.exp (-π * (W * v) ^ 2) : ℂ)) := by
  intro u v
  rw [Q4, Q1, mk2_apply_one]
  simp only [Csm, sEq, rFc, Complex.ofReal_exp]
  have h1 : Complex.exp (↑(2 * π * (u * y 0 + v * y 1)) * I) =
    Complex.exp (↑(2 * π * (u * y 0)) * I) * Complex.exp (↑(2 * π * (v * y 1)) * I) := by
   rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (↑(-π * ((L * u) ^ 2 + (W * v) ^ 2))) =
    Complex.exp (↑(-π * (L * u) ^ 2)) * Complex.exp (↑(-π * (W * v) ^ 2)) := by
   rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2]; ring
 simp_rw [j4, integral_const_mul, integral_mul_const, h1d L (y 0) hL, h1d W (y 1) hW]
 simp only [Wg, y, ← Complex.ofReal_mul]
 congr 1
 rw [show L⁻¹ * Real.exp (-π * (L⁻¹ * Qc (-θ) x 0) ^ 2) *
   (W⁻¹ * Real.exp (-π * (W⁻¹ * Qc (-θ) x 1) ^ 2)) =
   (L⁻¹ * W⁻¹) * (Real.exp (-π * (L⁻¹ * Qc (-θ) x 0) ^ 2) *
    Real.exp (-π * (W⁻¹ * Qc (-θ) x 1) ^ 2)) by ring,
  ← rEa, ← mul_inv]
 congr 2; ring
lemma Wn {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (θ : ℝ)
  {g : R2 → ℂ} (hg : Integrable g volume) (x : R2) :
  (∫ y : R2, (Wg L W θ y : ℂ) * g (x - y)) =
   𝓕⁻ (fun ξ : R2 => (Wh L W θ ξ : ℂ) * 𝓕 g ξ) x := by
 have h1 : (∫ y : R2, (Wg L W θ y : ℂ) * g (x - y)) =
   ∫ y : R2, g y * (Wg L W θ (x - y) : ℂ) := by
  have hmp := (volume : Measure R2).measurePreserving_sub_left x
  have j0 := (MeasurableEquiv.subLeft x).measurableEmbedding
  rw [← hmp.integral_comp j0 (fun z => g z * (Wg L W θ (x - z) : ℂ))]
  congr 1; ext y; simp [sub_sub_cancel, mul_comm]
 rw [h1]
 have j1 := Wl hL hW θ
 have j2 : Integrable (fun p : R2 × R2 =>
   𝐞 (inner ℝ p.1 (x - p.2)) • ((Wh L W θ p.1 : ℂ) * g p.2)) (volume.prod volume) := by
  have j3 := j1.norm.mul_prod hg.norm
  refine j3.mono' ?_ (Ev fun p => ?_)
  ·
   have j4 : Continuous (fun p : R2 × R2 =>
     Complex.exp (↑(2 * π * inner ℝ p.1 (x - p.2)) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cFs.inner (cC.sub cSn)))).mul
     cC)
   have j5 : Continuous (fun p : R2 × R2 => (Wh L W θ p.1 : ℂ)) :=
    cR.comp (rEc.comp (cC.mul
     (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp
       ((Qc (-θ)).continuous.comp cFs))).pow 2).add
      ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp
       ((Qc (-θ)).continuous.comp cFs))).pow 2))))
   have j6 : AEStronglyMeasurable (fun p : R2 × R2 => g p.2) (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_snd
   have h1m : AEStronglyMeasurable (fun p : R2 × R2 =>
     𝐞 (inner ℝ p.1 (x - p.2)) • ((Wh L W θ p.1 : ℂ) * g p.2)) (volume.prod volume) := by
    simp only [Csm, sEq, rFc]
    exact (j4.aestronglyMeasurable.mul (j5.aestronglyMeasurable.mul j6))
   exact h1m
  · rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul]
 have j7 := integral_integral_swap
  (f := fun ξ y => 𝐞 (inner ℝ ξ (x - y)) • ((Wh L W θ ξ : ℂ) * g y)) j2
 have j8 : (∫ y : R2, g y * (Wg L W θ (x - y) : ℂ)) =
   ∫ y : R2, ∫ ξ : R2, 𝐞 (inner ℝ ξ (x - y)) • ((Wh L W θ ξ : ℂ) * g y) := by
  congr 1; ext y
  rw [← Wm hL hW θ (x - y), rFi, ← integral_const_mul]
  congr 1; ext ξ
  simp only [Csm, sEq]; ring
 have j9 : 𝓕⁻ (fun ξ : R2 => (Wh L W θ ξ : ℂ) * 𝓕 g ξ) x =
   ∫ ξ : R2, ∫ y : R2, 𝐞 (inner ℝ ξ (x - y)) • ((Wh L W θ ξ : ℂ) * g y) := by
  rw [rFi]
  congr 1; ext ξ
  rw [rFe, Csm, sEq, ← integral_const_mul, ← integral_const_mul]
  congr 1; ext y
  simp only [Csm, sEq, rFc, inner_sub_right]
  have j4 : Complex.exp (↑(2 * π * (inner ℝ ξ x - inner ℝ ξ y)) * I) =
    Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * Complex.exp (↑(2 * π * -inner ℝ ξ y) * I) := by
   rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [real_inner_comm ξ y, j4]; ring
 rw [j8, j9, j7]
lemma Wo (L W : ℝ) (ξ : R2) (θ : ℝ) :
  HasDerivAt (fun t => Wh L W t ξ) (Wi L W θ ξ) θ := by
 have hu : HasDerivAt (fun t => Qc (-t) ξ 0) (Qc (-θ) ξ 1) θ := by
  have j0 : (fun t => Qc (-t) ξ 0) = fun t => Real.cos t * ξ 0 + Real.sin t * ξ 1 := by
   ext t; simp [Qd]
  rw [j0]
  have h1 := ((Real.hasDerivAt_cos θ).mul_const (ξ 0)).add ((Real.hasDerivAt_sin θ).mul_const (ξ 1))
  have hd : -Real.sin θ * ξ 0 + Real.cos θ * ξ 1 = Qc (-θ) ξ 1 := by
   simp [Qe]
  rw [← hd]; exact h1
 have hv : HasDerivAt (fun t => Qc (-t) ξ 1) (-(Qc (-θ) ξ 0)) θ := by
  have j0 : (fun t => Qc (-t) ξ 1) = fun t => -(Real.sin t * ξ 0) + Real.cos t * ξ 1 := by
   ext t; simp [Qe]
  rw [j0]
  have h1 := (((Real.hasDerivAt_sin θ).mul_const (ξ 0)).neg).add
   ((Real.hasDerivAt_cos θ).mul_const (ξ 1))
  have hd : -(Real.cos θ * ξ 0) + -Real.sin θ * ξ 1 = -(Qc (-θ) ξ 0) := by
   simp [Qd]; ring
  rw [← hd]; exact h1
 have hu2 : HasDerivAt (fun t => (L * Qc (-t) ξ 0) ^ 2)
   (2 * L ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1) θ := by
  have h1 := (hu.const_mul L).pow 2
  have hd : (2 : ℕ) * (L * Qc (-θ) ξ 0) ^ (2 - 1) * (L * Qc (-θ) ξ 1) =
    2 * L ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1 := by norm_num; ring
  rw [← hd]; exact h1
 have hv2 : HasDerivAt (fun t => (W * Qc (-t) ξ 1) ^ 2)
   (-2 * W ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1) θ := by
  have h1 := (hv.const_mul W).pow 2
  have hd : (2 : ℕ) * (W * Qc (-θ) ξ 1) ^ (2 - 1) * (W * -(Qc (-θ) ξ 0)) =
    -2 * W ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1 := by norm_num; ring
  rw [← hd]; exact h1
 have j1 := ((hu2.add hv2).const_mul (-π)).exp
 have hd : Real.exp (-π * ((L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2)) *
   (-π * (2 * L ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1 +
    -2 * W ^ 2 * Qc (-θ) ξ 0 * Qc (-θ) ξ 1)) = Wi L W θ ξ := by
  simp only [Wi, Wh]; ring
 rw [← hd]; exact j1
set_option maxHeartbeats 600000 in
lemma Wp {L W : ℝ} (hW : 0 < W) (hWL : W ≤ L) {K : ℕ}
  (hLW : L / W ≤ (2 : ℝ) ^ K) (m : Fin (K + 2)) (ξ : R2)
  (hξ : if m.val = 0 then ‖ξ‖ < L⁻¹
     else if m.val ≤ K then (2 : ℝ) ^ (m.val - 1) * L⁻¹ ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ m.val * L⁻¹
     else (2 : ℝ) ^ K * L⁻¹ ≤ ‖ξ‖) :
  let h : ℝ := if m.val = 0 then 1 else if m.val ≤ K then ((2 : ℝ) ^ m.val)⁻¹ else ((2 : ℝ) ^ K)⁻¹
  (2 / h) * (∫ θ in (0 : ℝ)..(2 * π), (Wh L W θ ξ) ^ 2) +
   2 * h * (∫ θ in (0 : ℝ)..(2 * π), (Wi L W θ ξ) ^ 2) ≤ 1000 := by
 intro h
 have hL : 0 < L := lt_of_lt_of_le hW hWL
 have j0 : (3 : ℝ) < π := Real.pi_gt_three
 have j1 : π < 3.15 := Real.pi_lt_d2
 have hxe : ∀ {c x : ℝ}, 0 < c → 0 ≤ x → x * Real.exp (-c * x) ≤ 1 / c := by
  intro c x hc hx
  have h1 : 1 + c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have h2 : c * x ≤ Real.exp (c * x) := by linarith
  have h3 := mR h2 (rEp (-c * x)).le
  rw [show -c * x = -(c * x) by ring, ← rEa, add_neg_cancel, Real.exp_zero] at h3
  rw [le_div_iff₀ hc, show -c * x = -(c * x) by ring]; linarith
 by_cases hm0 : m.val = 0
 ·
  have hh : h = 1 := by simp [h, hm0]
  have hr : ‖ξ‖ < L⁻¹ := by simpa [hm0] using hξ
  rw [hh]
  have j2 : Continuous (fun θ : ℝ => Wh L W θ ξ) :=
   continuous_iff_continuousAt.mpr fun t => (Wo L W ξ t).continuousAt
  have h1 : (∫ θ in (0 : ℝ)..(2 * π), (Wh L W θ ξ) ^ 2) ≤ 2 * π := by
   have hle := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    ((continuous_pow 2 |>.comp j2).intervalIntegrable (μ := volume) _ _)
    ((cC (y := (1 : ℝ))).intervalIntegrable (μ := volume) _ _)
    (fun θ _ => by
     dsimp only [Function.comp_apply]
     have hg1 : Wh L W θ ξ ≤ 1 := Real.exp_le_one_iff.mpr (by
       have : 0 ≤ (L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2 := by positivity
       nlinarith [Real.pi_pos])
     have hg0 : 0 ≤ Wh L W θ ξ := (rEp _).le
     nlinarith)
   simpa using hle
  have h2 : (∫ θ in (0 : ℝ)..(2 * π), (Wi L W θ ξ) ^ 2) ≤ 8 * π ^ 3 := by
   have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π), (Wi L W θ ξ) ^ 2 ≤ 4 * π ^ 2 := by
    intro θ _
    have j3 : (Qc (-θ) ξ 0) ^ 2 + (Qc (-θ) ξ 1) ^ 2 = ‖ξ‖ ^ 2 := by
     rw [← Q5, LinearIsometryEquiv.norm_map]
    have j4 : |Qc (-θ) ξ 0| ≤ ‖ξ‖ := by
     have : (Qc (-θ) ξ 0) ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith [sN (Qc (-θ) ξ 1)]
     rw [← sq_abs] at this
     nlinarith [aN (Qc (-θ) ξ 0), nN ξ]
    have j5 : |Qc (-θ) ξ 1| ≤ ‖ξ‖ := by
     have : (Qc (-θ) ξ 1) ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith [sN (Qc (-θ) ξ 0)]
     rw [← sq_abs] at this
     nlinarith [aN (Qc (-θ) ξ 1), nN ξ]
    have j6 : |L ^ 2 - W ^ 2| ≤ L ^ 2 := by
     rw [aOn (by nlinarith)]; linarith [sN W]
    have hrL : L * ‖ξ‖ ≤ 1 := by
     have := mL hr.le hL.le
     rwa [mul_inv_cancel₀ hL.ne'] at this
    have hg1 : Wh L W θ ξ ≤ 1 := Real.exp_le_one_iff.mpr (by
     have : 0 ≤ (L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2 := by positivity
     nlinarith [Real.pi_pos])
    have j7 : |Wi L W θ ξ| ≤ 2 * π := by
     unfold Wi
     rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
       aOp (by norm_num : (0 : ℝ) < 2), aOp Real.pi_pos,
       aOp (show 0 < Wh L W θ ξ from rEp _)]
     have h1 : |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| ≤ (L * ‖ξ‖) ^ 2 := by
       have huv : |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| ≤ ‖ξ‖ ^ 2 := by
         rw [sq]; exact mul_le_mul j4 j5 (aN _) (nN ξ)
       calc
         |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1|
          = |L ^ 2 - W ^ 2| * (|Qc (-θ) ξ 0| * |Qc (-θ) ξ 1|) := by ring
         _ ≤ L ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul j6 huv (by positivity) (sN L)
         _ = (L * ‖ξ‖) ^ 2 := by ring
     have h2 : (L * ‖ξ‖) ^ 2 ≤ 1 := by nlinarith [mN hL.le (nN ξ)]
     have h3 : |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| * Wh L W θ ξ ≤ 1 := by
       nlinarith [show 0 < Wh L W θ ξ from rEp _,
         aN (L ^ 2 - W ^ 2), aN (Qc (-θ) ξ 0), aN (Qc (-θ) ξ 1)]
     have h4 : 2 * π * |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| * Wh L W θ ξ =
         2 * π * (|L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| * Wh L W θ ξ) := by ring
     nlinarith [Real.pi_pos]
    rw [← sq_abs]
    have : |Wi L W θ ξ| ^ 2 ≤ (2 * π) ^ 2 :=
     pow_le_pow_left₀ (aN _) j7 2
    linarith
   have hcd : Continuous (fun θ : ℝ => (Wi L W θ ξ) ^ 2) := by
    unfold Wi Wh
    have h0 : Continuous (fun θ : ℝ => Qc (-θ) ξ 0) := by
     have : (fun θ : ℝ => Qc (-θ) ξ 0) = fun θ => Real.cos θ * ξ 0 + Real.sin θ * ξ 1 := by
       ext θ; simp [Qd]
     rw [this]; exact (rCc.mul cC).add
       (rSc.mul cC)
    have h1 : Continuous (fun θ : ℝ => Qc (-θ) ξ 1) := by
     have : (fun θ : ℝ => Qc (-θ) ξ 1) = fun θ => -(Real.sin θ * ξ 0) + Real.cos θ * ξ 1 := by
       ext θ; simp [Qe]
     rw [this]; exact ((rSc.mul cC).neg).add
       (rCc.mul cC)
    exact (((((cC.mul h0).mul h1).mul
     (rEc.comp (cC.mul
       (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2)))))).pow 2)
   have hle := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    (hcd.intervalIntegrable (μ := volume) _ _) (cC.intervalIntegrable (μ := volume) _ _) hpt
   rw [intervalIntegral.integral_const, sEq, sub_zero] at hle
   linarith
  have j8 : π ^ 2 < 10 := by nlinarith
  have hpi3 : π ^ 3 < 32 := by nlinarith
  linarith
 ·
  have j9 : 0 < ‖ξ‖ := by
   by_cases hmK : m.val ≤ K
   ·
    have h1 := (by simpa [hm0, hmK] using hξ : (2 : ℝ) ^ (m.val - 1) * L⁻¹ ≤ ‖ξ‖ ∧ _).1
    exact lt_of_lt_of_le (by positivity) h1
   ·
    have h1 := (by simpa [hm0, hmK] using hξ : (2 : ℝ) ^ K * L⁻¹ ≤ ‖ξ‖)
    exact lt_of_lt_of_le (by positivity) h1
  set r : ℝ := ‖ξ‖
  let z : ℂ := (ξ 0 : ℂ) + (ξ 1 : ℂ) * I
  have j10 : ‖z‖ = r := by
   have h1 : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Q5]; simp [z, sq]
   nlinarith [nN z, nN ξ]
  have j11 : z ≠ 0 := by intro hz; rw [hz, norm_zero] at j10; linarith
  set α : ℝ := Complex.arg z
  have hξ0 : ξ 0 = r * Real.cos α := by
   have := Complex.cos_arg j11
   simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, j10] at this
   rw [this, mul_div_cancel₀ _ j9.ne']
  have hξ1 : ξ 1 = r * Real.sin α := by
   have := Complex.sin_arg z
   simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, j10] at this
   rw [this, mul_div_cancel₀ _ j9.ne']
  have j12 : ∀ θ : ℝ, Qc (-θ) ξ 0 = r * Real.cos (θ - α) := fun θ => by
   simp only [Qd, hξ0, hξ1, Real.cos_neg, Real.sin_neg, Real.cos_sub]; ring
  have j13 : ∀ θ : ℝ, Qc (-θ) ξ 1 = -(r * Real.sin (θ - α)) := fun θ => by
   simp only [Qe, hξ0, hξ1, Real.cos_neg, Real.sin_neg, Real.sin_sub]; ring
  have j14 : ∀ φ : ℝ,
    L ^ 2 * Real.cos φ ^ 2 + W ^ 2 ≤ 2 * (L ^ 2 * Real.cos φ ^ 2 + W ^ 2 * Real.sin φ ^ 2) := by
   intro φ
   have hsc := Real.sin_sq_add_cos_sq φ
   have hLW2 : 0 ≤ (L ^ 2 - W ^ 2) * Real.cos φ ^ 2 := mN (by nlinarith) (sN _)
   have hW2s : 0 ≤ W ^ 2 * Real.sin φ ^ 2 := by positivity
   nlinarith
  have j15 : ∀ θ : ℝ, (Wh L W θ ξ) ^ 2 ≤
    Real.exp (-π * (r * W) ^ 2) * Real.exp (-π * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
   intro θ
   unfold Wh
   rw [← Real.exp_nat_mul, ← rEa, j12 θ, j13 θ]
   apply Real.exp_le_exp.mpr
   have h1 := j14 (θ - α)
   have h2 := mL h1 (sN r)
   have h3 := mL h2 Real.pi_pos.le
   push_cast; linarith
  have j16 : ∀ θ : ℝ, (Wi L W θ ξ) ^ 2 ≤
    8 * π * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) *
     Real.exp (-(π / 2) * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
   intro θ
   have h1 : (Wi L W θ ξ) ^ 2 =
     4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 * Real.sin (θ - α) ^ 2 *
       (Wh L W θ ξ) ^ 2 := by
    unfold Wi; rw [j12 θ, j13 θ]; ring
   rw [h1]
   have hLW4 : (L ^ 2 - W ^ 2) ^ 2 ≤ L ^ 4 := by
    have : 0 ≤ L ^ 2 - W ^ 2 := by nlinarith
    have : L ^ 2 - W ^ 2 ≤ L ^ 2 := by linarith [sN W]
    nlinarith [sN L]
   have j17 : Real.sin (θ - α) ^ 2 ≤ 1 := Real.sin_sq_le_one _
   have j18 : 4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 *
     Real.sin (θ - α) ^ 2 ≤ 4 * π ^ 2 * (r * L) ^ 2 * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
    have j19 : 4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 *
       Real.sin (θ - α) ^ 2 ≤ 4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 * 1 :=
     mL j17 (by positivity)
    have j20 : 4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 ≤
       4 * π ^ 2 * L ^ 4 * r ^ 4 * Real.cos (θ - α) ^ 2 := by
     have : 0 ≤ 4 * π ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 := by positivity
     nlinarith
    linarith [show 4 * π ^ 2 * L ^ 4 * r ^ 4 * Real.cos (θ - α) ^ 2 =
     4 * π ^ 2 * (r * L) ^ 2 * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2) by ring]
   have j21 : Real.exp (-π * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) =
     Real.exp (-(π / 2) * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2)) *
     Real.exp (-(π / 2) * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
    rw [← rEa]; congr 1; ring
   have hxe1 : ((r * L) ^ 2 * Real.cos (θ - α) ^ 2) *
     Real.exp (-(π / 2) * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2)) ≤ 2 / π := by
    have := hxe (c := π / 2) (x := (r * L) ^ 2 * Real.cos (θ - α) ^ 2) (by positivity) (by positivity)
    rwa [one_div_div] at this
   calc
    4 * π ^ 2 * (L ^ 2 - W ^ 2) ^ 2 * r ^ 4 * Real.cos (θ - α) ^ 2 * Real.sin (θ - α) ^ 2 *
         (Wh L W θ ξ) ^ 2
     ≤ (4 * π ^ 2 * (r * L) ^ 2 * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2)) *
         (Real.exp (-π * (r * W) ^ 2) * Real.exp (-π * (r * L) ^ 2 * Real.cos (θ - α) ^ 2)) :=
       mul_le_mul j18 (j15 θ) (sN _) (by positivity)
    _ = 4 * π ^ 2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) *
         (((r * L) ^ 2 * Real.cos (θ - α) ^ 2) *
          Real.exp (-(π / 2) * ((r * L) ^ 2 * Real.cos (θ - α) ^ 2))) *
         Real.exp (-(π / 2) * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by rw [j21]; ring
    _ ≤ 4 * π ^ 2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) * (2 / π) *
         Real.exp (-(π / 2) * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
       gcongr
    _ = 8 * π * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) *
         Real.exp (-(π / 2) * (r * L) ^ 2 * Real.cos (θ - α) ^ 2) := by
       field_simp [Real.pi_ne_zero]; ring
  have j22 : 0 < r * L := mul_pos j9 hL
  have j23 : (∫ θ in (0 : ℝ)..(2 * π), (Wh L W θ ξ) ^ 2) ≤ 2 * π / (r * L) := by
   have hc1 : Continuous (fun θ : ℝ => (Wh L W θ ξ) ^ 2) := by
    have j24 : (fun θ : ℝ => (Wh L W θ ξ) ^ 2) = fun θ =>
       (Real.exp (-π * ((L * (r * Real.cos (θ - α))) ^ 2 + (W * (-(r * Real.sin (θ - α)))) ^ 2))) ^ 2 := by
     ext θ; simp [Wh, j12, j13]
    rw [j24]
    exact (rEc.comp (cC.mul
     (((cC.mul (cC.mul
         (rCc.comp (cId.sub cC)))).pow 2).add
      ((cC.mul ((cC.mul
         (rSc.comp (cId.sub cC))).neg)).pow 2)))).pow 2
   have j25 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    (hc1.intervalIntegrable (μ := volume) _ _)
    ((cC.mul (rEc.comp (cC.mul
     ((rCc.comp (cId.sub cC)).pow 2)))).intervalIntegrable (μ := volume) _ _)
    (fun θ _ => j15 θ)
   simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at j25
   rw [intervalIntegral.integral_const_mul] at j25
   have hib := Wf Real.pi_pos j22 α
   rw [div_self Real.pi_ne_zero, Real.sqrt_one, mul_one] at hib
   have j26 : Real.exp (-π * (r * W) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ π * (r * W) ^ 2 := by positivity
    linarith)
   have h2 := mul_le_mul j26 hib
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ => (rEp _).le) zero_le_one
   linarith
  have j27 : (∫ θ in (0 : ℝ)..(2 * π), (Wi L W θ ξ) ^ 2) ≤
    16 * π ^ 2 * √2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) / (r * L) := by
   have hc2 : Continuous (fun θ : ℝ => (Wi L W θ ξ) ^ 2) := by
    have j24 : (fun θ : ℝ => (Wi L W θ ξ) ^ 2) = fun θ =>
       (-2 * π * (L ^ 2 - W ^ 2) * (r * Real.cos (θ - α)) * (-(r * Real.sin (θ - α))) *
         Real.exp (-π * ((L * (r * Real.cos (θ - α))) ^ 2 + (W * (-(r * Real.sin (θ - α)))) ^ 2))) ^ 2 := by
     ext θ; simp [Wi, Wh, j12, j13]
    rw [j24]
    have j28 : Continuous (fun θ : ℝ => Real.cos (θ - α)) :=
     rCc.comp (cId.sub cC)
    have j29 : Continuous (fun θ : ℝ => Real.sin (θ - α)) :=
     rSc.comp (cId.sub cC)
    exact (((((cC.mul (cC.mul j28)).mul
     ((cC.mul j29).neg)).mul
     (rEc.comp (cC.mul
       (((cC.mul (cC.mul j28)).pow 2).add
        ((cC.mul ((cC.mul j29).neg)).pow 2)))))).pow 2)
   have j25 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    (hc2.intervalIntegrable (μ := volume) _ _)
    ((cC.mul (rEc.comp (cC.mul
     ((rCc.comp (cId.sub cC)).pow 2)))).intervalIntegrable (μ := volume) _ _)
    (fun θ _ => j16 θ)
   simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at j25
   rw [intervalIntegral.integral_const_mul] at j25
   have hib := Wf (c := π / 2) (by positivity) j22 α
   have j8 : π / (π / 2) = 2 := by field_simp [Real.pi_ne_zero]
   rw [j8] at hib
   have j30 := mL hib (by positivity :
    0 ≤ 8 * π * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2))
   refine (j25.trans j30).trans (lEq ?_); ring
  have j31 : √2 < 2 := by
   have : √2 < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
   have h4 : √(4 : ℝ) = 2 := by norm_num
   linarith
  by_cases hmK : m.val ≤ K
  ·
   have hh : h = ((2 : ℝ) ^ m.val)⁻¹ := by simp [h, hm0, hmK]
   have j32 : (2 : ℝ) ^ (m.val - 1) * L⁻¹ ≤ r ∧ r < (2 : ℝ) ^ m.val * L⁻¹ := by
    simpa [hm0, hmK] using hξ
   have j33 : (0 : ℝ) < (2 : ℝ) ^ m.val := by positivity
   have j34 : (2 : ℝ) ^ m.val / 2 ≤ r * L := by
    have h1 := mR j32.1 hL.le
    rw [mul_assoc, inv_mul_cancel₀ hL.ne', mul_one] at h1
    have hm1 : m.val = (m.val - 1) + 1 := by omega
    have h2 : (2 : ℝ) ^ m.val / 2 = (2 : ℝ) ^ (m.val - 1) := by
     conv_lhs => rw [hm1, pow_succ]
     ring
    linarith
   have j35 : r * L ≤ (2 : ℝ) ^ m.val := by
    have h1 := mR j32.2.le hL.le
    rwa [mul_assoc, inv_mul_cancel₀ hL.ne', mul_one] at h1
   have j36 : (2 : ℝ) ^ m.val / (r * L) ≤ 2 := by
    rw [div_le_iff₀ j22]; linarith
   rw [hh]
   have hT1 : (2 / ((2 : ℝ) ^ m.val)⁻¹) * (∫ θ in (0 : ℝ)..(2 * π), (Wh L W θ ξ) ^ 2) ≤ 8 * π := by
    have h1 := mL j23 (by positivity : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ m.val)⁻¹)
    have h2 : (2 / ((2 : ℝ) ^ m.val)⁻¹) * (2 * π / (r * L)) = 4 * π * ((2 : ℝ) ^ m.val / (r * L)) := by
     rw [div_inv_eq_mul]; ring
    rw [h2] at h1
    nlinarith [Real.pi_pos]
   have hT2 : 2 * ((2 : ℝ) ^ m.val)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), (Wi L W θ ξ) ^ 2) ≤
     32 * π ^ 2 * √2 := by
    have h1 := mL j27 (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ m.val)⁻¹)
    have j26 : Real.exp (-π * (r * W) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
     have : 0 ≤ π * (r * W) ^ 2 := by positivity
     linarith)
    have h2 : 2 * ((2 : ℝ) ^ m.val)⁻¹ *
       (16 * π ^ 2 * √2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) / (r * L)) ≤
       32 * π ^ 2 * √2 * (r * L / (2 : ℝ) ^ m.val) := by
     have hrw : 2 * ((2 : ℝ) ^ m.val)⁻¹ *
         (16 * π ^ 2 * √2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) / (r * L)) =
         32 * π ^ 2 * √2 * (r * L / (2 : ℝ) ^ m.val) * Real.exp (-π * (r * W) ^ 2) := by
       field_simp [j22.ne', j33.ne']; ring
     rw [hrw]
     exact mul_le_of_le_one_right (by positivity) j26
    have h3 : r * L / (2 : ℝ) ^ m.val ≤ 1 := (div_le_one j33).mpr j35
    have h4 : 32 * π ^ 2 * √2 * (r * L / (2 : ℝ) ^ m.val) ≤ 32 * π ^ 2 * √2 :=
     mul_le_of_le_one_right (by positivity) h3
    exact h1.trans (h2.trans h4)
   have j8 : π ^ 2 < 10 := by nlinarith
   nlinarith [Real.sqrt_nonneg 2]
  ·
   have hh : h = ((2 : ℝ) ^ K)⁻¹ := by simp [h, hm0, hmK]
   have hhi : (2 : ℝ) ^ K * L⁻¹ ≤ r := by simpa [hm0, hmK] using hξ
   have j33 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
   have j34 : (2 : ℝ) ^ K ≤ r * L := by
    have h1 := mR hhi hL.le
    rwa [mul_assoc, inv_mul_cancel₀ hL.ne', mul_one] at h1
   have j36 : (2 : ℝ) ^ K / (r * L) ≤ 1 := (div_le_one j22).mpr j34
   rw [hh]
   have hT1 : (2 / ((2 : ℝ) ^ K)⁻¹) * (∫ θ in (0 : ℝ)..(2 * π), (Wh L W θ ξ) ^ 2) ≤ 4 * π := by
    have h1 := mL j23 (by positivity : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ K)⁻¹)
    have h2 : (2 / ((2 : ℝ) ^ K)⁻¹) * (2 * π / (r * L)) = 4 * π * ((2 : ℝ) ^ K / (r * L)) := by
     rw [div_inv_eq_mul]; ring
    rw [h2] at h1
    nlinarith [Real.pi_pos]
   have hT2 : 2 * ((2 : ℝ) ^ K)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), (Wi L W θ ξ) ^ 2) ≤
     32 * π * √2 := by
    have h1 := mL j27 (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ K)⁻¹)
    have j37 : (r * W) ^ 2 * Real.exp (-π * (r * W) ^ 2) ≤ 1 / π :=
     hxe Real.pi_pos (sN _)
    have j38 : (L / W) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 :=
     pow_le_pow_left₀ (by positivity) hLW 2
    have j39 : (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) ≤ ((2 : ℝ) ^ K) ^ 2 / π := by
     have j40 : (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) =
         (L / W) ^ 2 * ((r * W) ^ 2 * Real.exp (-π * (r * W) ^ 2)) := by
       field_simp [hW.ne']
     rw [j40]
     have hm := mul_le_mul j38 j37 (by positivity) (sN _)
     exact hm.trans (lEq (by ring))
    have h2 : 2 * ((2 : ℝ) ^ K)⁻¹ *
       (16 * π ^ 2 * √2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) / (r * L)) ≤
       32 * π * √2 * ((2 : ℝ) ^ K / (r * L)) := by
     have hrw : 2 * ((2 : ℝ) ^ K)⁻¹ *
         (16 * π ^ 2 * √2 * (r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2) / (r * L)) =
         (32 * π ^ 2 * √2 / ((2 : ℝ) ^ K * (r * L))) *
          ((r * L) ^ 2 * Real.exp (-π * (r * W) ^ 2)) := by
       field_simp [j33.ne', j22.ne']; ring
     rw [hrw]
     have hm := mL j39 (by positivity :
       0 ≤ 32 * π ^ 2 * √2 / ((2 : ℝ) ^ K * (r * L)))
     refine hm.trans (lEq ?_)
     field_simp [Real.pi_ne_zero, j33.ne', j22.ne']
    have h3 : 32 * π * √2 * ((2 : ℝ) ^ K / (r * L)) ≤ 32 * π * √2 :=
     mul_le_of_le_one_right (by positivity) j36
    exact h1.trans (h2.trans h3)
   nlinarith [Real.sqrt_nonneg 2]
def Wq (L : ℝ) (K : ℕ) (m : Fin (K + 2)) : Set R2 :=
 if m.val = 0 then {ξ : R2 | ‖ξ‖ < L⁻¹}
 else if m.val ≤ K then {ξ : R2 | (2 : ℝ) ^ (m.val - 1) * L⁻¹ ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ m.val * L⁻¹}
 else {ξ : R2 | (2 : ℝ) ^ K * L⁻¹ ≤ ‖ξ‖}
lemma Wr (L : ℝ) (K : ℕ) (m : Fin (K + 2)) : MeasurableSet (Wq L K m) := by
 simp only [Wq]
 split_ifs
 · exact measurableSet_lt continuous_norm.measurable measurable_const
 ·
  exact (measurableSet_le measurable_const continuous_norm.measurable).inter
   (measurableSet_lt continuous_norm.measurable measurable_const)
 · exact measurableSet_le measurable_const continuous_norm.measurable
lemma Ws {L : ℝ} (hL : 0 < L) (K : ℕ) (ξ : R2) :
  ∃! m : Fin (K + 2), ξ ∈ Wq L K m := by
 by_cases h0 : ‖ξ‖ < L⁻¹
 ·
  refine ⟨⟨0, by omega⟩, by simp [Wq, h0], fun m hm => ?_⟩
  by_contra hne
  have hm0 : m.val ≠ 0 := fun h => hne (Fin.ext h)
  by_cases hmK : m.val ≤ K
  ·
   simp only [Wq, hm0, hmK, ↓reduceIte, mem_setOf_eq] at hm
   have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (m.val - 1) := one_le_pow₀ (by norm_num)
   have : L⁻¹ ≤ (2 : ℝ) ^ (m.val - 1) * L⁻¹ := by nlinarith [inv_pos.mpr hL]
   linarith [hm.1]
  ·
   simp only [Wq, hm0, hmK, ↓reduceIte, mem_setOf_eq] at hm
   have hge : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
   have : L⁻¹ ≤ (2 : ℝ) ^ K * L⁻¹ := by nlinarith [inv_pos.mpr hL]
   linarith
 ·
  push Not at h0
  by_cases hhi : (2 : ℝ) ^ K * L⁻¹ ≤ ‖ξ‖
  ·
   refine ⟨⟨K + 1, by omega⟩, by simp [Wq, hhi], fun m hm => ?_⟩
   by_contra hne
   have j0 : m.val ≤ K := by
    have := m.isLt
    have j1 : m.val ≠ K + 1 := fun h => hne (Fin.ext h)
    omega
   by_cases hm0 : m.val = 0
   · simp only [Wq, hm0, ↓reduceIte, mem_setOf_eq] at hm; linarith
   ·
    simp only [Wq, hm0, j0, ↓reduceIte, mem_setOf_eq] at hm
    have j2 : (2 : ℝ) ^ m.val ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) j0
    have : (2 : ℝ) ^ m.val * L⁻¹ ≤ (2 : ℝ) ^ K * L⁻¹ :=
     mR j2 (inv_pos.mpr hL).le
    linarith [hm.2]
  ·
   push Not at hhi
   have hex : ∃ l : ℕ, 1 ≤ l ∧ l ≤ K ∧
     (2 : ℝ) ^ (l - 1) * L⁻¹ ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ l * L⁻¹ := by
    have hS : (Finset.filter (fun l => ‖ξ‖ < (2 : ℝ) ^ l * L⁻¹) (Finset.range (K + 1))).Nonempty :=
     ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhi⟩⟩
    set l := (Finset.filter (fun l => ‖ξ‖ < (2 : ℝ) ^ l * L⁻¹) (Finset.range (K + 1))).min' hS
    have j3 := Finset.min'_mem _ hS
    simp only [Finset.mem_filter, Finset.mem_range] at j3
    have j4 : 1 ≤ l := by
     by_contra hc
     have hl0 : l = 0 := by omega
     have j5 : ‖ξ‖ < (2 : ℝ) ^ l * L⁻¹ := j3.2
     rw [hl0, pow_zero, one_mul] at j5
     linarith
    have j6 : (2 : ℝ) ^ (l - 1) * L⁻¹ ≤ ‖ξ‖ := by
     by_contra hc
     push Not at hc
     have j7 : l - 1 ∈ Finset.filter (fun l => ‖ξ‖ < (2 : ℝ) ^ l * L⁻¹) (Finset.range (K + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
     have hle := Finset.min'_le _ _ j7
     omega
    exact ⟨l, j4, by omega, j6, j3.2⟩
   obtain ⟨l, hl1, hlK, hlo, hlt⟩ := hex
   refine ⟨⟨l, by omega⟩, by simp [Wq, show l ≠ 0 by omega, hlK, hlo, hlt], fun m hm => ?_⟩
   by_contra hne
   have j8 : m.val ≠ l := fun h => hne (Fin.ext h)
   by_cases hm0 : m.val = 0
   · simp only [Wq, hm0, ↓reduceIte, mem_setOf_eq] at hm; linarith
   ·
    by_cases hmK : m.val ≤ K
    ·
     simp only [Wq, hm0, hmK, ↓reduceIte, mem_setOf_eq] at hm
     rcases lt_or_gt_of_ne j8 with hlt' | hgt'
     ·
      have j2 : (2 : ℝ) ^ m.val ≤ (2 : ℝ) ^ (l - 1) :=
       pow_le_pow_right₀ (by norm_num) (by omega)
      have := mR j2 (inv_pos.mpr hL).le
      linarith [hm.2]
     ·
      have j2 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (m.val - 1) :=
       pow_le_pow_right₀ (by norm_num) (by omega)
      have := mR j2 (inv_pos.mpr hL).le
      linarith [hm.1]
    · simp only [Wq, hm0, hmK, ↓reduceIte, mem_setOf_eq] at hm; linarith
def Wt (L W : ℝ) (K : ℕ) (gc : R2 → ℂ) (m : Fin (K + 2)) (θ : ℝ) (ξ : R2) : ℂ :=
 (Wq L K m).indicator (fun ξ => (Wh L W θ ξ : ℂ) * 𝓕 gc ξ) ξ
def Wu (L W : ℝ) (K : ℕ) (gc : R2 → ℂ) (m : Fin (K + 2)) (θ : ℝ) (ξ : R2) : ℂ :=
 (Wq L K m).indicator (fun ξ => (Wi L W θ ξ : ℂ) * 𝓕 gc ξ) ξ
def Wv (L W : ℝ) (K : ℕ) (gc : R2 → ℂ) (m : Fin (K + 2)) (x : R2) (θ : ℝ) : ℂ :=
 𝓕⁻ (Wt L W K gc m θ) x
def Ww (L W : ℝ) (K : ℕ) (gc : R2 → ℂ) (m : Fin (K + 2)) (x : R2) (θ : ℝ) : ℂ :=
 𝓕⁻ (Wu L W K gc m θ) x
lemma Wx {L W : ℝ} (hW : 0 < W) (hWL : W ≤ L) (K : ℕ)
  {gc : R2 → ℂ} (hgc_int : Integrable gc volume) :
  Continuous (𝓕 gc) ∧
  (∀ θ ξ, |Wi L W θ ξ| ≤
   (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2)) ∧
  (∀ m θ, Integrable (Wt L W K gc m θ) volume) ∧
  (∀ m θ, Integrable (Wu L W K gc m θ) volume) ∧
  (∀ m x θ, HasDerivAt (Wv L W K gc m x) (Ww L W K gc m x θ) θ) ∧
  (∀ m, Continuous (fun p : R2 × ℝ => Wv L W K gc m p.1 p.2)) ∧
  (∀ m, Continuous (fun p : R2 × ℝ => Ww L W K gc m p.1 p.2)) := by
 have hL : 0 < L := lt_of_lt_of_le hW hWL
 have j0 : ∀ ξ : R2, ‖𝓕 gc ξ‖ ≤ ∫ y : R2, ‖gc y‖ := fun ξ => by
  rw [rFe]
  refine (nI _).trans (lEq ?_)
  congr 1; ext y; rw [Csm, sEq, norm_mul, cNc, one_mul]
 set M1 : ℝ := ∫ y : R2, ‖gc y‖
 have hM1 : 0 ≤ M1 := iNn fun _ => nN _
 have j1 : Continuous (𝓕 gc) := by
  have heq : 𝓕 gc = fun ξ : R2 => ∫ y : R2, 𝐞 (-inner ℝ y ξ) • gc y :=
   funext fun ξ => rFe gc ξ
  rw [heq]
  refine continuous_of_dominated (bound := fun y => ‖gc y‖)
   (fun ξ => by
    have j2 : Continuous (fun y : R2 => Complex.exp (↑(2 * π * -inner ℝ y ξ) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cId.inner cC).neg)).mul cC)
    have h1 : (fun y : R2 => 𝐞 (-inner ℝ y ξ) • gc y) =
       fun y => Complex.exp (↑(2 * π * -inner ℝ y ξ) * I) * gc y := by
      ext y; simp [Csm, sEq, rFc]
    rw [h1]; exact j2.aestronglyMeasurable.mul hgc_int.aestronglyMeasurable)
   (fun ξ => Ev fun y => by
    rw [Csm, sEq, norm_mul, cNc, one_mul])
   hgc_int.norm
   (Ev fun y => by
    have j2 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * -inner ℝ y ξ) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cC.inner cId).neg)).mul cC)
    have h1 : (fun ξ : R2 => 𝐞 (-inner ℝ y ξ) • gc y) =
       fun ξ => Complex.exp (↑(2 * π * -inner ℝ y ξ) * I) * gc y := by
      ext ξ; simp [Csm, sEq, rFc]
    rw [h1]; exact j2.mul cC)
 have j3 : Integrable (fun ξ : R2 =>
   (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) * M1) volume := by
  have j4 : Integrable (fun ξ : R2 =>
    (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2)) volume := by
   have j5 : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-(π * W ^ 2 / 2) * t) ≤ 2 / (π * W ^ 2) := by
    intro t ht
    have h1 : 1 + (π * W ^ 2 / 2) * t ≤ Real.exp ((π * W ^ 2 / 2) * t) := by
      linarith [Real.add_one_le_exp ((π * W ^ 2 / 2) * t)]
    have h2 := mR (by linarith : (π * W ^ 2 / 2) * t ≤ Real.exp ((π * W ^ 2 / 2) * t))
      (rEp (-(π * W ^ 2 / 2) * t)).le
    rw [show -(π * W ^ 2 / 2) * t = -((π * W ^ 2 / 2) * t) by ring,
      ← rEa, add_neg_cancel, Real.exp_zero] at h2
    rw [le_div_iff₀ (by positivity : 0 < π * W ^ 2)]
    have h3 : (π * W ^ 2 / 2) * t * Real.exp (-((π * W ^ 2 / 2) * t)) =
       t * Real.exp (-(π * W ^ 2 / 2) * t) * (π * W ^ 2) / 2 := by
      rw [neg_mul]; ring
    linarith
   have j6 : Integrable (fun ξ : R2 => Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2)) volume := by
    refine (Qo _).mpr ?_
    have h1 := integrable_exp_neg_mul_sq (by positivity : 0 < π * W ^ 2 / 2)
    have heq : (fun p : ℝ × ℝ => Real.exp (-(π * W ^ 2 / 2) * ‖Q0 p.1 p.2‖ ^ 2)) =
       fun p : ℝ × ℝ => Real.exp (-(π * W ^ 2 / 2) * p.1 ^ 2) *
        Real.exp (-(π * W ^ 2 / 2) * p.2 ^ 2) := by
      ext ⟨u, v⟩; rw [Q6, ← rEa]; congr 1; ring
    rw [heq]; exact h1.mul_prod h1
   refine (j6.const_mul (4 * L ^ 2 / W ^ 2 + 1)).mono' ?_ (Ev fun ξ => ?_)
   ·
    exact ((cC.mul (continuous_norm.pow 2) |>.add cC).mul
      (rEc.comp (cC.mul (continuous_norm.pow 2)))).aestronglyMeasurable
   ·
    rw [rNa, aOn (by positivity)]
    have hsp : Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) =
       Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) := by
      rw [← rEa]; congr 1; ring
    rw [hsp]
    have h1 : 2 * π * L ^ 2 * (‖ξ‖ ^ 2 * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2)) ≤
       4 * L ^ 2 / W ^ 2 := by
      have := mL (j5 (‖ξ‖ ^ 2) (sN _)) (by positivity : 0 ≤ 2 * π * L ^ 2)
      refine this.trans (lEq ?_); field_simp [Real.pi_ne_zero, hW.ne']; ring
    have h2 : Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ (π * W ^ 2 / 2) * ‖ξ‖ ^ 2 := by positivity
      linarith
    have h3 : (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) ≤
       4 * L ^ 2 / W ^ 2 + 1 := by linarith
    calc
      (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) *
        (Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2))
       = ((2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2)) *
        Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) := by ring
      _ ≤ (4 * L ^ 2 / W ^ 2 + 1) * Real.exp (-(π * W ^ 2 / 2) * ‖ξ‖ ^ 2) :=
        mR h3 (rEp _).le
  exact j4.mul_const M1
 have j7 : ∀ θ ξ, Wh L W θ ξ ≤ Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) := by
  intro θ ξ
  unfold Wh
  apply Real.exp_le_exp.mpr
  have j8 : (Qc (-θ) ξ 0) ^ 2 + (Qc (-θ) ξ 1) ^ 2 = ‖ξ‖ ^ 2 := by
   rw [← Q5, LinearIsometryEquiv.norm_map]
  have h1 : W ^ 2 * ‖ξ‖ ^ 2 ≤ (L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2 := by
   have : W ^ 2 ≤ L ^ 2 := by nlinarith
   nlinarith [sN (Qc (-θ) ξ 0), sN (Qc (-θ) ξ 1)]
  nlinarith [Real.pi_pos]
 have j9 : ∀ θ ξ, |Wi L W θ ξ| ≤
   (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) := by
  intro θ ξ
  unfold Wi
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
   aOp (by norm_num : (0 : ℝ) < 2), aOp Real.pi_pos,
   aOp (show 0 < Wh L W θ ξ from rEp _)]
  have j8 : (Qc (-θ) ξ 0) ^ 2 + (Qc (-θ) ξ 1) ^ 2 = ‖ξ‖ ^ 2 := by
   rw [← Q5, LinearIsometryEquiv.norm_map]
  have huv : |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| ≤ ‖ξ‖ ^ 2 := by
   have h0 : |Qc (-θ) ξ 0| ≤ ‖ξ‖ := by
    have : |Qc (-θ) ξ 0| ^ 2 ≤ ‖ξ‖ ^ 2 := by rw [sq_abs]; linarith [sN (Qc (-θ) ξ 1)]
    nlinarith [aN (Qc (-θ) ξ 0), nN ξ]
   have h1 : |Qc (-θ) ξ 1| ≤ ‖ξ‖ := by
    have : |Qc (-θ) ξ 1| ^ 2 ≤ ‖ξ‖ ^ 2 := by rw [sq_abs]; linarith [sN (Qc (-θ) ξ 0)]
    nlinarith [aN (Qc (-θ) ξ 1), nN ξ]
   rw [sq]; exact mul_le_mul h0 h1 (aN _) (nN ξ)
  have j10 : |L ^ 2 - W ^ 2| ≤ L ^ 2 := by
   rw [aOn (by nlinarith)]; linarith [sN W]
  have j11 : 2 * π * |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| ≤
    2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1 := by
   have h1 : |L ^ 2 - W ^ 2| * (|Qc (-θ) ξ 0| * |Qc (-θ) ξ 1|) ≤ L ^ 2 * ‖ξ‖ ^ 2 :=
    mul_le_mul j10 huv (by positivity) (sN L)
   have : 2 * π * |L ^ 2 - W ^ 2| * |Qc (-θ) ξ 0| * |Qc (-θ) ξ 1| =
      2 * π * (|L ^ 2 - W ^ 2| * (|Qc (-θ) ξ 0| * |Qc (-θ) ξ 1|)) := by ring
   nlinarith [Real.pi_pos]
  exact mul_le_mul j11 (j7 θ ξ) (rEp _).le (by positivity)
 have hΦ_int : ∀ m θ, Integrable (Wt L W K gc m θ) volume := by
  intro m θ
  refine j3.mono' ?_ (Ev fun ξ => ?_)
  ·
   refine ((cR.comp (rEc.comp (cC.mul
    (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp (Qc (-θ)).continuous)).pow 2).add
     ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp (Qc (-θ)).continuous)).pow 2))))).mul
    j1).aestronglyMeasurable.indicator (Wr L K m)
  ·
   simp only [Wt]
   by_cases hmem : ξ ∈ Wq L K m
   ·
    rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa,
      aOp (show 0 < Wh L W θ ξ from rEp _)]
    have h1 : Wh L W θ ξ ≤ (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) := by
      have := j7 θ ξ
      have hnn : 0 ≤ 2 * π * L ^ 2 * ‖ξ‖ ^ 2 := by positivity
      nlinarith [rEp (-π * W ^ 2 * ‖ξ‖ ^ 2)]
    exact mul_le_mul h1 (j0 ξ) (nN _) (by positivity)
   · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
 have hΦ'_int : ∀ m θ, Integrable (Wu L W K gc m θ) volume := by
  intro m θ
  refine j3.mono' ?_ (Ev fun ξ => ?_)
  ·
   have hc0 : Continuous (fun ξ : R2 => Qc (-θ) ξ 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (Qc (-θ)).continuous
   have hc1 : Continuous (fun ξ : R2 => Qc (-θ) ξ 1) :=
    (PiLp.continuous_apply 2 _ 1).comp (Qc (-θ)).continuous
   have hcd : Continuous (fun ξ : R2 => Wi L W θ ξ) :=
    (((cC.mul hc0).mul hc1).mul
      (rEc.comp (cC.mul
       (((cC.mul hc0).pow 2).add ((cC.mul hc1).pow 2)))))
   exact ((cR.comp hcd).mul j1).aestronglyMeasurable.indicator (Wr L K m)
  ·
   simp only [Wu]
   by_cases hmem : ξ ∈ Wq L K m
   ·
    rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa]
    exact mul_le_mul (j9 θ ξ) (j0 ξ) (nN _) (by positivity)
   · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
 have j12 : ∀ m x θ, HasDerivAt (Wv L W K gc m x) (Ww L W K gc m x θ) θ := by
  intro m x θ
  have j13 : ∀ t, AEStronglyMeasurable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wt L W K gc m t ξ) volume := by
   intro t
   have j2 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
    cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
   have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wt L W K gc m t ξ) =
      fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * Wt L W K gc m t ξ := by
    ext ξ; simp [Csm, sEq, rFc]
   rw [heq]; exact j2.aestronglyMeasurable.mul (hΦ_int m t).aestronglyMeasurable
  have hmeas_e' : AEStronglyMeasurable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wu L W K gc m θ ξ) volume := by
   have j2 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
    cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
   have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wu L W K gc m θ ξ) =
      fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * Wu L W K gc m θ ξ := by
    ext ξ; simp [Csm, sEq, rFc]
   rw [heq]; exact j2.aestronglyMeasurable.mul (hΦ'_int m θ).aestronglyMeasurable
  have j14 : Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wt L W K gc m θ ξ) volume := by
   refine (hΦ_int m θ).norm.mono' (j13 θ) (Ev fun ξ => ?_)
   rw [Csm, sEq, norm_mul, cNc, one_mul]
  have j15 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F := fun (t : ℝ) (ξ : R2) => 𝐞 (inner ℝ ξ x) • Wt L W K gc m t ξ)
   (F' := fun (t : ℝ) (ξ : R2) => 𝐞 (inner ℝ ξ x) • Wu L W K gc m t ξ)
   (s := univ) univ_mem
   (Ev j13) j14 hmeas_e'
   (Ev fun ξ t _ => by
    rw [Csm, sEq, norm_mul, cNc, one_mul]
    simp only [Wu]
    by_cases hmem : ξ ∈ Wq L K m
    ·
      rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa]
      exact mul_le_mul (j9 t ξ) (j0 ξ) (nN _) (by positivity)
    · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
   j3
   (Ev fun ξ t _ => by
    simp only [Wt, Wu]
    by_cases hmem : ξ ∈ Wq L K m
    ·
      simp only [Set.indicator_of_mem hmem]
      have hd1 := (Wo L W ξ t).ofReal_comp
      have hd2 := hd1.mul_const (𝓕 gc ξ)
      have hd3 := hd2.const_mul (𝐞 (inner ℝ ξ x) : ℂ)
      simpa only [Csm, sEq] using hd3
    ·
      simp only [Set.indicator_of_notMem hmem, smul_zero]
      exact hasDerivAt_const t (0 : ℂ))
  have j16 : Wv L W K gc m x = fun t => ∫ ξ : R2, 𝐞 (inner ℝ ξ x) • Wt L W K gc m t ξ :=
   funext fun t => rFi _ x
  have hvalF' : Ww L W K gc m x θ = ∫ ξ : R2, 𝐞 (inner ℝ ξ x) • Wu L W K gc m θ ξ :=
   rFi _ x
  rw [j16, hvalF']; exact j15.2
 have j17 : ∀ m, Continuous (fun p : R2 × ℝ => Wv L W K gc m p.1 p.2) := by
  intro m
  have j18 : (fun p : R2 × ℝ => Wv L W K gc m p.1 p.2) =
    fun p : R2 × ℝ => ∫ ξ : R2, 𝐞 (inner ℝ ξ p.1) • Wt L W K gc m p.2 ξ :=
   funext fun p => rFi _ p.1
  rw [j18]
  refine continuous_of_dominated
   (F := fun (p : R2 × ℝ) (ξ : R2) => 𝐞 (inner ℝ ξ p.1) • Wt L W K gc m p.2 ξ)
   (bound := fun ξ => (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) * M1)
   (fun p => by
    have j2 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cId.inner cC))).mul cC)
    have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ p.1) • Wt L W K gc m p.2 ξ) =
       fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I) * Wt L W K gc m p.2 ξ := by
      ext ξ; simp [Csm, sEq, rFc]
    rw [heq]; exact j2.aestronglyMeasurable.mul (hΦ_int m p.2).aestronglyMeasurable)
   (fun p => Ev fun ξ => by
    rw [Csm, sEq, norm_mul, cNc, one_mul]
    simp only [Wt]
    by_cases hmem : ξ ∈ Wq L K m
    ·
      rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa,
       aOp (show 0 < Wh L W p.2 ξ from rEp _)]
      have h1 : Wh L W p.2 ξ ≤ (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) := by
       have := j7 p.2 ξ
       have hnn : 0 ≤ 2 * π * L ^ 2 * ‖ξ‖ ^ 2 := by positivity
       nlinarith [rEp (-π * W ^ 2 * ‖ξ‖ ^ 2)]
      exact mul_le_mul h1 (j0 ξ) (nN _) (by positivity)
    · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
   j3
   (Ev fun ξ => by
    by_cases hmem : ξ ∈ Wq L K m
    ·
      simp only [Wt, Set.indicator_of_mem hmem, Csm, sEq, rFc]
      have j2 : Continuous (fun p : R2 × ℝ => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I)) :=
       cE.comp ((cR.comp
        (cC.mul (cC.inner cFs))).mul cC)
      have h0 : Continuous (fun p : R2 × ℝ => Qc (-p.2) ξ 0) := by
       have : (fun p : R2 × ℝ => Qc (-p.2) ξ 0) =
         fun p => Real.cos p.2 * ξ 0 + Real.sin p.2 * ξ 1 := by ext p; simp [Qd]
       rw [this]; exact ((rCc.comp cSn).mul cC).add
        ((rSc.comp cSn).mul cC)
      have h1 : Continuous (fun p : R2 × ℝ => Qc (-p.2) ξ 1) := by
       have : (fun p : R2 × ℝ => Qc (-p.2) ξ 1) =
         fun p => -(Real.sin p.2 * ξ 0) + Real.cos p.2 * ξ 1 := by ext p; simp [Qe]
       rw [this]; exact (((rSc.comp cSn).mul cC).neg).add
        ((rCc.comp cSn).mul cC)
      have hgh : Continuous (fun p : R2 × ℝ => (Wh L W p.2 ξ : ℂ)) :=
       cR.comp (rEc.comp (cC.mul
        (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2))))
      exact j2.mul (hgh.mul cC)
    · simp only [Wt, Set.indicator_of_notMem hmem, smul_zero]; exact cC)
 have j19 : ∀ m, Continuous (fun p : R2 × ℝ => Ww L W K gc m p.1 p.2) := by
  intro m
  have heqF' : (fun p : R2 × ℝ => Ww L W K gc m p.1 p.2) =
    fun p : R2 × ℝ => ∫ ξ : R2, 𝐞 (inner ℝ ξ p.1) • Wu L W K gc m p.2 ξ :=
   funext fun p => rFi _ p.1
  rw [heqF']
  refine continuous_of_dominated
   (F := fun (p : R2 × ℝ) (ξ : R2) => 𝐞 (inner ℝ ξ p.1) • Wu L W K gc m p.2 ξ)
   (bound := fun ξ => (2 * π * L ^ 2 * ‖ξ‖ ^ 2 + 1) * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) * M1)
   (fun p => by
    have j2 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cId.inner cC))).mul cC)
    have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ p.1) • Wu L W K gc m p.2 ξ) =
       fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I) * Wu L W K gc m p.2 ξ := by
      ext ξ; simp [Csm, sEq, rFc]
    rw [heq]; exact j2.aestronglyMeasurable.mul (hΦ'_int m p.2).aestronglyMeasurable)
   (fun p => Ev fun ξ => by
    rw [Csm, sEq, norm_mul, cNc, one_mul]
    simp only [Wu]
    by_cases hmem : ξ ∈ Wq L K m
    ·
      rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa]
      exact mul_le_mul (j9 p.2 ξ) (j0 ξ) (nN _) (by positivity)
    · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
   j3
   (Ev fun ξ => by
    by_cases hmem : ξ ∈ Wq L K m
    ·
      simp only [Wu, Set.indicator_of_mem hmem, Csm, sEq, rFc]
      have j2 : Continuous (fun p : R2 × ℝ => Complex.exp (↑(2 * π * inner ℝ ξ p.1) * I)) :=
       cE.comp ((cR.comp
        (cC.mul (cC.inner cFs))).mul cC)
      have h0 : Continuous (fun p : R2 × ℝ => Qc (-p.2) ξ 0) := by
       have : (fun p : R2 × ℝ => Qc (-p.2) ξ 0) =
         fun p => Real.cos p.2 * ξ 0 + Real.sin p.2 * ξ 1 := by ext p; simp [Qd]
       rw [this]; exact ((rCc.comp cSn).mul cC).add
        ((rSc.comp cSn).mul cC)
      have h1 : Continuous (fun p : R2 × ℝ => Qc (-p.2) ξ 1) := by
       have : (fun p : R2 × ℝ => Qc (-p.2) ξ 1) =
         fun p => -(Real.sin p.2 * ξ 0) + Real.cos p.2 * ξ 1 := by ext p; simp [Qe]
       rw [this]; exact (((rSc.comp cSn).mul cC).neg).add
        ((rCc.comp cSn).mul cC)
      have hgh : Continuous (fun p : R2 × ℝ => Wi L W p.2 ξ) :=
       (((cC.mul h0).mul h1).mul
        (rEc.comp (cC.mul
         (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2)))))
      exact j2.mul ((cR.comp hgh).mul cC)
    · simp only [Wu, Set.indicator_of_notMem hmem, smul_zero]; exact cC)
 exact ⟨j1, j9, hΦ_int, hΦ'_int, j12, j17, j19⟩
def Wy (K : ℕ) (m : Fin (K + 2)) : ℝ :=
 if m.val = 0 then 1 else if m.val ≤ K then ((2 : ℝ) ^ m.val)⁻¹ else ((2 : ℝ) ^ K)⁻¹
lemma Wz (K : ℕ) (m : Fin (K + 2)) : 0 < Wy K m := by
 simp only [Wy]; split_ifs <;> positivity
lemma WA (K : ℕ) (m : Fin (K + 2)) : Wy K m ≤ 2 * π := by
 simp only [Wy]
 have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
 split_ifs
 · exact hpi
 · exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans hpi
 · exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans hpi
lemma WB {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
  [TopologicalSpace γ] {f : α → β → γ} (hf : Continuous fun p : α × β => f p.1 p.2) (a : α) :
  Continuous (f a) := by
 convert hf.comp (cC.prodMk cId : Continuous fun b : β => (a, b)) using 1; rfl
set_option maxHeartbeats 600000 in
lemma WC {L W : ℝ} (hW : 0 < W) (hWL : W ≤ L) {K : ℕ}
  (hLW : L / W ≤ (2 : ℝ) ^ K) {gc : R2 → ℂ} (hgc_int : Integrable gc volume)
  (hgc_L2 : MemLp gc 2 volume) (m : Fin (K + 2)) :
  (∫⁻ x : R2, ENNReal.ofReal
   ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
    2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2))) ≤
  ENNReal.ofReal 1000 * ∫⁻ ξ in Wq L K m, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2) := by
 have j0 := Wr L K m
 have j1 := Wz K m
 obtain ⟨hFg_cont, hgh'_le, hΦ_int, hΦ'_int, _, hF_joint_cont, hF'_joint_cont⟩ :=
  Wx hW hWL K hgc_int
 have hF_cont_θ : ∀ x, Continuous (Wv L W K gc m x) :=
  WB (f := Wv L W K gc m) (hF_joint_cont m)
 have hF'_cont_θ : ∀ x, Continuous (Ww L W K gc m x) :=
  WB (f := Ww L W K gc m) (hF'_joint_cont m)
 have j2 : ∀ {f : R2 → ℂ},
   (eLpNorm f 2 volume) ^ (2 : ℝ) = ∫⁻ x : R2, ENNReal.ofReal (‖f x‖ ^ 2) := fun {f} => by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
   ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
   eRo]
  congr 1; ext x
  rw [eNn, ← oRc, cNn,
   oRr (nN _) (by norm_num), Real.rpow_two]
 have j3 : MemLp (𝓕 gc) 2 volume := by
  refine ⟨hFg_cont.aestronglyMeasurable, ?_⟩
  rw [Qu hgc_int hgc_L2]
  exact hgc_L2.eLpNorm_lt_top
 have j4 : ∀ θ,
   (∫⁻ x : R2, ENNReal.ofReal (‖Wv L W K gc m x θ‖ ^ 2)) =
    ∫⁻ ξ : R2, ENNReal.ofReal (‖Wt L W K gc m θ ξ‖ ^ 2) := fun θ => by
  have hL2_Φ : MemLp (Wt L W K gc m θ) 2 volume := by
   refine j3.norm.mono' (hΦ_int m θ).aestronglyMeasurable (Ev fun ξ => ?_)
   simp only [Wt]
   by_cases hmem : ξ ∈ Wq L K m
   ·
    rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa,
     aOp (show 0 < Wh L W θ ξ from rEp _)]
    have h1 : Wh L W θ ξ ≤ 1 := Real.exp_le_one_iff.mpr (by
     have : 0 ≤ (L * Qc (-θ) ξ 0) ^ 2 + (W * Qc (-θ) ξ 1) ^ 2 := by positivity
     nlinarith [Real.pi_pos])
    exact mul_le_of_le_one_left (nN _) h1
   · rw [Set.indicator_of_notMem hmem, norm_zero]; exact nN _
  have heq := Qt (hΦ_int m θ) hL2_Φ
  change (∫⁻ x : R2, ENNReal.ofReal (‖𝓕⁻ (Wt L W K gc m θ) x‖ ^ 2)) = _
  rw [← j2, heq, j2]
 have hplanch_F' : ∀ θ,
   (∫⁻ x : R2, ENNReal.ofReal (‖Ww L W K gc m x θ‖ ^ 2)) =
    ∫⁻ ξ : R2, ENNReal.ofReal (‖Wu L W K gc m θ ξ‖ ^ 2) := fun θ => by
  have hL2_Φ' : MemLp (Wu L W K gc m θ) 2 volume := by
   have j5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : R2, |Wi L W θ ξ| ≤ C := by
    refine ⟨2 * L ^ 2 / W ^ 2 + 1, by positivity, fun ξ => ?_⟩
    refine (hgh'_le θ ξ).trans ?_
    have h1 : 2 * π * L ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) ≤ 2 * L ^ 2 / W ^ 2 := by
     have h2 : 1 + π * W ^ 2 * ‖ξ‖ ^ 2 ≤ Real.exp (π * W ^ 2 * ‖ξ‖ ^ 2) := by
      linarith [Real.add_one_le_exp (π * W ^ 2 * ‖ξ‖ ^ 2)]
     have h3 := mR (by linarith : π * W ^ 2 * ‖ξ‖ ^ 2 ≤ Real.exp (π * W ^ 2 * ‖ξ‖ ^ 2))
      (rEp (-π * W ^ 2 * ‖ξ‖ ^ 2)).le
     rw [show -π * W ^ 2 * ‖ξ‖ ^ 2 = -(π * W ^ 2 * ‖ξ‖ ^ 2) by ring,
      ← rEa, add_neg_cancel, Real.exp_zero] at h3
     have h4 := mL h3 (by positivity : 0 ≤ 2 * L ^ 2 / W ^ 2)
     have hlhs : 2 * L ^ 2 / W ^ 2 * (π * W ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(π * W ^ 2 * ‖ξ‖ ^ 2))) =
       2 * π * L ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) := by
      field_simp [hW.ne']
     linarith
    have h2 : Real.exp (-π * W ^ 2 * ‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
     have : 0 ≤ π * W ^ 2 * ‖ξ‖ ^ 2 := by positivity
     linarith)
    have h3 : 0 ≤ 2 * L ^ 2 / W ^ 2 := by positivity
    rw [add_mul, one_mul]; linarith
   obtain ⟨C, hC, hCb⟩ := j5
   refine (j3.norm.const_mul C).mono' (hΦ'_int m θ).aestronglyMeasurable (Ev fun ξ => ?_)
   simp only [Wu]
   by_cases hmem : ξ ∈ Wq L K m
   ·
    rw [Set.indicator_of_mem hmem, norm_mul, cNr, rNa]
    exact mR (hCb ξ) (nN _)
   · rw [Set.indicator_of_notMem hmem, norm_zero]; exact mN hC (nN _)
  have heq := Qt (hΦ'_int m θ) hL2_Φ'
  change (∫⁻ x : R2, ENNReal.ofReal (‖𝓕⁻ (Wu L W K gc m θ) x‖ ^ 2)) = _
  rw [← j2, heq, j2]
 have j6 : ∀ {f : ℝ → ℝ}, Continuous f → (∀ θ, 0 ≤ f θ) →
   ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), f θ) =
    ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (f θ) := by
  intro f hf hfnn
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
   ← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Ev hfnn)]
 have j7 : ∀ x : R2,
   ENNReal.ofReal ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
    2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2)) =
   ENNReal.ofReal (2 / Wy K m) * (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖Wv L W K gc m x θ‖ ^ 2)) +
   ENNReal.ofReal (2 * Wy K m) * (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖Ww L W K gc m x θ‖ ^ 2)) := by
  intro x
  rw [eOa
   (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))
   (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _)),
   oRm (by positivity), oRm (by positivity),
   j6 (f := fun θ => ‖Wv L W K gc m x θ‖ ^ 2) (continuous_pow 2 |>.comp (hF_cont_θ x).norm)
    (fun _ => sN _),
   j6 (f := fun θ => ‖Ww L W K gc m x θ‖ ^ 2) (continuous_pow 2 |>.comp (hF'_cont_θ x).norm)
    (fun _ => sN _)]
 simp_rw [j7]
 have j8 : AEMeasurable (fun p : R2 × ℝ => ENNReal.ofReal (‖Wv L W K gc m p.1 p.2‖ ^ 2))
   (volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
  (eCc.comp (continuous_pow 2 |>.comp (hF_joint_cont m).norm)).measurable.aemeasurable
 have j9 : AEMeasurable (fun p : R2 × ℝ => ENNReal.ofReal (‖Ww L W K gc m p.1 p.2‖ ^ 2))
   (volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
  (eCc.comp (continuous_pow 2 |>.comp (hF'_joint_cont m).norm)).measurable.aemeasurable
 rw [lintegral_add_left' (j8.lintegral_prod_right'.const_mul _),
  lintegral_const_mul'' _ j8.lintegral_prod_right',
  lintegral_const_mul'' _ j9.lintegral_prod_right',
  lintegral_lintegral_swap (f := fun x θ => ENNReal.ofReal (‖Wv L W K gc m x θ‖ ^ 2)) j8,
  lintegral_lintegral_swap (f := fun x θ => ENNReal.ofReal (‖Ww L W K gc m x θ‖ ^ 2)) j9]
 simp_rw [j4, hplanch_F']
 have hmeasΦ1 : AEMeasurable (fun p : ℝ × R2 => ENNReal.ofReal (‖Wt L W K gc m p.1 p.2‖ ^ 2))
   ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume) := by
  have h0 : Continuous (fun p : ℝ × R2 => Qc (-p.1) p.2 0) := by
   have : (fun p : ℝ × R2 => Qc (-p.1) p.2 0) =
     fun p => Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1 := by ext p; simp [Qd]
   rw [this]
   exact ((rCc.comp cFs).mul ((PiLp.continuous_apply 2 _ 0).comp cSn)).add
    ((rSc.comp cFs).mul ((PiLp.continuous_apply 2 _ 1).comp cSn))
  have h1 : Continuous (fun p : ℝ × R2 => Qc (-p.1) p.2 1) := by
   have : (fun p : ℝ × R2 => Qc (-p.1) p.2 1) =
     fun p => -(Real.sin p.1 * p.2 0) + Real.cos p.1 * p.2 1 := by ext p; simp [Qe]
   rw [this]
   exact (((rSc.comp cFs).mul ((PiLp.continuous_apply 2 _ 0).comp cSn)).neg).add
    ((rCc.comp cFs).mul ((PiLp.continuous_apply 2 _ 1).comp cSn))
  have hc : Continuous (fun p : ℝ × R2 => (Wh L W p.1 p.2 : ℂ) * 𝓕 gc p.2) :=
   (cR.comp (rEc.comp (cC.mul
    (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2))))).mul
    (hFg_cont.comp cSn)
  have heq : (fun p : ℝ × R2 => ENNReal.ofReal (‖Wt L W K gc m p.1 p.2‖ ^ 2)) =
    (Set.univ ×ˢ Wq L K m).indicator (fun p : ℝ × R2 =>
     ENNReal.ofReal (‖(Wh L W p.1 p.2 : ℂ) * 𝓕 gc p.2‖ ^ 2)) := by
   ext ⟨θ, ξ⟩; by_cases hmem : ξ ∈ Wq L K m <;> simp [Wt, hmem]
  rw [heq]
  exact ((eCc.comp (hc.norm.pow 2)).measurable.indicator
   (MeasurableSet.univ.prod j0)).aemeasurable
 have hmeasΦ2 : AEMeasurable (fun p : ℝ × R2 => ENNReal.ofReal (‖Wu L W K gc m p.1 p.2‖ ^ 2))
   ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume) := by
  have h0 : Continuous (fun p : ℝ × R2 => Qc (-p.1) p.2 0) := by
   have : (fun p : ℝ × R2 => Qc (-p.1) p.2 0) =
     fun p => Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1 := by ext p; simp [Qd]
   rw [this]
   exact ((rCc.comp cFs).mul ((PiLp.continuous_apply 2 _ 0).comp cSn)).add
    ((rSc.comp cFs).mul ((PiLp.continuous_apply 2 _ 1).comp cSn))
  have h1 : Continuous (fun p : ℝ × R2 => Qc (-p.1) p.2 1) := by
   have : (fun p : ℝ × R2 => Qc (-p.1) p.2 1) =
     fun p => -(Real.sin p.1 * p.2 0) + Real.cos p.1 * p.2 1 := by ext p; simp [Qe]
   rw [this]
   exact (((rSc.comp cFs).mul ((PiLp.continuous_apply 2 _ 0).comp cSn)).neg).add
    ((rCc.comp cFs).mul ((PiLp.continuous_apply 2 _ 1).comp cSn))
  have hc : Continuous (fun p : ℝ × R2 => (Wi L W p.1 p.2 : ℂ) * 𝓕 gc p.2) :=
   (cR.comp (((cC.mul h0).mul h1).mul
    (rEc.comp (cC.mul
     (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2)))))).mul
    (hFg_cont.comp cSn)
  have heq : (fun p : ℝ × R2 => ENNReal.ofReal (‖Wu L W K gc m p.1 p.2‖ ^ 2)) =
    (Set.univ ×ˢ Wq L K m).indicator (fun p : ℝ × R2 =>
     ENNReal.ofReal (‖(Wi L W p.1 p.2 : ℂ) * 𝓕 gc p.2‖ ^ 2)) := by
   ext ⟨θ, ξ⟩; by_cases hmem : ξ ∈ Wq L K m <;> simp [Wu, hmem]
  rw [heq]
  exact ((eCc.comp (hc.norm.pow 2)).measurable.indicator
   (MeasurableSet.univ.prod j0)).aemeasurable
 have j10 : Measurable (fun ξ : R2 =>
   (Wq L K m).indicator (fun ξ => ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) ξ) :=
  (eCc.comp (hFg_cont.norm.pow 2)).measurable.indicator j0
 rw [lintegral_lintegral_swap (f := fun θ ξ => ENNReal.ofReal (‖Wt L W K gc m θ ξ‖ ^ 2)) hmeasΦ1,
  lintegral_lintegral_swap (f := fun θ ξ => ENNReal.ofReal (‖Wu L W K gc m θ ξ‖ ^ 2)) hmeasΦ2,
  ← lintegral_const_mul'' _ hmeasΦ1.lintegral_prod_left',
  ← lintegral_const_mul'' _ hmeasΦ2.lintegral_prod_left',
  ← lintegral_add_left' (hmeasΦ1.lintegral_prod_left'.const_mul _),
  ← lintegral_indicator j0, ← lintegral_const_mul _ j10]
 refine lintegral_mono fun ξ => ?_
 by_cases hmem : ξ ∈ Wq L K m
 ·
  rw [Set.indicator_of_mem hmem]
  have j11 : ∀ θ, ENNReal.ofReal (‖Wt L W K gc m θ ξ‖ ^ 2) =
    ENNReal.ofReal ((Wh L W θ ξ) ^ 2) * ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2) := fun θ => by
   simp only [Wt, Set.indicator_of_mem hmem, norm_mul, cNr, rNa,
    mul_pow, sq_abs, oRm (sN _)]
  have j12 : ∀ θ, ENNReal.ofReal (‖Wu L W K gc m θ ξ‖ ^ 2) =
    ENNReal.ofReal ((Wi L W θ ξ) ^ 2) * ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2) := fun θ => by
   simp only [Wu, Set.indicator_of_mem hmem, norm_mul, cNr, rNa,
    mul_pow, sq_abs, oRm (sN _)]
  have hc1 : Continuous (fun θ : ℝ => (Wh L W θ ξ) ^ 2) :=
   continuous_pow 2 |>.comp
    (continuous_iff_continuousAt.mpr fun t => (Wo L W ξ t).continuousAt)
  have hc2 : Continuous (fun θ : ℝ => (Wi L W θ ξ) ^ 2) := by
   have h0 : Continuous (fun θ : ℝ => Qc (-θ) ξ 0) := by
    have : (fun θ : ℝ => Qc (-θ) ξ 0) = fun θ => Real.cos θ * ξ 0 + Real.sin θ * ξ 1 := by
     ext θ; simp [Qd]
    rw [this]; exact (rCc.mul cC).add
     (rSc.mul cC)
   have h1 : Continuous (fun θ : ℝ => Qc (-θ) ξ 1) := by
    have : (fun θ : ℝ => Qc (-θ) ξ 1) = fun θ => -(Real.sin θ * ξ 0) + Real.cos θ * ξ 1 := by
     ext θ; simp [Qe]
    rw [this]; exact ((rSc.mul cC).neg).add
     (rCc.mul cC)
   exact continuous_pow 2 |>.comp ((((cC.mul h0).mul h1).mul
    (rEc.comp (cC.mul
     (((cC.mul h0).pow 2).add ((cC.mul h1).pow 2))))))
  have hm1 : Measurable (fun θ : ℝ => ENNReal.ofReal ((Wh L W θ ξ) ^ 2)) :=
   (eCc.comp hc1).measurable
  have hm2 : Measurable (fun θ : ℝ => ENNReal.ofReal ((Wi L W θ ξ) ^ 2)) :=
   (eCc.comp hc2).measurable
  simp_rw [j11, j12]
  rw [lintegral_mul_const _ hm1, lintegral_mul_const _ hm2,
   ← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul' ?_ le_rfl
  rw [← j6 hc1 (fun _ => sN _), ← j6 hc2 (fun _ => sN _),
   ← oRm (by positivity), ← oRm (by positivity),
   ← eOa
    (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))
    (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))]
  exact oRl (Wp hW hWL hLW m ξ (by
   simp only [Wq] at hmem; split_ifs at hmem ⊢ <;> exact hmem))
 · simp [Wt, Wu, Set.indicator_of_notMem hmem]
set_option maxHeartbeats 600000 in
lemma WD {L W : ℝ} (hW : 0 < W) (hWL : W ≤ L) {K : ℕ}
  (hLW : L / W ≤ (2 : ℝ) ^ K) {Θ : Finset ℝ} (hΘ : Θ.Nonempty)
  {g : R2 → ℝ} (hg_int : Integrable g volume) (hg_L2 : MemLp g 2 volume) :
  (∫⁻ x : R2, ENNReal.ofReal
   ((Θ.sup' hΘ (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|)) ^ 2)) ≤
  ENNReal.ofReal (1000 * ((K : ℝ) + 2)) *
   ∫⁻ x : R2, ENNReal.ofReal ((g x) ^ 2) := by
 have hL : 0 < L := lt_of_lt_of_le hW hWL
 let gc : R2 → ℂ := fun x => (g x : ℂ)
 have j0 : Integrable gc volume := hg_int.ofReal
 have j1 : MemLp gc 2 volume :=
  hg_L2.norm.mono' j0.aestronglyMeasurable (Ev fun x => by simp [gc, rNa])
 have j2 : ∀ m : Fin (K + 2), MeasurableSet (Wq L K m) := Wr L K
 have j3 : ∀ ξ : R2, ∃! m : Fin (K + 2), ξ ∈ Wq L K m := Ws hL K
 obtain ⟨hFg_cont, _, hΦ_int, _, hF_deriv, hF_joint_cont, hF'_joint_cont⟩ :=
  Wx hW hWL K j0
 have j4 : ∀ x θ, ((∫ y : R2, Wg L W θ y * g (x - y) : ℝ) : ℂ) =
   ∑ m : Fin (K + 2), Wv L W K gc m x θ := by
  intro x θ
  have h1 : ((∫ y : R2, Wg L W θ y * g (x - y) : ℝ) : ℂ) =
    ∫ y : R2, (Wg L W θ y : ℂ) * gc (x - y) := by
   have j5 : Integrable (fun y : R2 => Wg L W θ y * g (x - y)) volume := by
    have j6 : Integrable (fun y : R2 => g (x - y)) volume :=
     ((volume : Measure R2).measurePreserving_sub_left x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 hg_int
    refine (j6.norm.const_mul (L * W)⁻¹).mono' ?_ (Ev fun y => ?_)
    ·
     have hc : Continuous (fun y : R2 => Wg L W θ y) :=
      cC.mul (rEc.comp (cC.mul
       (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp (Qc (-θ)).continuous)).pow 2).add
        ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp (Qc (-θ)).continuous)).pow 2))))
     exact hc.aestronglyMeasurable.mul j6.aestronglyMeasurable
    ·
     rw [rNa, abs_mul, aOn (Wj hL hW θ y)]
     have hle : Wg L W θ y ≤ (L * W)⁻¹ := by
      unfold Wg
      have he1 : Real.exp (-π * ((L⁻¹ * Qc (-θ) y 0) ^ 2 + (W⁻¹ * Qc (-θ) y 1) ^ 2)) ≤ 1 :=
       Real.exp_le_one_iff.mpr (by
         have : 0 ≤ (L⁻¹ * Qc (-θ) y 0) ^ 2 + (W⁻¹ * Qc (-θ) y 1) ^ 2 := by positivity
         nlinarith [Real.pi_pos])
      exact mul_le_of_le_one_right (by positivity) he1
     exact mR hle (aN _)
   simpa [gc, Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm j5).symm
  rw [h1, Wn hL hW θ j0 x, rFi]
  have hpt : ∀ ξ : R2,
    (Wh L W θ ξ : ℂ) * 𝓕 gc ξ = ∑ m : Fin (K + 2), Wt L W K gc m θ ξ := by
   intro ξ
   obtain ⟨m0, hm0, huniq⟩ := j3 ξ
   rw [Finset.sum_eq_single m0]
   · simp [Wt, Set.indicator_of_mem hm0]
   ·
    intro m _ hne
    have j7 : ξ ∉ Wq L K m := fun hm => hne (huniq m hm)
    simp [Wt, Set.indicator_of_notMem j7]
   · intro j7; exact absurd (Finset.mem_univ m0) j7
  simp_rw [hpt, Finset.smul_sum]
  have j8 : ∀ m : Fin (K + 2),
    Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wt L W K gc m θ ξ) volume := fun m => by
   refine (hΦ_int m θ).norm.mono' ?_ (Ev fun ξ => ?_)
   ·
    have j9 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • Wt L W K gc m θ ξ) =
      fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * Wt L W K gc m θ ξ := by
     ext ξ; simp [Csm, sEq, rFc]
    rw [heq]; exact j9.aestronglyMeasurable.mul (hΦ_int m θ).aestronglyMeasurable
   · rw [Csm, sEq, norm_mul, cNc, one_mul]
  rw [integral_finsetSum _ fun m _ => j8 m]
  simp only [Wv, rFi]
 have hF_cont_θ : ∀ m x, Continuous (Wv L W K gc m x) := fun m =>
  WB (f := Wv L W K gc m) (hF_joint_cont m)
 have hF'_cont_θ : ∀ m x, Continuous (Ww L W K gc m x) := fun m =>
  WB (f := Ww L W K gc m) (hF'_joint_cont m)
 have j10 : ∀ θ ξ, Qc (-(θ + 2 * π)) ξ = Qc (-θ) ξ := fun θ ξ => by
  ext i; fin_cases i
  ·
   change Qc (-(θ + 2 * π)) ξ 0 = Qc (-θ) ξ 0
   rw [Qd, Qd, Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
  ·
   change Qc (-(θ + 2 * π)) ξ 1 = Qc (-θ) ξ 1
   rw [Qe, Qe, Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
 have j11 : ∀ m x, Function.Periodic (Wv L W K gc m x) (2 * π) := by
  intro m x θ
  have j12 : Wt L W K gc m (θ + 2 * π) = Wt L W K gc m θ := by
   ext ξ; simp only [Wt, Wh, j10]
  simp only [Wv, j12]
 have hper_F' : ∀ m x, Function.Periodic (Ww L W K gc m x) (2 * π) := by
  intro m x θ
  have j12 : Wu L W K gc m (θ + 2 * π) = Wu L W K gc m θ := by
   ext ξ; simp only [Wu, Wi, Wh, j10]
  simp only [Ww, j12]
 have j13 : ∀ x : R2,
   (Θ.sup' hΘ (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|)) ^ 2 ≤
    ((K : ℝ) + 2) * ∑ m : Fin (K + 2),
     ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
      2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2)) := by
  intro x
  obtain ⟨θ₀, _, hθ₀_eq⟩ := Finset.exists_mem_eq_sup' hΘ
   (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|)
  rw [hθ₀_eq]
  have j14 : |∫ y : R2, Wg L W θ₀ y * g (x - y)| =
    ‖∑ m : Fin (K + 2), Wv L W K gc m x θ₀‖ := by
   rw [← j4 x θ₀, cNr, rNa]
  rw [j14]
  have j15 : ‖∑ m : Fin (K + 2), Wv L W K gc m x θ₀‖ ≤
    ∑ m : Fin (K + 2), ‖Wv L W K gc m x θ₀‖ := norm_sum_le _ _
  have hcs : (∑ m : Fin (K + 2), ‖Wv L W K gc m x θ₀‖) ^ 2 ≤
    ((K : ℝ) + 2) * ∑ m : Fin (K + 2), ‖Wv L W K gc m x θ₀‖ ^ 2 := by
   have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (K + 2))))
    (f := fun m => ‖Wv L W K gc m x θ₀‖)
   simpa [Nat.cast_add] using this
  have hsq : ‖∑ m : Fin (K + 2), Wv L W K gc m x θ₀‖ ^ 2 ≤
    ((K : ℝ) + 2) * ∑ m : Fin (K + 2), ‖Wv L W K gc m x θ₀‖ ^ 2 :=
   (pow_le_pow_left₀ (nN _) j15 2).trans hcs
  refine hsq.trans (mL (Finset.sum_le_sum fun m _ => ?_) (by positivity))
  exact We (F := Wv L W K gc m x) (F' := Ww L W K gc m x)
   (Wz K m) (WA K m) (hF_deriv m x) (hF'_cont_θ m x) (j11 m x) (hper_F' m x) θ₀
 have j16 : ∀ {f : ℝ → ℝ}, Continuous f → (∀ θ, 0 ≤ f θ) →
   ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), f θ) =
    ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (f θ) := by
  intro f hf hfnn
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
   ← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Ev hfnn)]
 have j17 : (∑ m : Fin (K + 2), ∫⁻ ξ in Wq L K m, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) =
   ∫⁻ ξ : R2, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2) := by
  have h1 : ∀ m, (∫⁻ ξ in Wq L K m, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) =
    ∫⁻ ξ : R2, (Wq L K m).indicator (fun ξ => ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) ξ :=
   fun m => (lintegral_indicator (j2 m) _).symm
  simp_rw [h1]
  have j18 : ∀ m, Measurable (fun ξ : R2 =>
    (Wq L K m).indicator (fun ξ => ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) ξ) := fun m =>
   (eCc.comp (hFg_cont.norm.pow 2)).measurable.indicator (j2 m)
  rw [← lintegral_finset_sum _ fun m _ => j18 m]
  congr 1; ext ξ
  obtain ⟨m0, hm0, huniq⟩ := j3 ξ
  rw [Finset.sum_eq_single m0]
  · exact Set.indicator_of_mem hm0 _
  · intro m _ hne; exact Set.indicator_of_notMem (fun hm => hne (huniq m hm)) _
  · intro j7; exact absurd (Finset.mem_univ m0) j7
 have j19 : (∫⁻ ξ : R2, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) =
   ∫⁻ x : R2, ENNReal.ofReal ((g x) ^ 2) := by
  have heq := Qu j0 j1
  have j20 : ∀ {f : R2 → ℂ},
    (eLpNorm f 2 volume) ^ (2 : ℝ) = ∫⁻ x : R2, ENNReal.ofReal (‖f x‖ ^ 2) := by
   intro f
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   congr 1; ext x
   rw [eNn, ← oRc, cNn,
    oRr (nN _) (by norm_num), Real.rpow_two]
  rw [← j20, heq, j20]
  congr 1; ext x; simp [gc, sq_abs]
 calc
  (∫⁻ x : R2, ENNReal.ofReal
     ((Θ.sup' hΘ (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|)) ^ 2))
   ≤ ∫⁻ x : R2, ENNReal.ofReal (((K : ℝ) + 2) * ∑ m : Fin (K + 2),
     ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
      2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2))) :=
    lintegral_mono fun x => oRl (j13 x)
  _ = ENNReal.ofReal ((K : ℝ) + 2) * ∑ m : Fin (K + 2),
     ∫⁻ x : R2, ENNReal.ofReal
      ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
       2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2)) := by
    have j21 : ∀ x : R2,
      ENNReal.ofReal (((K : ℝ) + 2) * ∑ m : Fin (K + 2),
       ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
         2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2))) =
      ENNReal.ofReal ((K : ℝ) + 2) * ∑ m : Fin (K + 2), ENNReal.ofReal
       ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
         2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2)) := fun x => by
     rw [oRm (by positivity), eOs fun m _ =>
      add_nonneg (mN (div_nonneg (by norm_num) (Wz K m).le)
       (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))
       (mN (mN (by norm_num) (Wz K m).le)
         (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))]
    simp_rw [j21]
    have j22 : ∀ m : Fin (K + 2), AEMeasurable (fun x : R2 => ENNReal.ofReal
      ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
       2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2))) volume := by
     intro m
     have j23 := Wz K m
     have j24 : AEMeasurable (fun p : R2 × ℝ => ENNReal.ofReal (‖Wv L W K gc m p.1 p.2‖ ^ 2))
       (volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
      (eCc.comp (continuous_pow 2 |>.comp (hF_joint_cont m).norm)).measurable.aemeasurable
     have j25 : AEMeasurable (fun p : R2 × ℝ => ENNReal.ofReal (‖Ww L W K gc m p.1 p.2‖ ^ 2))
       (volume.prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
      (eCc.comp (continuous_pow 2 |>.comp (hF'_joint_cont m).norm)).measurable.aemeasurable
     have heq : (fun x : R2 => ENNReal.ofReal
       ((2 / Wy K m) * (∫ θ in (0 : ℝ)..(2 * π), ‖Wv L W K gc m x θ‖ ^ 2) +
         2 * Wy K m * (∫ θ in (0 : ℝ)..(2 * π), ‖Ww L W K gc m x θ‖ ^ 2))) =
       fun x : R2 =>
         ENNReal.ofReal (2 / Wy K m) *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖Wv L W K gc m x θ‖ ^ 2)) +
         ENNReal.ofReal (2 * Wy K m) *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖Ww L W K gc m x θ‖ ^ 2)) := by
      ext x
      rw [eOa
       (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _))
       (mN (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sN _)),
       oRm (by positivity), oRm (by positivity),
       j16 (f := fun θ => ‖Wv L W K gc m x θ‖ ^ 2) (continuous_pow 2 |>.comp (hF_cont_θ m x).norm)
         (fun _ => sN _),
       j16 (f := fun θ => ‖Ww L W K gc m x θ‖ ^ 2) (continuous_pow 2 |>.comp (hF'_cont_θ m x).norm)
         (fun _ => sN _)]
     rw [heq]
     exact (j24.lintegral_prod_right'.const_mul _).add (j25.lintegral_prod_right'.const_mul _)
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun m _ => j22 m),
     lintegral_finset_sum' _ fun m _ => j22 m]
  _ ≤ ENNReal.ofReal ((K : ℝ) + 2) * ∑ m : Fin (K + 2),
     (ENNReal.ofReal 1000 * ∫⁻ ξ in Wq L K m, ENNReal.ofReal (‖𝓕 gc ξ‖ ^ 2)) := by
    gcongr with m _
    exact WC hW hWL hLW j0 j1 m
  _ = ENNReal.ofReal (1000 * ((K : ℝ) + 2)) * ∫⁻ x : R2, ENNReal.ofReal ((g x) ^ 2) := by
    rw [← Finset.mul_sum, j17, j19, ← mul_assoc, ← oRm (by positivity),
     mul_comm ((K : ℝ) + 2) 1000]
lemma WE {L W : ℝ} (hL : 0 < L) (hW : 0 < W) {K : ℕ}
  (hLW : max L W / min L W ≤ (2 : ℝ) ^ K) {Θ : Finset ℝ} (hΘ : Θ.Nonempty)
  {g : R2 → ℝ} (hg_int : Integrable g volume) (hg_L2 : MemLp g 2 volume) :
  (∫⁻ x : R2, ENNReal.ofReal
   ((Θ.sup' hΘ (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|)) ^ 2)) ≤
  ENNReal.ofReal (1000 * ((K : ℝ) + 2)) *
   ∫⁻ x : R2, ENNReal.ofReal ((g x) ^ 2) := by
 rcases le_total W L with hWL | hLW'
 ·
  rw [max_eq_left hWL, min_eq_right hWL] at hLW
  exact WD hW hWL hLW hΘ hg_int hg_L2
 ·
  rw [max_eq_right hLW', min_eq_left hLW'] at hLW
  let Θ' : Finset ℝ := Θ.image (fun θ => θ + π / 2)
  have hΘ' : Θ'.Nonempty := hΘ.image _
  have j0 := WD hL hLW' hLW hΘ' hg_int hg_L2
  have j1 : ∀ x : R2,
    Θ.sup' hΘ (fun θ => |∫ y : R2, Wg L W θ y * g (x - y)|) =
    Θ'.sup' hΘ' (fun θ => |∫ y : R2, Wg W L θ y * g (x - y)|) := by
   intro x
   simp only [Θ', Finset.sup'_image, Function.comp_def]
   congr 1; ext θ; simp_rw [Wk L W θ]
  simpa only [j1] using j0
lemma WF (u : ℝ) :
  ENNReal.ofReal ((1 + u ^ 2)⁻¹) ≤
   ENNReal.ofReal (4 * Real.exp π) *
    ∑' a : ℕ, ENNReal.ofReal
     ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2))) := by
 have j0 : ∃ a : ℕ, (1 + u ^ 2)⁻¹ ≤
   4 * Real.exp π *
    ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2))) := by
  by_cases hu : |u| ≤ 1
  ·
   refine ⟨0, ?_⟩
   simp only [pow_zero, inv_one, one_mul]
   have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [aN u]
   have he : Real.exp (-π) ≤ Real.exp (-π * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
   have h1 : 1 ≤ Real.exp π * Real.exp (-π * u ^ 2) := by
    have := mL he (rEp π).le
    rwa [← rEa, add_neg_cancel, Real.exp_zero] at this
   have h2 : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sN u])
   linarith
  ·
   push Not at hu
   have hex : ∃ n : ℕ, |u| ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt |u|
    refine ⟨n, hn.le.trans ?_⟩
    have j1 : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast j1
   classical
   set a : ℕ := Nat.find hex
   have j2 : |u| ≤ (2 : ℝ) ^ a := Nat.find_spec hex
   have j3 : 1 ≤ a := by
    by_contra hc
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at j2; linarith
   have j4 : (2 : ℝ) ^ (a - 1) < |u| := by
    by_contra hc
    push Not at hc
    have hle := Nat.find_min' hex hc
    omega
   refine ⟨a, ?_⟩
   have j5 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
   have j6 : ((2 : ℝ) ^ a)⁻¹ * |u| ≤ 1 := by
    rw [inv_mul_le_iff₀ j5]; linarith
   have j7 : (((2 : ℝ) ^ a)⁻¹ * u) ^ 2 ≤ 1 := by
    have : |((2 : ℝ) ^ a)⁻¹ * u| ≤ 1 := by
     rw [abs_mul, aOp (inv_pos.mpr j5)]; exact j6
    rw [← sq_abs]; nlinarith [aN (((2 : ℝ) ^ a)⁻¹ * u)]
   have he : Real.exp (-π) ≤ Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
   have j8 : 1 ≤ Real.exp π * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2) := by
    have := mL he (rEp π).le
    rwa [← rEa, add_neg_cancel, Real.exp_zero] at this
   have j9 : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
    have h1 : a = (a - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring
   have j10 : ((2 : ℝ) ^ a) ^ 2 / 4 ≤ 1 + u ^ 2 := by
    have j11 : ((2 : ℝ) ^ (a - 1)) ^ 2 ≤ u ^ 2 := by
     rw [← sq_abs u]
     exact pow_le_pow_left₀ (by positivity) j4.le 2
    nlinarith [j9]
   have j12 : (1 + u ^ 2)⁻¹ ≤ 4 * (((2 : ℝ) ^ a) ^ 2)⁻¹ := by
    have j13 : (0 : ℝ) < ((2 : ℝ) ^ a) ^ 2 / 4 := by positivity
    have := inv_anti₀ j13 j10
    rw [inv_div] at this
    exact this.trans (lEq (by ring))
   have hrw : 4 * (((2 : ℝ) ^ a) ^ 2)⁻¹ = 4 * ((2 : ℝ)⁻¹ ^ a * ((2 : ℝ) ^ a)⁻¹) := by
    rw [inv_pow, sq, mul_inv]
   rw [hrw] at j12
   calc
    (1 + u ^ 2)⁻¹ ≤ 4 * ((2 : ℝ)⁻¹ ^ a * ((2 : ℝ) ^ a)⁻¹) * 1 := by linarith
    _ ≤ 4 * ((2 : ℝ)⁻¹ ^ a * ((2 : ℝ) ^ a)⁻¹) *
      (Real.exp π * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2)) :=
      mL j8 (by positivity)
    _ = 4 * Real.exp π *
      ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2))) := by
      ring
 obtain ⟨a, ha⟩ := j0
 calc
  ENNReal.ofReal ((1 + u ^ 2)⁻¹)
   ≤ ENNReal.ofReal (4 * Real.exp π *
     ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2)))) :=
    oRl ha
  _ = ENNReal.ofReal (4 * Real.exp π) *
     ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * u) ^ 2))) :=
    oRm (by positivity)
  _ ≤ ENNReal.ofReal (4 * Real.exp π) *
     ∑' n : ℕ, ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ n * (((2 : ℝ) ^ n)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ n)⁻¹ * u) ^ 2))) := by
    gcongr; exact ENNReal.le_tsum a
lemma WG {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (θ : ℝ) (p : R2) :
  ENNReal.ofReal ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) p 0) ^ 2)⁻¹ *
    (1 + (W⁻¹ * Qc (-θ) p 1) ^ 2)⁻¹) ≤
   ENNReal.ofReal (16 * Real.exp (2 * π)) *
    ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) *
     ENNReal.ofReal (Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ p) := by
 have h1 := WF (L⁻¹ * Qc (-θ) p 0)
 have h2 := WF (W⁻¹ * Qc (-θ) p 1)
 have j0 : ENNReal.ofReal ((1 + (L⁻¹ * Qc (-θ) p 0) ^ 2)⁻¹) *
   ENNReal.ofReal ((1 + (W⁻¹ * Qc (-θ) p 1) ^ 2)⁻¹) ≤
   (ENNReal.ofReal (4 * Real.exp π) *
    ∑' a : ℕ, ENNReal.ofReal
     ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * (L⁻¹ * Qc (-θ) p 0)) ^ 2)))) *
   (ENNReal.ofReal (4 * Real.exp π) *
    ∑' b : ℕ, ENNReal.ofReal
     ((2 : ℝ)⁻¹ ^ b * (((2 : ℝ) ^ b)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ b)⁻¹ * (W⁻¹ * Qc (-θ) p 1)) ^ 2)))) :=
  mul_le_mul' h1 h2
 have j1 : ENNReal.ofReal ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) p 0) ^ 2)⁻¹ *
   (1 + (W⁻¹ * Qc (-θ) p 1) ^ 2)⁻¹) =
   ENNReal.ofReal (L * W)⁻¹ *
    (ENNReal.ofReal ((1 + (L⁻¹ * Qc (-θ) p 0) ^ 2)⁻¹) *
     ENNReal.ofReal ((1 + (W⁻¹ * Qc (-θ) p 1) ^ 2)⁻¹)) := by
  rw [oRm (by positivity), oRm (by positivity), mul_assoc]
 rw [j1]
 refine (mul_le_mul' le_rfl j0).trans (lEq ?_)
 have hC : ENNReal.ofReal (4 * Real.exp π) * ENNReal.ofReal (4 * Real.exp π) =
   ENNReal.ofReal (16 * Real.exp (2 * π)) := by
  rw [← oRm (by positivity)]
  congr 1
  rw [show 2 * π = π + π by ring, rEa]; ring
 set S1 : ℝ≥0∞ := ∑' a : ℕ, ENNReal.ofReal
  ((2 : ℝ)⁻¹ ^ a * (((2 : ℝ) ^ a)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ a)⁻¹ * (L⁻¹ * Qc (-θ) p 0)) ^ 2)))
 set S2 : ℝ≥0∞ := ∑' b : ℕ, ENNReal.ofReal
  ((2 : ℝ)⁻¹ ^ b * (((2 : ℝ) ^ b)⁻¹ * Real.exp (-π * (((2 : ℝ) ^ b)⁻¹ * (W⁻¹ * Qc (-θ) p 1)) ^ 2)))
 rw [show ENNReal.ofReal (L * W)⁻¹ * ((ENNReal.ofReal (4 * Real.exp π) * S1) *
   (ENNReal.ofReal (4 * Real.exp π) * S2)) =
   (ENNReal.ofReal (4 * Real.exp π) * ENNReal.ofReal (4 * Real.exp π)) *
    (ENNReal.ofReal (L * W)⁻¹ * (S1 * S2)) by ring, hC]
 congr 1
 simp only [S1, S2]
 rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
 congr 1; ext a
 rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
 congr 1; ext b
 rw [← oRm (by positivity), ← oRm (by positivity),
  ← oRm (by positivity)]
 congr 1
 unfold Wg
 rw [show -π * ((((2 : ℝ) ^ a * L)⁻¹ * Qc (-θ) p 0) ^ 2 + (((2 : ℝ) ^ b * W)⁻¹ * Qc (-θ) p 1) ^ 2) =
   -π * (((2 : ℝ) ^ a)⁻¹ * (L⁻¹ * Qc (-θ) p 0)) ^ 2 +
   -π * (((2 : ℝ) ^ b)⁻¹ * (W⁻¹ * Qc (-θ) p 1)) ^ 2 by
   rw [mul_inv, mul_inv]; ring,
  rEa]
 have j2 : ((2 : ℝ) ^ a * L * ((2 : ℝ) ^ b * W))⁻¹ =
   (L * W)⁻¹ * ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ b)⁻¹ := by
  rw [mul_inv, mul_inv, mul_inv]; ring
 rw [j2]; ring
lemma WH {α β : Type*} [TopologicalSpace α] {s : Finset β} (hs : s.Nonempty)
  {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
  Continuous (fun x => s.sup' hs (fun b => f b x)) := by
 classical
 induction s using Finset.induction_on with
 | empty => exact absurd hs Finset.not_nonempty_empty
 | @insert b t hnot ih =>
  by_cases ht : t.Nonempty
  ·
   have heq : (fun x => (insert b t).sup' (Finset.insert_nonempty b t) (fun c => f c x)) =
     fun x => max (f b x) (t.sup' ht (fun c => f c x)) := by
    ext x; exact Finset.sup'_insert ht (fun c => f c x)
   rw [heq]
   exact (hf b (Finset.mem_insert_self b t)).max
    (ih ht fun c hc => hf c (Finset.mem_insert_of_mem hc))
  ·
   rw [Finset.not_nonempty_iff_eq_empty] at ht
   subst ht
   simpa using hf b (Finset.mem_singleton_self b)
set_option maxHeartbeats 800000 in
lemma WI {L W : ℝ} (hW : 0 < W) (hWL : W ≤ L) {K : ℕ}
  (hLW : L / W ≤ (2 : ℝ) ^ K) {Θ : Finset ℝ} (hΘ : Θ.Nonempty)
  {h : R2 → ℝ} (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h volume)
  (hh_L2 : MemLp h 2 volume) :
  eLpNorm (fun x : R2 =>
    Θ.sup' hΘ (fun θ => ∫ y : R2,
     ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) y 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ) y 1) ^ 2)⁻¹) * h (x - y))) 2 volume ≤
   ENNReal.ofReal (16 * Real.exp (2 * π) * 64 * √(1000 * ((K : ℝ) + 2))) *
    eLpNorm h 2 volume := by
 have hL : 0 < L := lt_of_lt_of_le hW hWL
 let M : ℕ → ℕ → R2 → ℝ := fun a b x =>
  Θ.sup' hΘ (fun θ => ∫ y : R2, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y))
 have j0 : ∀ a b x, 0 ≤ M a b x := by
  intro a b x
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  exact lTr (iNn fun y =>
   mN (Wj (by positivity) (by positivity) θ₀ y) (hh_nn _))
   (Finset.le_sup' (f := fun θ => ∫ y, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y)) hθ₀)
 have j1 : ∀ x : R2,
   ‖Θ.sup' hΘ (fun θ => ∫ y : R2,
     ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) y 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ) y 1) ^ 2)⁻¹) * h (x - y))‖ₑ ≤
   ENNReal.ofReal (16 * Real.exp (2 * π)) *
    ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) *
     ‖M a b x‖ₑ := by
  intro x
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := Finset.exists_mem_eq_sup' hΘ
   (fun θ => ∫ y : R2,
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) y 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) y 1) ^ 2)⁻¹) * h (x - y))
  rw [hθ₀_eq]
  have j2 : 0 ≤ ∫ y : R2,
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹) * h (x - y) :=
   iNn fun y => mN (by positivity) (hh_nn _)
  rw [rEn j2]
  have j3 : Integrable (fun y : R2 => h (x - y)) volume :=
   ((volume : Measure R2).measurePreserving_sub_left x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 hh_int
  have j4 : Integrable (fun y : R2 =>
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹) * h (x - y)) volume := by
   refine (j3.norm.const_mul (L * W)⁻¹).mono' ?_ (Ev fun y => ?_)
   ·
    have hc : Continuous (fun y : R2 =>
       (L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ *
         (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹) := by
     have h0 : Continuous (fun y : R2 => Qc (-θ₀) y 0) :=
       (PiLp.continuous_apply 2 _ 0).comp (Qc (-θ₀)).continuous
     have h1 : Continuous (fun y : R2 => Qc (-θ₀) y 1) :=
       (PiLp.continuous_apply 2 _ 1).comp (Qc (-θ₀)).continuous
     exact (cC.mul ((cC.add ((cC.mul h0).pow 2)).inv₀
       (fun y => (add_pos_of_pos_of_nonneg zLt (sN _)).ne'))).mul
       ((cC.add ((cC.mul h1).pow 2)).inv₀
       (fun y => (add_pos_of_pos_of_nonneg zLt (sN _)).ne'))
    exact hc.aestronglyMeasurable.mul j3.aestronglyMeasurable
   ·
    rw [rNa, abs_mul, aOn (by positivity)]
    have h1 : (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sN (L⁻¹ * Qc (-θ₀) y 0)])
    have h2 : (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sN (W⁻¹ * Qc (-θ₀) y 1)])
    have h3 : (L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ * (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹ ≤
       (L * W)⁻¹ := by
     have : (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ * (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹ ≤ 1 := by
       nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2),
         inv_nonneg.mpr (by positivity : 0 ≤ 1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)]
     have hpos : 0 ≤ (L * W)⁻¹ := by positivity
     nlinarith
    exact mR h3 (aN _)
  rw [ofReal_integral_eq_lintegral_ofReal j4 (Ev fun y =>
   mN (by positivity) (hh_nn _))]
  have j5 : ∀ y : R2,
    ENNReal.ofReal (((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ₀) y 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ₀) y 1) ^ 2)⁻¹) * h (x - y)) ≤
    ENNReal.ofReal (16 * Real.exp (2 * π)) *
     ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) *
       ENNReal.ofReal (Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y * h (x - y)) := by
   intro y
   rw [oRm (by positivity)]
   refine (mul_le_mul' (WG hL hW θ₀ y) le_rfl).trans (lEq ?_)
   rw [mul_assoc, ← ENNReal.tsum_mul_right]
   congr 2; ext a
   rw [← ENNReal.tsum_mul_right]
   congr 1; ext b
   rw [mul_assoc, ← oRm (Wj (by positivity) (by positivity) θ₀ y)]
  refine (lintegral_mono j5).trans ?_
  have j6 : ∀ a b : ℕ, AEMeasurable (fun y : R2 =>
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) *
     ENNReal.ofReal (Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y * h (x - y))) volume := by
   intro a b
   have hc : Continuous (fun y : R2 => Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y) :=
    cC.mul (rEc.comp (cC.mul
     (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp (Qc (-θ₀)).continuous)).pow 2).add
      ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp (Qc (-θ₀)).continuous)).pow 2))))
   exact (eCc.measurable.comp_aemeasurable
    (hc.aestronglyMeasurable.mul j3.aestronglyMeasurable).aemeasurable).const_mul _
  rw [lintegral_const_mul'' _ (AEMeasurable.ennreal_tsum fun a =>
    AEMeasurable.ennreal_tsum fun b => j6 a b),
   lintegral_tsum fun a => AEMeasurable.ennreal_tsum fun b => j6 a b]
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a => ?_)
  rw [lintegral_tsum fun b => j6 a b]
  refine ENNReal.tsum_le_tsum fun b => ?_
  have j7 : Integrable (fun y : R2 =>
    Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y * h (x - y)) volume := by
   refine (j3.norm.const_mul (((2 : ℝ) ^ a * L) * ((2 : ℝ) ^ b * W))⁻¹).mono' ?_
    (Ev fun y => ?_)
   ·
    have hc : Continuous (fun y : R2 => Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y) :=
     cC.mul (rEc.comp (cC.mul
       (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp (Qc (-θ₀)).continuous)).pow 2).add
        ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp (Qc (-θ₀)).continuous)).pow 2))))
    exact hc.aestronglyMeasurable.mul j3.aestronglyMeasurable
   ·
    rw [rNa, abs_mul, aOn (Wj (by positivity) (by positivity) θ₀ y)]
    have hle : Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y ≤
       (((2 : ℝ) ^ a * L) * ((2 : ℝ) ^ b * W))⁻¹ := by
     unfold Wg
     exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
       have : 0 ≤ ((((2 : ℝ) ^ a * L)⁻¹ * Qc (-θ₀) y 0) ^ 2 +
           (((2 : ℝ) ^ b * W)⁻¹ * Qc (-θ₀) y 1) ^ 2) := by positivity
       nlinarith [Real.pi_pos]))
    exact mR hle (aN _)
  rw [lintegral_const_mul'' _ (show AEMeasurable (fun y : R2 =>
    ENNReal.ofReal (Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ₀ y * h (x - y))) volume from
    eCc.measurable.comp_aemeasurable j7.aestronglyMeasurable.aemeasurable),
   ← ofReal_integral_eq_lintegral_ofReal j7
    (Ev fun y => mN (Wj (by positivity) (by positivity) θ₀ y) (hh_nn _))]
  refine mul_le_mul' le_rfl ?_
  rw [rEn (j0 a b x)]
  exact oRl (Finset.le_sup'
   (f := fun θ => ∫ y, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y)) hθ₀_mem)
 have j8 : ∀ a b : ℕ, eLpNorm (M a b) 2 volume ≤
   ENNReal.ofReal (√(1000 * ((K : ℝ) + 2)) * ((a : ℝ) + 1) * ((b : ℝ) + 1)) *
    eLpNorm h 2 volume := by
  intro a b
  have j9 : max ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) /
    min ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) ≤ (2 : ℝ) ^ (a + b + K) := by
   have h1a : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
   have h1b : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
   have h1K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
   rcases le_total ((2 : ℝ) ^ b * W) ((2 : ℝ) ^ a * L) with hle | hle
   ·
    rw [max_eq_left hle, min_eq_right hle, div_le_iff₀ (by positivity)]
    have hLW' : L ≤ (2 : ℝ) ^ K * W := (div_le_iff₀ hW).mp hLW
    calc
     (2 : ℝ) ^ a * L ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ K * W) := by gcongr
     _ = (2 : ℝ) ^ (a + K) * W := by rw [pow_add]; ring
     _ ≤ (2 : ℝ) ^ (a + K) * ((2 : ℝ) ^ b * (2 : ℝ) ^ b * W) := by
         have : 1 ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b := by nlinarith
         nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (a + K) * W by positivity]
     _ = (2 : ℝ) ^ (a + b + K) * ((2 : ℝ) ^ b * W) := by rw [pow_add, pow_add]; ring
   ·
    rw [max_eq_right hle, min_eq_left hle, div_le_iff₀ (by positivity)]
    calc
     (2 : ℝ) ^ b * W ≤ (2 : ℝ) ^ b * L := by gcongr
     _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ a * (2 : ℝ) ^ a * (2 : ℝ) ^ K * L) := by
         have : 1 ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ a * (2 : ℝ) ^ K := by nlinarith
         nlinarith [show (0 : ℝ) < (2 : ℝ) ^ b * L by positivity]
     _ = (2 : ℝ) ^ (a + b + K) * ((2 : ℝ) ^ a * L) := by rw [pow_add, pow_add]; ring
  have j10 := WE (L := (2 : ℝ) ^ a * L) (W := (2 : ℝ) ^ b * W)
   (by positivity) (by positivity) (K := a + b + K) j9 hΘ hh_int hh_L2
  have j11 : ∀ x : R2,
    M a b x = Θ.sup' hΘ (fun θ => |∫ y : R2,
     Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y)|) := fun x => by
   simp only [M]
   congr 1; ext θ
   exact (aOn (iNn fun y =>
    mN (Wj (by positivity) (by positivity) θ y) (hh_nn _))).symm
  have j12 : (eLpNorm (M a b) 2 volume) ^ (2 : ℝ) =
    ∫⁻ x : R2, ENNReal.ofReal ((M a b x) ^ 2) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   congr 1; ext x
   rw [Real.enorm_eq_ofReal_abs, oRr (aN _) (by norm_num),
    Real.rpow_two, sq_abs]
  have j13 : (eLpNorm h 2 volume) ^ (2 : ℝ) =
    ∫⁻ x : R2, ENNReal.ofReal ((h x) ^ 2) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   congr 1; ext x
   rw [Real.enorm_eq_ofReal_abs, oRr (aN _) (by norm_num),
    Real.rpow_two, sq_abs]
  have j14 : 1000 * (((a + b + K : ℕ) : ℝ) + 2) ≤
    (√(1000 * ((K : ℝ) + 2)) * ((a : ℝ) + 1) * ((b : ℝ) + 1)) ^ 2 := by
   rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
   push_cast
   have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
   have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
   have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
   have h1 : (a : ℝ) + b + K + 2 ≤ ((K : ℝ) + 2) * ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
    have hab : (a : ℝ) + b + 1 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by nlinarith
    have hab2 : ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 := by
     nlinarith
    nlinarith
   linarith
  have j15 : (eLpNorm (M a b) 2 volume) ^ (2 : ℝ) ≤
    (ENNReal.ofReal (√(1000 * ((K : ℝ) + 2)) * ((a : ℝ) + 1) * ((b : ℝ) + 1)) *
     eLpNorm h 2 volume) ^ (2 : ℝ) := by
   rw [eMr _ _ (by norm_num),
    oRr (by positivity) (show (0 : ℝ) ≤ 2 by norm_num),
    Real.rpow_two, j12, j13]
   simp_rw [j11]
   exact j10.trans (mul_le_mul' (oRl j14) le_rfl)
  have j16 := eRp j15 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← eRm, ← eRm,
   show (2 : ℝ) * (1 / 2) = 1 by norm_num, eRo, eRo] at j16
 set G : R2 → ℝ≥0∞ := fun x =>
  ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ
 have j17 : ∀ a b : ℕ, AEStronglyMeasurable (M a b) volume := by
  intro a b
  have j18 : ∀ θ : ℝ, Continuous (fun x : R2 =>
    ∫ y : R2, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y)) := by
   intro θ
   have heq : (fun x : R2 =>
     ∫ y : R2, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ y * h (x - y)) =
     fun x => ∫ z : R2, Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ (x - z) * h z := by
    ext x
    have hmp := (volume : Measure R2).measurePreserving_sub_left x
    have j19 := (MeasurableEquiv.subLeft x).measurableEmbedding
    rw [← hmp.integral_comp j19 (fun z => Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ (x - z) * h z)]
    congr 1; ext y; simp [sub_sub_cancel]
   rw [heq]
   refine continuous_of_dominated
    (bound := fun z => (((2 : ℝ) ^ a * L) * ((2 : ℝ) ^ b * W))⁻¹ * |h z|)
    (fun x => by
     have hc : Continuous (fun z : R2 => Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ (x - z)) :=
       cC.mul (rEc.comp (cC.mul
         (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp
            ((Qc (-θ)).continuous.comp (cC.sub cId)))).pow 2).add
          ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp
            ((Qc (-θ)).continuous.comp (cC.sub cId)))).pow 2))))
     exact hc.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
    (fun x => Ev fun z => by
     rw [rNa, abs_mul, aOn (Wj (by positivity) (by positivity) θ _)]
     have hle : Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ (x - z) ≤
         (((2 : ℝ) ^ a * L) * ((2 : ℝ) ^ b * W))⁻¹ := by
       unfold Wg
       exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
         have : 0 ≤ ((((2 : ℝ) ^ a * L)⁻¹ * Qc (-θ) (x - z) 0) ^ 2 +
            (((2 : ℝ) ^ b * W)⁻¹ * Qc (-θ) (x - z) 1) ^ 2) := by positivity
         nlinarith [Real.pi_pos]))
     exact mR hle (aN _))
    (hh_int.norm.const_mul _)
    (Ev fun z => by
     have hc : Continuous (fun x : R2 => Wg ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ b * W) θ (x - z)) :=
       cC.mul (rEc.comp (cC.mul
         (((cC.mul ((PiLp.continuous_apply 2 _ 0).comp
            ((Qc (-θ)).continuous.comp (cId.sub cC)))).pow 2).add
          ((cC.mul ((PiLp.continuous_apply 2 _ 1).comp
            ((Qc (-θ)).continuous.comp (cId.sub cC)))).pow 2))))
     exact hc.mul cC)
  have j20 : Continuous (M a b) :=
   WH hΘ fun θ _ => j18 θ
  exact j20.aestronglyMeasurable
 let S : ℕ → R2 → ℝ := fun N x =>
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
   ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * M a b x
 have j21 : ∀ N x, 0 ≤ S N x := fun N x =>
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mN (by positivity) (j0 a b x)
 have j22 : ∀ N : ℕ, S N = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
   (((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) • M a b) := fun N => by
  ext x; simp only [S, Finset.sum_apply, Pi.smul_apply, sEq]
 have j23 : ∀ N : ℕ, eLpNorm (S N) 2 volume ≤
   ENNReal.ofReal (64 * √(1000 * ((K : ℝ) + 2))) * eLpNorm h 2 volume := by
  intro N
  have j24 : eLpNorm (S N) 2 volume ≤
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
     ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * eLpNorm (M a b) 2 volume := by
   rw [j22 N]
   have j25 : eLpNorm (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
     (((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) • M a b)) 2 volume ≤
     ∑ a ∈ Finset.range N, eLpNorm (∑ b ∈ Finset.range N,
       (((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) • M a b)) 2 volume :=
    eLpNorm_sum_le (fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ =>
     (j17 a b).const_smul _) (by norm_num)
   refine j25.trans (Finset.sum_le_sum fun a _ => ?_)
   have j26 : eLpNorm (∑ b ∈ Finset.range N,
     (((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) • M a b)) 2 volume ≤
     ∑ b ∈ Finset.range N, eLpNorm ((((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) • M a b)) 2 volume :=
    eLpNorm_sum_le (fun b _ => (j17 a b).const_smul _) (by norm_num)
   refine j26.trans (Finset.sum_le_sum fun b _ => ?_)
   rw [eLpNorm_const_smul, rEn (by positivity)]
  have j27 : ∀ N : ℕ, ∑ a ∈ Finset.range N, (2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1) ≤ 8 := by
   intro N
   have j28 : ∀ a : ℕ, (a : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ a := by
    intro a; induction a with
    | zero => norm_num
    | succ a ih =>
     push_cast; rw [pow_succ]
     have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
     linarith
   have hle : ∑ a ∈ Finset.range N, (2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1) ≤
     ∑ a ∈ Finset.range N, 2 * (3 / 4 : ℝ) ^ a := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := mL (j28 a) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ a)
    refine h1.trans (lEq ?_)
    have j16 : (2 : ℝ)⁻¹ ^ a * (3 / 2 : ℝ) ^ a = (3 / 4 : ℝ) ^ a := by
     rw [← mul_pow]; congr 1; norm_num
    linarith [show (2 : ℝ)⁻¹ ^ a * (2 * (3 / 2 : ℝ) ^ a) = 2 * ((2 : ℝ)⁻¹ ^ a * (3 / 2 : ℝ) ^ a) by ring]
   refine hle.trans ?_
   rw [← Finset.mul_sum]
   have j29 := (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum
    (Finset.range N) (fun a _ => by positivity)
   rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at j29
   linarith
  calc
   eLpNorm (S N) 2 volume
    ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
       ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) *
         (ENNReal.ofReal (√(1000 * ((K : ℝ) + 2)) * ((a : ℝ) + 1) * ((b : ℝ) + 1)) *
           eLpNorm h 2 volume) :=
     j24.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
       mul_le_mul' le_rfl (j8 a b))
   _ = (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
       ENNReal.ofReal (((2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ b * ((b : ℝ) + 1)) *
         √(1000 * ((K : ℝ) + 2)))) * eLpNorm h 2 volume := by
     rw [Finset.sum_mul]
     congr 1; ext a
     rw [Finset.sum_mul]
     congr 1; ext b
     rw [← mul_assoc, ← oRm (by positivity)]
     congr 2; ring
   _ ≤ ENNReal.ofReal (64 * √(1000 * ((K : ℝ) + 2))) * eLpNorm h 2 volume := by
     refine mul_le_mul' ?_ le_rfl
     have hr : (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
         ENNReal.ofReal (((2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ b * ((b : ℝ) + 1)) *
           √(1000 * ((K : ℝ) + 2)))) =
         ENNReal.ofReal ((∑ a ∈ Finset.range N, (2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1)) *
           (∑ b ∈ Finset.range N, (2 : ℝ)⁻¹ ^ b * ((b : ℝ) + 1)) *
           √(1000 * ((K : ℝ) + 2))) := by
       rw [Finset.sum_mul, Finset.sum_mul, eOs (fun a _ => by positivity)]
       congr 1; ext a
       rw [Finset.mul_sum, Finset.sum_mul, eOs (fun b _ => by positivity)]
     rw [hr]
     apply oRl
     have h1 := j27 N
     have hnn : 0 ≤ ∑ a ∈ Finset.range N, (2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1) :=
       Finset.sum_nonneg fun _ _ => by positivity
     have hsq : (∑ a ∈ Finset.range N, (2 : ℝ)⁻¹ ^ a * ((a : ℝ) + 1)) *
         (∑ b ∈ Finset.range N, (2 : ℝ)⁻¹ ^ b * ((b : ℝ) + 1)) ≤ 64 := by nlinarith
     exact mR hsq (Real.sqrt_nonneg _)
 have j30 : ∀ x : R2, G x = ⨆ N : ℕ, ‖S N x‖ₑ := by
  intro x
  have hSN : ∀ N : ℕ, ‖S N x‖ₑ =
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
     ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ := fun N => by
   rw [rEn (j21 N x)]
   simp only [S]
   rw [eOs fun a _ => Finset.sum_nonneg fun b _ => mN (by positivity) (j0 a b x)]
   congr 1; ext a
   rw [eOs fun b _ => mN (by positivity) (j0 a b x)]
   congr 1; ext b
   rw [oRm (by positivity), rEn (j0 a b x)]
  simp_rw [hSN]
  apply le_antisymm
  ·
   simp only [G]
   rw [ENNReal.tsum_eq_iSup_nat]
   refine iSup_le fun N => ?_
   have j31 : (∑ a ∈ Finset.range N, ∑' b : ℕ,
     ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ) =
     ⨆ M_ : ℕ, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range M_,
       ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    have j32 : ∀ a : ℕ, Monotone (fun M_ : ℕ => ∑ b ∈ Finset.range M_,
       ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ) := fun a m₁ m₂ hm =>
     Finset.sum_le_sum_of_subset (Finset.range_mono hm)
    induction N with
    | zero => simp
    | succ N ih =>
     rw [Finset.sum_range_succ, ih]
     simp_rw [Finset.sum_range_succ]
     exact ENNReal.iSup_add_iSup_of_monotone
       (f := fun M_ => ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range M_,
         ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ)
       (g := fun M_ => ∑ b ∈ Finset.range M_,
         ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ b) * ‖M N b x‖ₑ)
       (fun m₁ m₂ hm => Finset.sum_le_sum fun a _ => j32 a hm) (j32 N)
   rw [j31]
   refine iSup_le fun M_ => ?_
   refine lTr ?_ (le_iSup (fun K_ : ℕ => ∑ a ∈ Finset.range K_, ∑ b ∈ Finset.range K_,
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ b) * ‖M a b x‖ₑ) (max N M_))
   exact Finset.sum_le_sum_of_subset (Finset.range_mono (lMl N M_)) |>.trans
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset (Finset.range_mono (lMr N M_)))
  ·
   refine iSup_le fun N => ?_
   exact (Finset.sum_le_sum fun a _ =>
    ENNReal.sum_le_tsum (Finset.range N)).trans (ENNReal.sum_le_tsum (Finset.range N))
 have j33 : (∫⁻ x : R2, (G x) ^ (2 : ℝ)) ≤
   (ENNReal.ofReal (64 * √(1000 * ((K : ℝ) + 2))) * eLpNorm h 2 volume) ^ (2 : ℝ) := by
  have j34 : ∀ x : R2, Monotone (fun N : ℕ => ‖S N x‖ₑ ^ (2 : ℝ)) := fun x n₁ n₂ hn => by
   refine eRp ?_ (by norm_num)
   rw [rEn (j21 n₁ x), rEn (j21 n₂ x)]
   apply oRl
   exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun a _ _ => Finset.sum_nonneg fun b _ => mN (by positivity) (j0 a b x))).trans
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
     (fun b _ _ => mN (by positivity) (j0 a b x)))
  have j35 : ∀ x : R2, (G x) ^ (2 : ℝ) = ⨆ N : ℕ, ‖S N x‖ₑ ^ (2 : ℝ) := fun x => by
   rw [j30 x]
   exact (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
    (tendsto_atTop_iSup (fun n₁ n₂ hn => by
     have := j34 x hn
     have h2 := eRp this (show (0 : ℝ) ≤ 1 / 2 by norm_num)
     rwa [← eRm, ← eRm,
       show (2 : ℝ) * (1 / 2) = 1 by norm_num, eRo, eRo] at h2))
    |> tendsto_nhds_unique (tendsto_atTop_iSup (j34 x)) |>.symm
  simp_rw [j35]
  rw [lintegral_iSup' (fun N => by
   have j36 : AEStronglyMeasurable (S N) volume := by
    rw [j22 N]
    exact Finset.aestronglyMeasurable_sum _ fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ =>
     (j17 a b).const_smul _
   exact j36.enorm.pow_const (2 : ℝ))
   (Ev j34)]
  refine iSup_le fun N => ?_
  have h1 := eRp (j23 N) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
   ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
   eRo] at h1
  exact h1
 have j37 : (eLpNorm (fun x : R2 =>
    Θ.sup' hΘ (fun θ => ∫ y : R2,
     ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) y 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ) y 1) ^ 2)⁻¹) * h (x - y))) 2 volume) ^ (2 : ℝ) ≤
   (ENNReal.ofReal (16 * Real.exp (2 * π) * 64 * √(1000 * ((K : ℝ) + 2))) *
    eLpNorm h 2 volume) ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
   ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
   eRo]
  calc
   (∫⁻ x : R2, ‖Θ.sup' hΘ (fun θ => ∫ y : R2,
       ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) y 0) ^ 2)⁻¹ *
         (1 + (W⁻¹ * Qc (-θ) y 1) ^ 2)⁻¹) * h (x - y))‖ₑ ^ (2 : ℝ))
    ≤ ∫⁻ x : R2, (ENNReal.ofReal (16 * Real.exp (2 * π)) * G x) ^ (2 : ℝ) :=
     lintegral_mono fun x => eRp (j1 x) (by norm_num)
   _ = ENNReal.ofReal (16 * Real.exp (2 * π)) ^ (2 : ℝ) * ∫⁻ x : R2, (G x) ^ (2 : ℝ) := by
     simp_rw [eMr _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
     rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNt).ne]
   _ ≤ ENNReal.ofReal (16 * Real.exp (2 * π)) ^ (2 : ℝ) *
       (ENNReal.ofReal (64 * √(1000 * ((K : ℝ) + 2))) * eLpNorm h 2 volume) ^ (2 : ℝ) :=
     mul_le_mul' le_rfl j33
   _ = (ENNReal.ofReal (16 * Real.exp (2 * π) * 64 * √(1000 * ((K : ℝ) + 2))) *
       eLpNorm h 2 volume) ^ (2 : ℝ) := by
     rw [← eMr _ _ (by norm_num), ← mul_assoc,
       ← oRm (by positivity)]
     congr 3; ring
 have j16 := eRp j37 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
 rwa [← eRm, ← eRm,
  show (2 : ℝ) * (1 / 2) = 1 by norm_num, eRo, eRo] at j16
lemma WJ {δ : ℝ} {j : ℕ} {k : ℤ} {ξ : R2} (h : ZS δ j k ξ ≠ 0) :
  1 - (2 * (2 : ℝ) ^ j)⁻¹ < ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 < 1 ∧
   3 / 5 ≤ ξ 0 ∧ |ξ 1| < 1 / 2 ∧ |(ZI j : ℝ) * ξ 1 - (k : ℝ)| < 1 := by
 have hmj : mj δ j ξ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
 have hom : ZE ξ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
 have j0 : Ze ((ZI j : ℝ) * ξ 1 - (k : ℝ)) ≠ 0 := right_ne_zero_of_mul h
 have j1 : 1 / 8 < (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) ∧ (2 : ℝ) ^ j * (1 - ‖ξ‖ ^ 2) < 1 / 2 := by
  by_contra hc; exact hmj (Z7 δ j hc)
 have j2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
 have j3 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
 have j4 : ‖ξ‖ ^ 2 < 1 := by nlinarith [j1.1, j2]
 have j5 : 1 - (2 * (2 : ℝ) ^ j)⁻¹ < ‖ξ‖ ^ 2 := by
  have h1 : 1 - ‖ξ‖ ^ 2 < (2 * (2 : ℝ) ^ j)⁻¹ := by
   rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
   linarith [j1.2]
  linarith
 have j6 : 1 / 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [j1.2, j3]
 obtain ⟨hξ0, hξ1⟩ := ZH j6 j4.le hom
 have j7 : (ZI j : ℝ) * ξ 1 - (k : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  by_contra hc; exact j0 (Zh hc)
 exact ⟨j5, j4, hξ0, hξ1, abs_lt.mpr j7⟩
lemma WK {a t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
  (h1 : |a + t₁| ≤ 1 / 2) (h2 : |a - t₁| ≤ 1 / 2)
  (h3 : |a + t₂| ≤ 1 / 2) (h4 : |a - t₂| ≤ 1 / 2) :
  (t₂ - t₁) ^ 2 / 2 ≤
   (√(1 - (a + t₁) ^ 2) + √(1 - (a - t₁) ^ 2)) -
   (√(1 - (a + t₂) ^ 2) + √(1 - (a - t₂) ^ 2)) := by
 have j0 : ∀ x : ℝ, |x| ≤ 1 / 2 → x ^ 2 ≤ 1 / 4 := fun x hx => by
  rw [← sq_abs x]; nlinarith [aN x]
 have hp1 : 0 ≤ 1 - (a + t₁) ^ 2 := by linarith [j0 _ h1]
 have hm1 : 0 ≤ 1 - (a - t₁) ^ 2 := by linarith [j0 _ h2]
 have hp2 : 0 ≤ 1 - (a + t₂) ^ 2 := by linarith [j0 _ h3]
 have hm2 : 0 ≤ 1 - (a - t₂) ^ 2 := by linarith [j0 _ h4]
 have j1 : t₂ ≤ 1 / 2 := by
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  linarith
 set S₁ : ℝ := √(1 - (a + t₁) ^ 2) + √(1 - (a - t₁) ^ 2)
 set S₂ : ℝ := √(1 - (a + t₂) ^ 2) + √(1 - (a - t₂) ^ 2)
 have j2 : S₁ ≤ 2 := by
  have ha : √(1 - (a + t₁) ^ 2) ≤ 1 := by
   calc
    √(1 - (a + t₁) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sN (a + t₁)])
    _ = 1 := Real.sqrt_one
  have hb : √(1 - (a - t₁) ^ 2) ≤ 1 := by
   calc
    √(1 - (a - t₁) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sN (a - t₁)])
    _ = 1 := Real.sqrt_one
  linarith
 have j3 : S₂ ≤ 2 := by
  have ha : √(1 - (a + t₂) ^ 2) ≤ 1 := by
   calc
    √(1 - (a + t₂) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sN (a + t₂)])
    _ = 1 := Real.sqrt_one
  have hb : √(1 - (a - t₂) ^ 2) ≤ 1 := by
   calc
    √(1 - (a - t₂) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sN (a - t₂)])
    _ = 1 := Real.sqrt_one
  linarith
 have j4 : 0 ≤ S₁ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
 have j5 : 0 ≤ S₂ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
 have j6 : S₁ ^ 2 = 2 - 2 * a ^ 2 - 2 * t₁ ^ 2 +
   2 * √((1 - (a + t₁) ^ 2) * (1 - (a - t₁) ^ 2)) := by
  simp only [S₁]
  rw [add_sq, Real.sq_sqrt hp1, Real.sq_sqrt hm1, mul_assoc, ← Real.sqrt_mul hp1]
  ring
 have j7 : S₂ ^ 2 = 2 - 2 * a ^ 2 - 2 * t₂ ^ 2 +
   2 * √((1 - (a + t₂) ^ 2) * (1 - (a - t₂) ^ 2)) := by
  simp only [S₂]
  rw [add_sq, Real.sq_sqrt hp2, Real.sq_sqrt hm2, mul_assoc, ← Real.sqrt_mul hp2]
  ring
 have j8 : (1 - (a + t₂) ^ 2) * (1 - (a - t₂) ^ 2) ≤
   (1 - (a + t₁) ^ 2) * (1 - (a - t₁) ^ 2) := by
  have hdiff : (1 - (a + t₁) ^ 2) * (1 - (a - t₁) ^ 2) -
    (1 - (a + t₂) ^ 2) * (1 - (a - t₂) ^ 2) =
    (t₂ ^ 2 - t₁ ^ 2) * (2 + 2 * a ^ 2 - t₁ ^ 2 - t₂ ^ 2) := by ring
  have h1 : 0 ≤ t₂ ^ 2 - t₁ ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 + 2 * a ^ 2 - t₁ ^ 2 - t₂ ^ 2 := by nlinarith [sN a]
  linarith [mN h1 h2]
 have j9 : √((1 - (a + t₂) ^ 2) * (1 - (a - t₂) ^ 2)) ≤
   √((1 - (a + t₁) ^ 2) * (1 - (a - t₁) ^ 2)) := Real.sqrt_le_sqrt j8
 have j10 : 2 * (t₂ ^ 2 - t₁ ^ 2) ≤ S₁ ^ 2 - S₂ ^ 2 := by linarith
 have hS_ge : S₂ ≤ S₁ := by nlinarith
 have h4 : (S₁ + S₂) * (S₁ - S₂) ≤ 4 * (S₁ - S₂) := by nlinarith
 have j11 : (S₁ + S₂) * (S₁ - S₂) = S₁ ^ 2 - S₂ ^ 2 := by ring
 have hgap : (t₂ - t₁) ^ 2 ≤ t₂ ^ 2 - t₁ ^ 2 := by nlinarith
 linarith
open scoped Classical in
set_option maxHeartbeats 400000 in
lemma WL (δ : ℝ) (j : ℕ) (ξ : R2) :
  let idx := Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)
  ((idx ×ˢ idx).filter (fun p : ℤ × ℤ =>
   ∃ η : R2, ZS δ j p.1 η ≠ 0 ∧ ZS δ j p.2 (ξ - η) ≠ 0)).card ≤ 770 := by
 intro idx
 set T := (idx ×ˢ idx).filter (fun p : ℤ × ℤ =>
  ∃ η : R2, ZS δ j p.1 η ≠ 0 ∧ ZS δ j p.2 (ξ - η) ≠ 0)
 by_cases hT : T.Nonempty
 ·
  obtain ⟨⟨k₁₀, k₂₀⟩, h0_mem⟩ := hT
  obtain ⟨_, η₀, hη0_1, hη0_2⟩ := Finset.mem_filter.mp h0_mem
  set s₀ : ℤ := k₁₀ + k₂₀
  set d₀ : ℤ := |k₁₀ - k₂₀|
  have j0 : (0 : ℝ) < (ZI j : ℝ) := ZM j
  have j1 := ZO j
  have j2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have j3 : ∀ {k₁ k₂ : ℤ} {η : R2},
    ZS δ j k₁ η ≠ 0 → ZS δ j k₂ (ξ - η) ≠ 0 →
    |(ZI j : ℝ) * ξ 1 - ((k₁ + k₂ : ℤ) : ℝ)| < 2 ∧
    |(ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)| < 2 ∧
    |η 1| < 1 / 2 ∧ |(ξ - η) 1| < 1 / 2 ∧
    0 < √(1 - (η 1) ^ 2) + √(1 - ((ξ - η) 1) ^ 2) - ξ 0 ∧
    √(1 - (η 1) ^ 2) + √(1 - ((ξ - η) 1) ^ 2) - ξ 0 < ((2 : ℝ) ^ j)⁻¹ := by
   intro k₁ k₂ η h1 h2
   obtain ⟨h1lo, h1hi, h1u, h1v, h1k⟩ := WJ h1
   obtain ⟨h2lo, h2hi, h2u, h2v, h2k⟩ := WJ h2
   have hξ0 : ξ 0 = η 0 + (ξ - η) 0 := by simp [PiLp.sub_apply]
   have hξ1 : ξ 1 = η 1 + (ξ - η) 1 := by simp [PiLp.sub_apply]
   have j4 : |(ZI j : ℝ) * ξ 1 - ((k₁ + k₂ : ℤ) : ℝ)| < 2 := by
    have heq : (ZI j : ℝ) * ξ 1 - ((k₁ + k₂ : ℤ) : ℝ) =
      ((ZI j : ℝ) * η 1 - (k₁ : ℝ)) + ((ZI j : ℝ) * (ξ - η) 1 - (k₂ : ℝ)) := by
     rw [hξ1]; push_cast; ring
    rw [heq]
    exact (aAd _ _).trans_lt (by linarith)
   have j5 : |(ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)| < 2 := by
    have heq : (ZI j : ℝ) * (η 1 - (ξ - η) 1) - ((k₁ - k₂ : ℤ) : ℝ) =
      ((ZI j : ℝ) * η 1 - (k₁ : ℝ)) - ((ZI j : ℝ) * (ξ - η) 1 - (k₂ : ℝ)) := by
     push_cast; ring
    have h1d : |(ZI j : ℝ) * (η 1 - (ξ - η) 1) - ((k₁ - k₂ : ℤ) : ℝ)| < 2 := by
     rw [heq]; exact (abs_sub _ _).trans_lt (by linarith)
    have h2d : |(ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)| =
      abs (|(ZI j : ℝ) * (η 1 - (ξ - η) 1)| - |((k₁ - k₂ : ℤ) : ℝ)|) := by
     rw [abs_mul, aOp j0]; push_cast; rfl
    rw [h2d]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt h1d
   have j6 : ∀ {w : R2},
     1 - (2 * (2 : ℝ) ^ j)⁻¹ < ‖w‖ ^ 2 → ‖w‖ ^ 2 < 1 → 3 / 5 ≤ w 0 → |w 1| < 1 / 2 →
     0 < √(1 - (w 1) ^ 2) - w 0 ∧ √(1 - (w 1) ^ 2) - w 0 < (2 * (2 : ℝ) ^ j)⁻¹ := by
    intro w hlo hhi hu hv
    have hnsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Q5 w
    have j7 : 0 < 1 - w 1 ^ 2 := by
     have : w 1 ^ 2 < 1 / 4 := by rw [← sq_abs (w 1)]; nlinarith [aN (w 1)]
     linarith
    have j8 : 0 < 1 - w 1 ^ 2 - w 0 ^ 2 := by linarith
    have hlt_u : w 0 < √(1 - w 1 ^ 2) := by
     have hsq : w 0 ^ 2 < 1 - w 1 ^ 2 := by linarith
     have h1 : w 0 = √(w 0 ^ 2) := (Real.sqrt_sq (by linarith)).symm
     rw [h1]; exact Real.sqrt_lt_sqrt (sN _) hsq
    have j9 : 1 < √(1 - w 1 ^ 2) + w 0 := by linarith
    have hprod : (√(1 - w 1 ^ 2) - w 0) * (√(1 - w 1 ^ 2) + w 0) = 1 - w 1 ^ 2 - w 0 ^ 2 := by
     nlinarith [Real.sq_sqrt j7.le]
    have j10 : 1 - w 1 ^ 2 - w 0 ^ 2 < (2 * (2 : ℝ) ^ j)⁻¹ := by linarith
    exact ⟨by linarith, by nlinarith⟩
   obtain ⟨g1a, g1b⟩ := j6 h1lo h1hi h1u h1v
   obtain ⟨g2a, g2b⟩ := j6 h2lo h2hi h2u h2v
   have h2inv : (2 * (2 : ℝ) ^ j)⁻¹ + (2 * (2 : ℝ) ^ j)⁻¹ = ((2 : ℝ) ^ j)⁻¹ := by
    rw [mul_inv]; ring
   exact ⟨j4, j5, h1v, h2v, by linarith, by linarith⟩
  obtain ⟨hs0, hd0, hv0_1, hv0_2, hg0_lo, hg0_hi⟩ := j3 hη0_1 hη0_2
  set j11 := Finset.Icc (s₀ - 3) (s₀ + 3)
  set j12 := Finset.Icc (d₀ - 27) (d₀ + 27) ∪ Finset.Icc (-d₀ - 27) (-d₀ + 27)
  have j13 : ∀ p ∈ T, (p.1 + p.2, p.1 - p.2) ∈ j11 ×ˢ j12 := by
   intro ⟨k₁, k₂⟩ hp
   obtain ⟨_, η, hη1, hη2⟩ := Finset.mem_filter.mp hp
   obtain ⟨hs, hd, hv1, hv2, hg_lo, hg_hi⟩ := j3 hη1 hη2
   rw [Finset.mem_product]
   constructor
   ·
    have j14 : |((k₁ + k₂ - s₀ : ℤ) : ℝ)| < 4 := by
     have heq : ((k₁ + k₂ - s₀ : ℤ) : ℝ) =
       ((ZI j : ℝ) * ξ 1 - ((k₁₀ + k₂₀ : ℤ) : ℝ)) -
       ((ZI j : ℝ) * ξ 1 - ((k₁ + k₂ : ℤ) : ℝ)) := by
      simp only [s₀]; push_cast; ring
     rw [heq]
     exact (abs_sub _ _).trans_lt (by linarith)
    have j15 : |k₁ + k₂ - s₀| < 4 := by exact_mod_cast j14
    rw [Finset.mem_Icc]
    have := abs_lt.mp j15
    omega
   ·
    set a : ℝ := ξ 1 / 2
    set t₀ : ℝ := |η₀ 1 - (ξ - η₀) 1| / 2
    set t : ℝ := |η 1 - (ξ - η) 1| / 2
    have j16 : 0 ≤ t₀ := by positivity
    have j17 : 0 ≤ t := by positivity
    have j18 : ∀ (w : R2),
      (√(1 - (w 1) ^ 2) + √(1 - ((ξ - w) 1) ^ 2) =
       √(1 - (a + |w 1 - (ξ - w) 1| / 2) ^ 2) +
       √(1 - (a - |w 1 - (ξ - w) 1| / 2) ^ 2)) ∧
      (|w 1| < 1 / 2 → |(ξ - w) 1| < 1 / 2 →
       |a + |w 1 - (ξ - w) 1| / 2| ≤ 1 / 2 ∧
       |a - |w 1 - (ξ - w) 1| / 2| ≤ 1 / 2) := by
     intro w
     have hsum : w 1 + (ξ - w) 1 = 2 * a := by simp [a, PiLp.sub_apply]; ring
     rcases le_total 0 (w 1 - (ξ - w) 1) with hle | hle
     ·
      rw [aOn hle]
      have e1 : a + (w 1 - (ξ - w) 1) / 2 = w 1 := by linarith
      have e2 : a - (w 1 - (ξ - w) 1) / 2 = (ξ - w) 1 := by linarith
      rw [e1, e2]; exact ⟨rfl, fun ha hb => ⟨ha.le, hb.le⟩⟩
     ·
      rw [abs_of_nonpos hle]
      have e1 : a + -(w 1 - (ξ - w) 1) / 2 = (ξ - w) 1 := by linarith
      have e2 : a - -(w 1 - (ξ - w) 1) / 2 = w 1 := by linarith
      rw [e1, e2]; exact ⟨add_comm _ _, fun ha hb => ⟨hb.le, ha.le⟩⟩
    obtain ⟨hp0_eq, hp0_bd⟩ := j18 η₀
    obtain ⟨hp_eq, hp_bd⟩ := j18 η
    obtain ⟨h0a, h0b⟩ := hp0_bd hv0_1 hv0_2
    obtain ⟨ha1, hb1⟩ := hp_bd hv1 hv2
    have j19 : |((√(1 - (a + t₀) ^ 2) + √(1 - (a - t₀) ^ 2)) -
      (√(1 - (a + t) ^ 2) + √(1 - (a - t) ^ 2)))| < ((2 : ℝ) ^ j)⁻¹ := by
     rw [← hp0_eq, ← hp_eq]
     rw [abs_lt]; constructor <;> linarith
    have ht_sq : (t - t₀) ^ 2 / 2 < ((2 : ℝ) ^ j)⁻¹ := by
     rcases le_total t₀ t with hle | hle
     ·
      have h1 := WK j16 hle h0a h0b ha1 hb1
      have h2 := (abs_lt.mp j19).2
      linarith
     ·
      have h1 := WK j17 hle ha1 hb1 h0a h0b
      have h2 := (abs_lt.mp j19).1
      have hsq : (t₀ - t) ^ 2 = (t - t₀) ^ 2 := by ring
      linarith
    have j20 : (ZI j : ℝ) * |t - t₀| < 12 := by
     have hsq1 : ((ZI j : ℝ) * |t - t₀|) ^ 2 < 144 := by
      have heq : ((ZI j : ℝ) * |t - t₀|) ^ 2 = (ZI j : ℝ) ^ 2 * (t - t₀) ^ 2 := by
       rw [mul_pow, sq_abs]
      rw [heq]
      have h1 : (ZI j : ℝ) ^ 2 * (t - t₀) ^ 2 < (ZI j : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ j)⁻¹) :=
       mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : (ZI j : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ j)⁻¹) ≤ (64 * (2 : ℝ) ^ j) * (2 * ((2 : ℝ) ^ j)⁻¹) :=
       mR j1.2 (by positivity)
      have h3 : (64 * (2 : ℝ) ^ j) * (2 * ((2 : ℝ) ^ j)⁻¹) = 128 := by
       field_simp [j2.ne']; ring
      linarith
     nlinarith [mN j0.le (aN (t - t₀))]
    have j21 : |((|k₁ - k₂| - d₀ : ℤ) : ℝ)| < 28 := by
     have heq : ((|k₁ - k₂| - d₀ : ℤ) : ℝ) =
       ((ZI j : ℝ) * (2 * (t - t₀))) -
       ((ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)) +
       ((ZI j : ℝ) * |η₀ 1 - (ξ - η₀) 1| - (|k₁₀ - k₂₀| : ℝ)) := by
      simp only [d₀, t, t₀]; push_cast; ring
     rw [heq]
     have h1 : |(ZI j : ℝ) * (2 * (t - t₀))| < 24 := by
      rw [abs_mul, abs_mul, aOp j0, aOp (by norm_num : (0 : ℝ) < 2)]
      linarith
     have h2 : |(ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)| < 2 := by
      simpa [Int.cast_abs, Int.cast_sub] using hd
     have h3 : |(ZI j : ℝ) * |η₀ 1 - (ξ - η₀) 1| - (|k₁₀ - k₂₀| : ℝ)| < 2 := by
      simpa [Int.cast_abs, Int.cast_sub] using hd0
     have htri := (aAd ((ZI j : ℝ) * (2 * (t - t₀)) -
      ((ZI j : ℝ) * |η 1 - (ξ - η) 1| - (|k₁ - k₂| : ℝ)))
      ((ZI j : ℝ) * |η₀ 1 - (ξ - η₀) 1| - (|k₁₀ - k₂₀| : ℝ))).trans
      (add_le_add (abs_sub _ _) le_rfl)
     linarith
    have j22 : abs (|k₁ - k₂| - d₀) < 28 := by exact_mod_cast j21
    have j23 := abs_lt.mp j22
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases le_total 0 (k₁ - k₂) with hle | hle
    · left; rw [aOn hle] at j23; omega
    · right; rw [abs_of_nonpos hle] at j23; omega
  have j24 : Set.InjOn (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) (T : Set (ℤ × ℤ)) := by
   intro p _ q _ hpq
   simp only [Prod.mk.injEq] at hpq
   ext <;> omega
  have j25 : T.card ≤ (j11 ×ˢ j12).card :=
   Finset.card_le_card_of_injOn (fun p => (p.1 + p.2, p.1 - p.2)) j13 j24
  have j26 : j11.card = 7 := by simp [j11, Int.card_Icc]; omega
  have j27 : j12.card ≤ 110 := by
   refine (Finset.card_union_le _ _).trans ?_
   have h1 : (Finset.Icc (d₀ - 27) (d₀ + 27)).card = 55 := by simp [Int.card_Icc]; omega
   have h2 : (Finset.Icc (-d₀ - 27) (-d₀ + 27)).card = 55 := by simp [Int.card_Icc]; omega
   omega
  calc
   T.card ≤ j11.card * j12.card := by simpa [Finset.card_product] using j25
   _ ≤ 7 * 110 := by rw [j26]; exact Nat.mul_le_mul_left 7 j27
   _ = 770 := by norm_num
 ·
  rw [Finset.not_nonempty_iff_eq_empty] at hT
  simp [hT]
lemma WM {h₁ h₂ : R2 → ℂ} (h1 : Integrable h₁ volume)
  (h2 : Integrable h₂ volume) (x : R2) :
  𝓕⁻ (fun ξ : R2 => ∫ η : R2, h₁ η * h₂ (ξ - η)) x = 𝓕⁻ h₁ x * 𝓕⁻ h₂ x := by
 have j0 : ∀ (g : R2 → ℂ) (v : R2), 𝓕⁻ g v = 𝓕 g (-v) := fun g v => by
  rw [rFi, rFe]
  congr 1; ext w; rw [inner_neg_right, neg_neg]
 have j1 : (fun ξ : R2 => ∫ η : R2, h₁ η * h₂ (ξ - η)) =
   MeasureTheory.convolution h₁ h₂ (ContinuousLinearMap.mul ℂ ℂ) volume := by
  ext ξ; rfl
 rw [j1, j0, j0 h₁, j0 h₂]
 exact Real.fourier_mul_convolution_eq h1 h2 (-x)
lemma WN (h : R2 → ℂ) (x : R2) :
  𝓕⁻ (fun w : R2 => starRingEnd ℂ (h (-w))) x = starRingEnd ℂ (𝓕⁻ h x) := by
 rw [rFi, rFi, ← integral_conj]
 have hmp := Measure.measurePreserving_neg (volume : Measure R2)
 have j0 := (MeasurableEquiv.neg R2).measurableEmbedding
 rw [← hmp.integral_comp j0 (fun w : R2 => 𝐞 (inner ℝ w x) • starRingEnd ℂ (h (-w)))]
 congr 1; ext u
 simp only [neg_neg, inner_neg_left, Csm, sEq, map_mul, rFc]
 congr 1
 rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
 congr 1; push_cast; ring
def WO (δ : ℝ) (j : ℕ) (k : ℤ) (f : SchwartzMap R2 ℂ) (x : R2) : ℂ :=
 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x
def WP (δ : ℝ) (j : ℕ) (f : SchwartzMap R2 ℂ) (x : R2) : ℂ :=
 ∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ), WO δ j k f x
lemma WQ (f : SchwartzMap R2 ℂ) :
  Integrable (𝓕 (f : R2 → ℂ)) volume := by
 have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
  ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
 rw [h]; exact (𝓕 f).integrable
lemma WR (f : SchwartzMap R2 ℂ) :
  Continuous (𝓕 (f : R2 → ℂ)) := by
 have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
  ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
 rw [h]; exact (𝓕 f).continuous
lemma WS (f : SchwartzMap R2 ℂ) :
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : R2, ‖𝓕 (f : R2 → ℂ) ξ‖ ≤ M := by
 refine ⟨∫ x : R2, ‖(f : R2 → ℂ) x‖, iNn fun _ => nN _, fun ξ => ?_⟩
 rw [rFe]
 refine (nI _).trans (lEq ?_)
 congr 1; ext x; rw [Csm, sEq, norm_mul, cNc, one_mul]
lemma WT {E : Type*} [NormedAddCommGroup E]
  {g : R2 → E} (hg : Integrable g volume) {M : ℝ} (hM : 0 ≤ M)
  (hb : ∀ x : R2, ‖g x‖ ≤ M) : MemLp g 2 volume := by
 refine ⟨hg.aestronglyMeasurable, ?_⟩
 rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
 have hle : ∀ x : R2, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal M * ‖g x‖ₑ := fun x => by
  rw [eNn, ← oRc, cNn,
   oRr (nN _) (by norm_num), Real.rpow_two,
   ← oRm hM]
  exact oRl (by rw [sq]; exact mR (hb x) (nN _))
 calc
  ∫⁻ x : R2, ‖g x‖ₑ ^ (2 : ENNReal).toReal
   = ∫⁻ x : R2, ‖g x‖ₑ ^ (2 : ℝ) := by simp
  _ ≤ ∫⁻ x : R2, ENNReal.ofReal M * ‖g x‖ₑ := lintegral_mono hle
  _ = ENNReal.ofReal M * ∫⁻ x : R2, ‖g x‖ₑ := lintegral_const_mul'' _ hg.aestronglyMeasurable.enorm
  _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2
lemma WU (δ : ℝ) (j : ℕ) (f : SchwartzMap R2 ℂ) :
  let idx := Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)
  (∫⁻ x : R2, ENNReal.ofReal (‖WP δ j f x‖ ^ 4)) ≤
   ENNReal.ofReal 770 *
    ∫⁻ x : R2, ENNReal.ofReal ((∑ k ∈ idx, ‖WO δ j k f x‖ ^ 2) ^ 2) := by
 intro idx
 obtain ⟨Mf, hMf, hFb⟩ := WS f
 have j0 := WQ f
 let hk : ℤ → R2 → ℂ := fun k ξ => (ZS δ j k ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ
 have j1 : ∀ k : ℤ, Integrable (hk k) volume := fun k => by
  refine ((W9 δ j k).norm.const_mul Mf).mono' ?_ (Ev fun ξ => ?_)
  ·
   exact (cR.comp (ZT δ j k).continuous).aestronglyMeasurable.mul
    (WR f).aestronglyMeasurable
  ·
   simp only [hk, norm_mul]
   rw [mul_comm]
   exact mR (hFb ξ) (nN _)
 have j2 : ∀ k : ℤ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ ξ : R2, ‖hk k ξ‖ ≤ Mk := fun k => by
  have j3 : Continuous (fun ξ : R2 => ‖ZS δ j k ξ‖) :=
   (ZT δ j k).continuous.norm
  have j4 : IsCompact (Metric.closedBall (0 : R2) 1) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := j4.exists_bound_of_continuousOn j3.continuousOn
  refine ⟨max B 0 * Mf, by positivity, fun ξ => ?_⟩
  simp only [hk, norm_mul, cNr]
  by_cases hmem : ξ ∈ Metric.closedBall (0 : R2) 1
  ·
   have h1 : ‖ZS δ j k ξ‖ ≤ max B 0 := lTr (by simpa using hB ξ hmem) (lMl _ _)
   exact mul_le_mul h1 (hFb ξ) (nN _) (lMr _ _)
  ·
   have hgt : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
   have hnsq : 1 < ‖ξ‖ ^ 2 := by nlinarith [nN ξ]
   have j5 : mj δ j ξ = 0 := Z7 δ j fun hc => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    nlinarith [hc.1]
   simp [ZS, j5]; positivity
 let g : ℤ × ℤ → R2 → ℂ := fun p ξ => ∫ η : R2, hk p.1 η * hk p.2 (ξ - η)
 have j6 : ∀ p : ℤ × ℤ, Integrable (g p) volume := fun p =>
  (j1 p.1).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (j1 p.2)
 have j7 : ∀ p : ℤ × ℤ, MemLp (g p) 2 volume := fun p => by
  obtain ⟨M2, hM2, h2b⟩ := j2 p.2
  refine WT (j6 p) (M := M2 * ∫ η : R2, ‖hk p.1 η‖)
   (mN hM2 (iNn fun _ => nN _)) fun ξ => ?_
  refine (nI _).trans ?_
  have hle : (∫ η : R2, ‖hk p.1 η * hk p.2 (ξ - η)‖) ≤ ∫ η : R2, M2 * ‖hk p.1 η‖ := by
   refine integral_mono ((j1 p.1).norm.const_mul M2 |>.mono'
    (((j1 p.1).aestronglyMeasurable.mul
     (((volume : Measure R2).measurePreserving_sub_left ξ).aestronglyMeasurable_comp_iff
      (MeasurableEquiv.subLeft ξ).measurableEmbedding |>.2 (j1 p.2).aestronglyMeasurable)).norm)
    (Ev fun η => by
     rw [rNa, aOn (nN _), norm_mul, mul_comm]
     exact mR (h2b _) (nN _)))
    ((j1 p.1).norm.const_mul M2)
    (fun η => by rw [norm_mul, mul_comm]; exact mR (h2b _) (nN _))
  exact hle.trans (lEq (integral_const_mul _ _))
 have j8 : ∀ (p : ℤ × ℤ) (x : R2), 𝓕⁻ (g p) x = WO δ j p.1 f x * WO δ j p.2 f x :=
  fun p x => WM (j1 p.1) (j1 p.2) x
 let G : R2 → ℂ := fun ξ => ∑ p ∈ idx ×ˢ idx, g p ξ
 have j9 : Integrable G volume := integrable_finsetSum _ fun p _ => j6 p
 have j10 : MemLp G 2 volume := memLp_finset_sum _ fun p _ => j7 p
 have j11 : ∀ x : R2, 𝓕⁻ G x = (WP δ j f x) ^ 2 := fun x => by
  rw [rFi]
  have j12 : ∀ ξ : R2, 𝐞 (inner ℝ ξ x) • G ξ = ∑ p ∈ idx ×ˢ idx, 𝐞 (inner ℝ ξ x) • g p ξ :=
   fun ξ => by simp only [G, Finset.smul_sum]
  simp_rw [j12]
  have j13 : ∀ p ∈ idx ×ˢ idx, Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • g p ξ) volume :=
   fun p _ => by
    refine (j6 p).norm.mono' ?_ (Ev fun ξ => by
     rw [Csm, sEq, norm_mul, cNc, one_mul])
    have j14 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • g p ξ) =
      fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * g p ξ := by
     ext ξ; simp [Csm, sEq, rFc]
    rw [heq]; exact j14.aestronglyMeasurable.mul (j6 p).aestronglyMeasurable
  rw [integral_finsetSum _ j13]
  have j15 : ∀ p : ℤ × ℤ, (∫ ξ : R2, 𝐞 (inner ℝ ξ x) • g p ξ) =
    WO δ j p.1 f x * WO δ j p.2 f x := fun p => by
   rw [← rFi, j8 p x]
  simp_rw [j15]
  rw [Finset.sum_product, WP, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
 have j16 : ∀ (u : R2 → ℂ), (eLpNorm u 2 volume) ^ (2 : ℝ) =
   ∫⁻ x : R2, ENNReal.ofReal (‖u x‖ ^ 2) := fun u => by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
   ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
   eRo]
  congr 1; ext x
  rw [eNn, ← oRc, cNn,
   oRr (nN _) (by norm_num), Real.rpow_two]
 have j17 : ∀ ξ : R2, ‖G ξ‖ ^ 2 ≤ 770 * ∑ p ∈ idx ×ˢ idx, ‖g p ξ‖ ^ 2 := by
  intro ξ
  classical
  set T := (idx ×ˢ idx).filter (fun p : ℤ × ℤ =>
   ∃ η : R2, ZS δ j p.1 η ≠ 0 ∧ ZS δ j p.2 (ξ - η) ≠ 0)
  have j18 : G ξ = ∑ p ∈ T, g p ξ := by
   simp only [G]
   rw [← Finset.sum_subset (Finset.filter_subset
    (fun p : ℤ × ℤ => ∃ η : R2, ZS δ j p.1 η ≠ 0 ∧ ZS δ j p.2 (ξ - η) ≠ 0) (idx ×ˢ idx))]
   intro p hp hnot
   have j19 : ∀ η : R2, hk p.1 η * hk p.2 (ξ - η) = 0 := by
    intro η
    by_contra hne
    apply hnot
    refine Finset.mem_filter.mpr ⟨hp, η, ?_, ?_⟩
    · intro h0; exact hne (by simp [hk, h0])
    · intro h0; exact hne (by simp [hk, h0])
   simp [g, j19]
  rw [j18]
  have j20 : ‖∑ p ∈ T, g p ξ‖ ≤ ∑ p ∈ T, ‖g p ξ‖ := norm_sum_le _ _
  have hcs : (∑ p ∈ T, ‖g p ξ‖) ^ 2 ≤ (T.card : ℝ) * ∑ p ∈ T, ‖g p ξ‖ ^ 2 :=
   sq_sum_le_card_mul_sum_sq
  have j21 : (T.card : ℝ) ≤ 770 := by
   have hle := WL δ j ξ
   exact_mod_cast hle
  have j22 : ∑ p ∈ T, ‖g p ξ‖ ^ 2 ≤ ∑ p ∈ idx ×ˢ idx, ‖g p ξ‖ ^ 2 :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sN _
  have h1 : ‖∑ p ∈ T, g p ξ‖ ^ 2 ≤ (T.card : ℝ) * ∑ p ∈ T, ‖g p ξ‖ ^ 2 :=
   (pow_le_pow_left₀ (nN _) j20 2).trans hcs
  have h2 : (T.card : ℝ) * ∑ p ∈ T, ‖g p ξ‖ ^ 2 ≤ 770 * ∑ p ∈ idx ×ˢ idx, ‖g p ξ‖ ^ 2 :=
   mul_le_mul j21 j22 (Finset.sum_nonneg fun _ _ => sN _) (by positivity)
  exact h1.trans h2
 have j23 : ∀ k : ℤ, Continuous (WO δ j k f) := fun k => by
  change Continuous (𝓕⁻ (hk k))
  rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 (j1 k))]
  exact bCc _
 calc
  (∫⁻ x : R2, ENNReal.ofReal (‖WP δ j f x‖ ^ 4))
   = ∫⁻ x : R2, ENNReal.ofReal (‖𝓕⁻ G x‖ ^ 2) := by
     congr 1; ext x; rw [j11 x, norm_pow]; congr 1; ring
  _ = (eLpNorm (𝓕⁻ G) 2 volume) ^ (2 : ℝ) := (j16 (𝓕⁻ G)).symm
  _ = (eLpNorm G 2 volume) ^ (2 : ℝ) := by rw [Qt j9 j10]
  _ = ∫⁻ ξ : R2, ENNReal.ofReal (‖G ξ‖ ^ 2) := j16 G
  _ ≤ ∫⁻ ξ : R2, ENNReal.ofReal (770 * ∑ p ∈ idx ×ˢ idx, ‖g p ξ‖ ^ 2) :=
     lintegral_mono fun ξ => oRl (j17 ξ)
  _ = ENNReal.ofReal 770 * ∑ p ∈ idx ×ˢ idx, ∫⁻ ξ : R2, ENNReal.ofReal (‖g p ξ‖ ^ 2) := by
     have hrw : ∀ ξ : R2, ENNReal.ofReal (770 * ∑ p ∈ idx ×ˢ idx, ‖g p ξ‖ ^ 2) =
       ENNReal.ofReal 770 * ∑ p ∈ idx ×ˢ idx, ENNReal.ofReal (‖g p ξ‖ ^ 2) := fun ξ => by
      rw [oRm (by positivity),
       eOs fun _ _ => sN _]
     simp_rw [hrw]
     have j24 : ∀ p ∈ idx ×ˢ idx, AEMeasurable (fun ξ : R2 => ENNReal.ofReal (‖g p ξ‖ ^ 2)) volume :=
      fun p _ => eCc.measurable.comp_aemeasurable
       ((j6 p).aestronglyMeasurable.norm.pow 2).aemeasurable
     rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ j24),
      lintegral_finset_sum' _ j24]
  _ = ENNReal.ofReal 770 * ∑ p ∈ idx ×ˢ idx, ∫⁻ x : R2, ENNReal.ofReal (‖WO δ j p.1 f x * WO δ j p.2 f x‖ ^ 2) := by
     congr 1; refine Finset.sum_congr rfl fun p _ => ?_
     rw [← j16 (g p), ← Qt (j6 p) (j7 p), j16 (𝓕⁻ (g p))]
     congr 1; ext x; rw [j8 p x]
  _ = ENNReal.ofReal 770 * ∫⁻ x : R2, ENNReal.ofReal ((∑ k ∈ idx, ‖WO δ j k f x‖ ^ 2) ^ 2) := by
     congr 1
     have j25 : ∀ p ∈ idx ×ˢ idx,
       Measurable (fun x : R2 => ENNReal.ofReal (‖WO δ j p.1 f x * WO δ j p.2 f x‖ ^ 2)) :=
      fun p _ => (eCc.comp
       (continuous_pow 2 |>.comp ((j23 p.1).mul (j23 p.2)).norm)).measurable
     rw [← lintegral_finset_sum _ j25]
     congr 1; ext x
     rw [← eOs fun _ _ => sN _]
     congr 1
     simp_rw [norm_mul, mul_pow]
     rw [Finset.sum_product, sq, Finset.sum_mul]
     congr 1; ext k₁; rw [Finset.mul_sum]
def WV (t : ℝ) : ℝ := Real.smoothTransition (t + 2) * (1 - Real.smoothTransition (t - 1))
lemma WW : ContDiff ℝ ∞ WV :=
 (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
lemma WX (t : ℝ) : 0 ≤ WV t :=
 mN (sTn _)
  (sub_nonneg.mpr (sTl _))
lemma WY (t : ℝ) : WV t ≤ 1 := by
 have h1 := sTl (t + 2)
 have h2 := sTn (t - 1)
 have h3 := sTl (t - 1)
 unfold WV; nlinarith [sTn (t + 2)]
lemma WZ {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : WV t = 1 := by
 unfold WV
 rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
  Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
 ring
lemma Y0 {t : ℝ} (ht : t ∉ Ioo (-2 : ℝ) 2) : WV t = 0 := by
 simp only [mem_Ioo, not_and_or, not_lt] at ht
 unfold WV
 rcases ht with h1 | h1
 · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
 · rw [Real.smoothTransition.one_of_one_le (x := t - 1) (by linarith), sub_self, mul_zero]
def Y1 (t s : ℝ) : ℝ :=
 ∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2), WV (t - (k : ℝ)) * WV (t - s - (k : ℝ))
lemma Y2 {t s : ℝ} {S : Finset ℤ}
  (hS : Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2) ⊆ S) :
  Y1 t s = ∑ k ∈ S, WV (t - (k : ℝ)) * WV (t - s - (k : ℝ)) := by
 unfold Y1
 refine Finset.sum_subset hS fun k _ hnot => ?_
 have j0 : t - (k : ℝ) ∉ Ioo (-2 : ℝ) 2 := by
  intro hm
  apply hnot
  rw [Finset.mem_Icc]
  have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hk1 : ((⌊t⌋ - 2 : ℤ) : ℝ) < (k : ℝ) + 1 := by push_cast; linarith [hm.2]
  have hk2 : (k : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith [hm.1]
  have h1 : ⌊t⌋ - 2 < k + 1 := by exact_mod_cast hk1
  have h2 : k < ⌊t⌋ + 2 + 1 := by exact_mod_cast hk2
  omega
 rw [Y0 j0, zero_mul]
lemma Y3 (t s : ℝ) :
  Y1 t s = ∑' k : ℤ, WV (t - (k : ℝ)) * WV (t - s - (k : ℝ)) := by
 symm
 refine tsum_eq_sum fun k hnot => ?_
 have j0 : t - (k : ℝ) ∉ Ioo (-2 : ℝ) 2 := by
  intro hm
  apply hnot
  rw [Finset.mem_Icc]
  have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hk1 : ((⌊t⌋ - 2 : ℤ) : ℝ) < (k : ℝ) + 1 := by push_cast; linarith [hm.2]
  have hk2 : (k : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) + 1 := by push_cast; linarith [hm.1]
  have h1 : ⌊t⌋ - 2 < k + 1 := by exact_mod_cast hk1
  have h2 : k < ⌊t⌋ + 2 + 1 := by exact_mod_cast hk2
  omega
 rw [Y0 j0, zero_mul]
lemma Y4 (s : ℝ) : Function.Periodic (fun t => Y1 t s) 1 := by
 intro t
 have hfl : ⌊t + 1⌋ = ⌊t⌋ + 1 := by
  have := Int.floor_add_intCast t 1
  simpa using this
 unfold Y1
 dsimp only
 rw [hfl]
 refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
 · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
 · intro k₁ _ k₂ _ h; omega
 · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
 · intro k _; push_cast; congr 2 <;> ring
lemma Y5 (t s : ℝ) : 0 ≤ Y1 t s :=
 Finset.sum_nonneg fun _ _ => mN (WX _) (WX _)
lemma Y6 (t s : ℝ) : Y1 t s ≤ 5 := by
 unfold Y1
 calc
  ∑ k ∈ Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2), WV (t - (k : ℝ)) * WV (t - s - (k : ℝ))
   ≤ ∑ _k ∈ Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2), (1 : ℝ) :=
    Finset.sum_le_sum fun k _ => by
     have h1 := WY (t - (k : ℝ))
     have h2 := WY (t - s - (k : ℝ))
     nlinarith [WX (t - (k : ℝ)), WX (t - s - (k : ℝ))]
  _ = 5 := by
    rw [Finset.sum_const, Int.card_Icc, show ⌊t⌋ + 2 + 1 - (⌊t⌋ - 2) = 5 by omega]
    simp
lemma Y7 : Summable (fun m : ℤ => (1 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
 have j0 : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
   (Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective
  refine h2.of_nonneg_of_le (fun _ => by positivity) fun n =>
   one_div_le_one_div_of_le (by positivity) (by linarith)
 rw [summable_int_iff_summable_nat_and_neg]
 exact ⟨by simpa using j0, by simpa using j0⟩
lemma Y8 (k : ℤ) {N : ℕ} (h : k.natAbs ≤ N) :
  -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
 rcases Int.natAbs_eq k with h1 | h1 <;> omega
lemma Y9 {f : R2 → ℂ} (hf : Integrable f volume) :
  Integrable (fun w : R2 => starRingEnd ℂ (f (-w))) volume :=
 Complex.conjCLE.toContinuousLinearMap.integrable_comp
  (((Measure.measurePreserving_neg (volume : Measure R2)).integrable_comp_emb
   (MeasurableEquiv.neg R2).measurableEmbedding).2 hf)
lemma Ya :
  ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ s : ℝ,
   let c : ℤ → ℂ := fun m => fourierCoeffOn (zLt) (fun t => (Y1 t s : ℂ)) m
   (∀ m : ℤ, ‖c m‖ ≤ Cψ / (1 + (m : ℝ) ^ 2)) ∧
   (∀ t : ℝ, HasSum (fun m : ℤ => c m * 𝐞 ((m : ℝ) * t)) (Y1 t s : ℂ)) := by
 have j0 : ∃ B : ℝ, 1 ≤ B ∧
   (∀ x : ℝ, |WV x| ≤ B) ∧
   (∀ x : ℝ, |deriv WV x| ≤ B) ∧
   (∀ x : ℝ, |iteratedDeriv 2 WV x| ≤ B) := by
  have j1 : IsCompact (Icc (-3 : ℝ) 3) := isCompact_Icc
  obtain ⟨B0, hB0⟩ := j1.exists_bound_of_continuousOn WW.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := j1.exists_bound_of_continuousOn
   ((WW.continuous_deriv (by simp)).continuousOn)
  obtain ⟨B2, hB2⟩ := j1.exists_bound_of_continuousOn
   ((WW.continuous_iteratedDeriv 2 (by norm_cast)).continuousOn)
  have j2 : ∀ x : ℝ, x ∉ Ioo (-2 : ℝ) 2 → WV x = 0 := fun x hx => Y0 hx
  have j3 : ∀ x : ℝ, x ∉ Icc (-3 : ℝ) 3 → deriv WV x = 0 := fun x hx => by
   have j4 : IsOpen ((Icc (-2 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
   have j5 : x ∈ (Icc (-2 : ℝ) 2)ᶜ := by
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx ⊢
    rcases hx with h | h <;> [left; right] <;> linarith
   have hev : WV =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (j4.mem_nhds j5) fun y hy => by
    apply Y0
    intro hy'; exact hy ⟨hy'.1.le, hy'.2.le⟩
   simpa using hev.deriv_eq
  have j6 : ∀ x : ℝ, x ∉ Icc (-3 : ℝ) 3 → iteratedDeriv 2 WV x = 0 := fun x hx => by
   have j4 : IsOpen ((Icc (-2 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
   have j5 : x ∈ (Icc (-2 : ℝ) 2)ᶜ := by
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx ⊢
    rcases hx with h | h <;> [left; right] <;> linarith
   have hev : WV =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (j4.mem_nhds j5) fun y hy => by
    apply Y0
    intro hy'; exact hy ⟨hy'.1.le, hy'.2.le⟩
   rw [hev.iteratedDeriv_eq 2]; simp
  set B := max 1 (max B0 (max B1 B2))
  refine ⟨B, lMl _ _, fun x => ?_, fun x => ?_, fun x => ?_⟩
  ·
   by_cases hx : x ∈ Icc (-3 : ℝ) 3
   · exact lTr (by simpa [rNa] using hB0 x hx) (lTr (lMl _ _) (lMr _ _))
   ·
    rw [j2 x (fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩), abs_zero]
    exact lTr zero_le_one (lMl _ _)
  ·
   by_cases hx : x ∈ Icc (-3 : ℝ) 3
   ·
    exact lTr (by simpa [rNa] using hB1 x hx)
     (lTr (lMl _ _) (lTr (lMr _ _) (lMr _ _)))
   · rw [j3 x hx, abs_zero]; exact lTr zero_le_one (lMl _ _)
  ·
   by_cases hx : x ∈ Icc (-3 : ℝ) 3
   ·
    exact lTr (by simpa [rNa] using hB2 x hx)
     (lTr (lMr _ _) (lTr (lMr _ _) (lMr _ _)))
   · rw [j6 x hx, abs_zero]; exact lTr zero_le_one (lMl _ _)
 obtain ⟨B, hB1, hB0, hB1', hB2⟩ := j0
 refine ⟨24 * B ^ 2 + 5, by positivity, fun s => ?_⟩
 intro c
 let j7 : ℝ → ℝ := fun t =>
  ∑ k ∈ Finset.Icc (-3 : ℤ) 4, WV (t - (k : ℝ)) * WV (t - s - (k : ℝ))
 have j8 : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), Y1 t s = j7 t := fun t ht => by
  apply Y2
  intro k hk
  rw [Finset.mem_Icc] at hk ⊢
  have hfl1 : (-1 : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1])
  have hfl2 : ⌊t⌋ ≤ 1 := by
   have : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
   have : (⌊t⌋ : ℝ) < 2 := by linarith [ht.2]
   have : ⌊t⌋ < 2 := by exact_mod_cast this
   omega
  omega
 have j9 : ContDiff ℝ ∞ j7 :=
  ContDiff.sum fun k _ =>
   (WW.comp (contDiff_id.sub contDiff_const)).mul
    (WW.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
 have j10 : ContDiff ℝ ∞ (fun t => Y1 t s) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  set n : ℤ := ⌊t⌋
  have hu : t - (n : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by
   have h1 : (n : ℝ) ≤ t := Int.floor_le t
   have h2 : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
   exact ⟨by linarith, by linarith⟩
  have hev : (fun x => Y1 x s) =ᶠ[𝓝 t] fun x => j7 (x - (n : ℝ)) := by
   have j4 : IsOpen ((fun x : ℝ => x - (n : ℝ)) ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2)) :=
    isOpen_Ioo.preimage (cId.sub cC)
   refine Filter.eventually_of_mem (j4.mem_nhds hu) fun x hx => ?_
   have hp : Y1 x s = Y1 (x - (n : ℝ)) s := by
    have := (Y4 s).int_mul n (x - (n : ℝ))
    have j11 : x - (n : ℝ) + (n : ℝ) * 1 = x := by ring
    rw [j11] at this; exact this
   dsimp only
   rw [hp, j8 _ hx]
  exact (j9.contDiffAt.comp t (contDiff_id.sub contDiff_const).contDiffAt).congr_of_eventuallyEq hev
 let g : ℝ → ℂ := fun t => Complex.ofReal (Y1 t s)
 let g' : ℝ → ℂ := fun t => Complex.ofReal (deriv (fun u => Y1 u s) t)
 let g'' : ℝ → ℂ := fun t => Complex.ofReal (deriv (deriv (fun u => Y1 u s)) t)
 have j12 : Function.Periodic g 1 := fun t => by simp [g, Y4 s t]
 have j13 : Function.Periodic g' 1 := fun t => by
  have h1 : (fun u => Y1 (u + 1) s) = fun u => Y1 u s := funext (Y4 s)
  have h2 : deriv (fun u => Y1 (u + 1) s) t = deriv (fun u => Y1 u s) (t + 1) := by
   simpa using deriv_comp_add_const (f := fun u => Y1 u s) 1 t
  show Complex.ofReal (deriv (fun u => Y1 u s) (t + 1)) =
   Complex.ofReal (deriv (fun u => Y1 u s) t)
  rw [← h2, h1]
 have j14 : ContDiff ℝ ∞ (deriv (fun u => Y1 u s)) :=
  contDiffOn_univ.mp (j10.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
 have j15 : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
  ((j10.differentiable (by simp) t).hasDerivAt).ofReal_comp
 have j16 : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t =>
  ((j14.differentiable (by simp) t).hasDerivAt).ofReal_comp
 have j17 : Continuous g'' := by
  have j18 : ContDiff ℝ 0 (deriv (deriv (fun u => Y1 u s))) :=
   contDiffOn_univ.mp (j14.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_cast))
  exact cR.comp j18.continuous
 have j19 : ∀ t ∈ Icc (0 : ℝ) 1, ‖g'' t‖ ≤ 32 * B ^ 2 := by
  intro t ht
  have j20 : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hev : (fun u => Y1 u s) =ᶠ[𝓝 t] j7 :=
   Filter.eventually_of_mem (isOpen_Ioo.mem_nhds j20) j8
  have j21 : deriv (deriv (fun u => Y1 u s)) t = iteratedDeriv 2 j7 t := by
   have h1 : deriv (deriv (fun u => Y1 u s)) = iteratedDeriv 2 (fun u => Y1 u s) := by
    ext u; rw [iDs, iDo]
   rw [h1, hev.iteratedDeriv_eq 2]
  rw [show ‖g'' t‖ = |iteratedDeriv 2 j7 t| by simp [g'', j21, cNr, rNa]]
  have j22 : iteratedDeriv 2 j7 t =
    ∑ k ∈ Finset.Icc (-3 : ℤ) 4,
     iteratedDeriv 2 (fun u => WV (u - (k : ℝ)) * WV (u - s - (k : ℝ))) t := by
   have hd1 : deriv j7 = fun u => ∑ k ∈ Finset.Icc (-3 : ℤ) 4,
     deriv (fun w => WV (w - (k : ℝ)) * WV (w - s - (k : ℝ))) u := by
    ext u
    exact deriv_fun_sum fun k _ =>
     (((WW.comp (contDiff_id.sub contDiff_const)).mul
      (WW.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))).differentiable
      (by simp) u)
   rw [iDs, iDo, hd1, deriv_fun_sum]
   ·
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iDs, iDo]
   ·
    intro k _
    have j23 : ContDiff ℝ ∞ (fun w => WV (w - (k : ℝ)) * WV (w - s - (k : ℝ))) :=
     (WW.comp (contDiff_id.sub contDiff_const)).mul
      (WW.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
    have j24 : ContDiff ℝ 1 (deriv (fun w => WV (w - (k : ℝ)) * WV (w - s - (k : ℝ)))) :=
     contDiffOn_univ.mp (j23.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_cast))
    exact j24.differentiable (by simp) t
  rw [j22]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
   ∑ k ∈ Finset.Icc (-3 : ℤ) 4,
      |iteratedDeriv 2 (fun u => WV (u - (k : ℝ)) * WV (u - s - (k : ℝ))) t|
    ≤ ∑ _k ∈ Finset.Icc (-3 : ℤ) 4, (4 * B ^ 2) := by
     refine Finset.sum_le_sum fun k _ => ?_
     set f1 : ℝ → ℝ := fun u => WV (u - (k : ℝ))
     set f2 : ℝ → ℝ := fun u => WV (u - s - (k : ℝ))
     have hf1 : ContDiff ℝ ∞ f1 := WW.comp (contDiff_id.sub contDiff_const)
     have hf2 : ContDiff ℝ ∞ f2 := WW.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
     have j25 : iteratedDeriv 2 (fun u => f1 u * f2 u) t =
       iteratedDeriv 2 f1 t * f2 t + 2 * (deriv f1 t * deriv f2 t) + f1 t * iteratedDeriv 2 f2 t := by
      have j26 : deriv (fun u => f1 u * f2 u) = fun u => deriv f1 u * f2 u + f1 u * deriv f2 u := by
       ext u; exact deriv_mul (hf1.differentiable (by simp) u) (hf2.differentiable (by simp) u)
      rw [iDs, iDo, j26]
      have j27 : ContDiff ℝ 1 (deriv f1) :=
       contDiffOn_univ.mp (hf1.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_cast))
      have j28 : ContDiff ℝ 1 (deriv f2) :=
       contDiffOn_univ.mp (hf2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_cast))
      have h1d : DifferentiableAt ℝ (deriv f1) t := j27.differentiable (by simp) t
      have h2d : DifferentiableAt ℝ (deriv f2) t := j28.differentiable (by simp) t
      have h1' : HasDerivAt (fun u => deriv f1 u * f2 u)
        (deriv (deriv f1) t * f2 t + deriv f1 t * deriv f2 t) t :=
       h1d.hasDerivAt.mul (hf2.differentiable (by simp) t).hasDerivAt
      have h2' : HasDerivAt (fun u => f1 u * deriv f2 u)
        (deriv f1 t * deriv f2 t + f1 t * deriv (deriv f2) t) t :=
       (hf1.differentiable (by simp) t).hasDerivAt.mul h2d.hasDerivAt
      rw [(h1'.fun_add h2').deriv, iDs, iDo,
       iDs, iDo]; ring
     have j29 : deriv f1 t = deriv WV (t - (k : ℝ)) := by
      simpa [f1] using deriv_comp_sub_const (f := WV) (k : ℝ) t
     have j30 : deriv f2 t = deriv WV (t - s - (k : ℝ)) := by
      have heq : f2 = fun u => WV (u - (s + (k : ℝ))) := by ext u; simp [f2, sub_sub]
      rw [heq]; simpa [sub_sub] using deriv_comp_sub_const (f := WV) (s + (k : ℝ)) t
     have j31 : iteratedDeriv 2 f1 t = iteratedDeriv 2 WV (t - (k : ℝ)) := by
      rw [iDs, iDo, iDs, iDo]
      have h1 : deriv f1 = fun u => deriv WV (u - (k : ℝ)) := funext fun u => by
       simpa [f1] using deriv_comp_sub_const (f := WV) (k : ℝ) u
      rw [h1]; simpa using deriv_comp_sub_const (f := deriv WV) (k : ℝ) t
     have j32 : iteratedDeriv 2 f2 t = iteratedDeriv 2 WV (t - s - (k : ℝ)) := by
      rw [iDs, iDo, iDs, iDo]
      have h1 : deriv f2 = fun u => deriv WV (u - (s + (k : ℝ))) := funext fun u => by
       have heq : f2 = fun w => WV (w - (s + (k : ℝ))) := by ext w; simp [f2, sub_sub]
       rw [heq]; simpa using deriv_comp_sub_const (f := WV) (s + (k : ℝ)) u
      rw [h1]; simpa [sub_sub] using deriv_comp_sub_const (f := deriv WV) (s + (k : ℝ)) t
     rw [j25, j29, j30, j31, j32]
     have htri := (aAd
      (iteratedDeriv 2 WV (t - (k : ℝ)) * f2 t +
       2 * (deriv WV (t - (k : ℝ)) * deriv WV (t - s - (k : ℝ))))
      (f1 t * iteratedDeriv 2 WV (t - s - (k : ℝ)))).trans
      (add_le_add (aAd _ _) le_rfl)
     have t1 : |iteratedDeriv 2 WV (t - (k : ℝ)) * f2 t| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB2 _) (hB0 _) (aN _) (by positivity)
     have t2 : |2 * (deriv WV (t - (k : ℝ)) * deriv WV (t - s - (k : ℝ)))| ≤ 2 * B ^ 2 := by
      rw [abs_mul, abs_mul, aOp (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul (hB1' (t - (k : ℝ))) (hB1' (t - s - (k : ℝ))) (aN _) (by positivity)
      nlinarith [sq B]
     have t3 : |f1 t * iteratedDeriv 2 WV (t - s - (k : ℝ))| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB0 _) (hB2 _) (aN _) (by positivity)
     linarith
   _ = 32 * B ^ 2 := by simp [Int.card_Icc]; ring
 have j33 : ∀ m : ℤ, ‖c m‖ ≤ (24 * B ^ 2 + 5) / (1 + (m : ℝ) ^ 2) := by
  intro m
  by_cases hm0 : m = 0
  ·
   rw [hm0]; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one]
   have h1 : ‖c 0‖ ≤ 5 := by
    simp only [c, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (nI _).trans ?_
    have hle : (∫ x in Ioc (0 : ℝ) 1, ‖fourier (-(0 : ℤ)) (x : AddCircle (1 - 0 : ℝ)) • g x‖) ≤
      ∫ _x in Ioc (0 : ℝ) 1, (5 : ℝ) := by
     refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ => ?_
     ·
      exact (((map_continuous (fourier (-(0 : ℤ)))).comp (AddCircle.continuous_mk' _)).smul
       (cR.comp j10.continuous)).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
     ·
      rw [norm_smul, fourier_apply, cNc, one_mul, cNr, rNa,
       aOn (Y5 x s)]
      exact Y6 x s
    refine hle.trans ?_
    simp [Real.volume_Ioc]
   nlinarith [sN B]
  ·
   have j34 : Continuous g' := cR.comp j14.continuous
   have h1 := fourierCoeffOn_of_hasDerivAt (a := (0 : ℝ)) (b := 1) zLt hm0
    (fun x _ => j15 x) (j34.intervalIntegrable (μ := volume) 0 1)
   have h2 := fourierCoeffOn_of_hasDerivAt (a := (0 : ℝ)) (b := 1) zLt hm0
    (fun x _ => j16 x) (j17.intervalIntegrable (μ := volume) 0 1)
   have j35 : g 1 - g 0 = 0 := by
    have := j12 0; rw [zero_add] at this; rw [this, sub_self]
   have j36 : g' 1 - g' 0 = 0 := by
    have := j13 0; rw [zero_add] at this; rw [this, sub_self]
   simp only [j35, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at h1
   simp only [j36, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at h2
   have j37 : c m = (1 / (-2 * π * I * (m : ℂ))) ^ 2 * fourierCoeffOn zLt g'' m := by
    change fourierCoeffOn zLt g m = _
    rw [h1, h2]; ring
   have j38 : ‖fourierCoeffOn zLt g'' m‖ ≤ 32 * B ^ 2 := by
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, intervalIntegral.integral_of_le zero_le_one]
    refine (nI _).trans ?_
    have hle : (∫ x in Ioc (0 : ℝ) 1, ‖fourier (-m) (x : AddCircle (1 : ℝ)) • g'' x‖) ≤
      ∫ _x in Ioc (0 : ℝ) 1, (32 * B ^ 2 : ℝ) := by
     refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx => ?_
     ·
      exact (((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' _)).smul
       j17).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
     ·
      rw [norm_smul, fourier_apply, cNc, one_mul]
      exact j19 x ⟨hx.1.le, hx.2⟩
    refine hle.trans ?_
    simp [Real.volume_Ioc]
   have j39 : ‖(1 / (-2 * π * I * (m : ℂ))) ^ 2‖ = 1 / (4 * π ^ 2 * (m : ℝ) ^ 2) := by
    rw [norm_pow, norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_neg,
     Complex.norm_ofNat, cNr, rNa, aOp Real.pi_pos,
     Complex.norm_I, mul_one, Complex.norm_intCast, div_pow, one_pow, mul_pow, mul_pow,
     sq_abs]
    norm_num
   have j40 : ‖c m‖ ≤ 32 * B ^ 2 / (4 * π ^ 2 * (m : ℝ) ^ 2) := by
    rw [j37, norm_mul, j39]
    have := mL j38 (by positivity : (0 : ℝ) ≤ 1 / (4 * π ^ 2 * (m : ℝ) ^ 2))
    refine this.trans (lEq ?_); ring
   have j41 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    have hm1r : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm1
    rw [← sq_abs (m : ℝ)]; nlinarith [aN (m : ℝ)]
   have j42 : (3 : ℝ) < π := Real.pi_gt_three
   have hden : 4 * (1 + (m : ℝ) ^ 2) ≤ 4 * π ^ 2 * (m : ℝ) ^ 2 := by
    have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith
    nlinarith
   refine j40.trans ?_
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [sN B]
 refine ⟨j33, fun t => ?_⟩
 haveI : Fact (0 < (1 : ℝ)) := ⟨zLt⟩
 let G : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIoc 1 0 g, AddCircle.liftIoc_zero_continuous
   (by have := j12 0; simpa using this.symm)
   (cR.comp j10.continuous).continuousOn⟩
 have j43 : ∀ m : ℤ, fourierCoeff G m = c m := fun m => by
  simp only [c]
  rw [fourierCoeff_eq_intervalIntegral G m 0, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae (Ev fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp only [G, ContinuousMap.coe_mk]
  rw [AddCircle.liftIoc_zero_coe_apply hx, sEq, sEq, fourier_coe_apply, fourier_coe_apply]
  simp [g]
 have j44 : Summable (fourierCoeff G) := by
  have j45 : Summable (fun m : ℤ => (24 * B ^ 2 + 5) / (1 + (m : ℝ) ^ 2)) := by
   simpa [div_eq_mul_inv] using Y7.mul_left (24 * B ^ 2 + 5)
  exact Summable.of_norm_bounded j45 fun m => by rw [j43 m]; exact j33 m
 have hpt := has_pointwise_sum_fourier_series_of_summable j44 (t : AddCircle (1 : ℝ))
 have hGt : G (t : AddCircle (1 : ℝ)) = (Y1 t s : ℂ) := by
  set u : ℝ := t - (⌊t⌋ : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have j46 : (t : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
   have h1 : t = u + (⌊t⌋ : ℤ) • (1 : ℝ) := by simp [u]
   rw [h1, QuotientAddGroup.mk_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hgu : g u = g t := by
   have := j12.int_mul ⌊t⌋ u
   have h1 : u + (⌊t⌋ : ℝ) * 1 = t := by simp [u]
   rw [h1] at this; exact this.symm
  rw [j46, show (Y1 t s : ℂ) = g t from rfl, ← hgu]
  by_cases h0 : u = 0
  ·
   rw [h0]
   have h01 : (0 : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa using (AddCircle.coe_add_period (1 : ℝ) 0).symm
   rw [show ((0 : ℝ) : AddCircle (1 : ℝ)) = (0 : AddCircle (1 : ℝ)) from rfl, h01]
   have j47 := AddCircle.liftIoc_zero_coe_apply (p := (1 : ℝ)) (f := g) (x := (1 : ℝ))
    ⟨zLt, le_rfl⟩
   have h10 : g 1 = g 0 := by simpa using j12 0
   simpa [G, h10] using j47
  ·
   have j48 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
   simpa [G] using AddCircle.liftIoc_zero_coe_apply (p := (1 : ℝ)) (f := g) ⟨j48, hu1.le⟩
 rw [hGt] at hpt
 convert hpt using 1
 ext m
 rw [j43 m, sEq, fourier_coe_apply, rFc]
 congr 2; push_cast; ring
def Yb (M : ℝ) (k : ℤ) (f : SchwartzMap R2 ℂ) (x : R2) : ℂ :=
 𝓕⁻ (fun ξ : R2 => (WV (M * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x
lemma Yc (M : ℝ) (k : ℤ) (f : SchwartzMap R2 ℂ) : Continuous (Yb M k f) := by
 have j0 : Integrable (fun ξ : R2 => (WV (M * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) volume := by
  refine (WQ f).norm.mono' ?_ (Ev fun ξ => ?_)
  ·
   exact (cR.comp (WW.continuous.comp
    ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).aestronglyMeasurable.mul
    (WR f).aestronglyMeasurable
  ·
   rw [norm_mul, cNr, rNa, aOn (WX _)]
   exact mul_le_of_le_one_left (nN _) (WY _)
 change Continuous (𝓕⁻ _)
 rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 j0)]
 exact bCc _
lemma Yd (δ : ℝ) (j : ℕ) (k : ℤ) :
  Continuous (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))) := by
 rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 (W9 δ j k))]
 exact bCc _
set_option maxHeartbeats 800000 in
lemma Ye :
  ∃ Csq : ℝ, 0 < Csq ∧ ∀ (M : ℝ) (idx : Finset ℤ) (f : SchwartzMap R2 ℂ),
   eLpNorm (fun x : R2 => ∑ k ∈ idx, ‖Yb M k f x‖ ^ 2) 2 volume ≤
    ENNReal.ofReal Csq * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
 obtain ⟨Cψ, hCψ, hψ_exp⟩ := Ya
 refine ⟨4 * Cψ, by positivity, fun M idx f => ?_⟩
 obtain ⟨Mf, hMf, hFb⟩ := WS f
 have j0 : Integrable (𝓕 (f : R2 → ℂ)) volume := WQ f
 have j1 : Continuous (𝓕 (f : R2 → ℂ)) := WR f
 let Ff : R2 → ℂ := 𝓕 (f : R2 → ℂ)
 let j2 : R2 → ℂ := fun w => starRingEnd ℂ (Ff (-w))
 have j3 : Integrable j2 volume := Y9 j0
 have j4 : Integrable (fun ζ : R2 => ∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖) volume := by
  have j5 : Integrable (fun w : R2 => ‖Ff (-w)‖) volume :=
   ((Measure.measurePreserving_neg (volume : Measure R2)).integrable_comp_emb
    (MeasurableEquiv.neg R2).measurableEmbedding).2 j0.norm
  have hc := j0.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) j5
  convert hc using 1; ext ζ
  change (∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖) = ∫ η : R2, ‖Ff η‖ * ‖Ff (-(ζ - η))‖
  congr 1; ext η; rw [neg_sub]
 have j6 : ∀ ζ : R2, (∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖) ≤ Mf * ∫ η : R2, ‖Ff η‖ := by
  intro ζ
  have h1 : (∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖) ≤ ∫ η : R2, Mf * ‖Ff η‖ := by
   refine integral_mono ?_ (j0.norm.const_mul Mf) fun η => ?_
   ·
    refine (j0.norm.const_mul Mf).mono' ?_ (Ev fun η => ?_)
    · exact (j1.norm.mul (j1.comp (cId.sub cC)).norm).aestronglyMeasurable
    ·
     rw [rNa, aOn (mN (nN _) (nN _)), mul_comm]
     exact mR (hFb _) (nN _)
   · rw [mul_comm]; exact mR (hFb _) (nN _)
  exact h1.trans (lEq (integral_const_mul _ _))
 let hk : ℤ → R2 → ℂ := fun k ξ => (WV (M * ξ 1 - (k : ℝ)) : ℂ) * Ff ξ
 have j7 : ∀ k : ℤ, Integrable (hk k) volume := fun k => by
  refine j0.norm.mono' ?_ (Ev fun ξ => ?_)
  ·
   exact (cR.comp (WW.continuous.comp
    ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).aestronglyMeasurable.mul
    j1.aestronglyMeasurable
  ·
   simp only [hk, norm_mul, cNr, rNa, aOn (WX _)]
   exact mul_le_of_le_one_left (nN _) (WY _)
 let Ak : ℤ → R2 → ℂ := fun k ζ => ∫ η : R2, hk k η * starRingEnd ℂ (hk k (η - ζ))
 have j8 : ∀ (k : ℤ) (x : R2), 𝓕⁻ (Ak k) x = ((‖Yb M k f x‖ ^ 2 : ℝ) : ℂ) := fun k x => by
  have j9 : Integrable (fun w : R2 => starRingEnd ℂ (hk k (-w))) volume :=
   Y9 (j7 k)
  have heq : Ak k = fun ζ => ∫ η : R2, hk k η * (fun w => starRingEnd ℂ (hk k (-w))) (ζ - η) := by
   ext ζ; simp only [Ak, neg_sub]
  rw [heq, WM (j7 k) j9 x, WN (hk k) x]
  change Yb M k f x * starRingEnd ℂ (Yb M k f x) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
 let j10 : R2 → ℂ := fun ζ =>
  ∫ η : R2, (Y1 (M * η 1) (M * ζ 1) : ℂ) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))
 have j11 : ∀ ζ : R2, HasSum (fun k : ℤ => Ak k ζ) (j10 ζ) := by
  intro ζ
  have hdom_η : Integrable (fun η : R2 => (5 : ℝ) * (‖Ff η‖ * ‖Ff (η - ζ)‖)) volume := by
   refine (j0.norm.const_mul (5 * Mf)).mono' ?_ (Ev fun η => ?_)
   ·
    exact (cC.mul (j1.norm.mul
     (j1.comp (cId.sub cC)).norm)).aestronglyMeasurable
   ·
    rw [rNa, aOn (by positivity)]
    have := mL (hFb (η - ζ)) (nN (Ff η))
    nlinarith
  have j12 : ∀ k : ℤ, Integrable (fun η : R2 => hk k η * starRingEnd ℂ (hk k (η - ζ))) volume :=
   fun k => by
    refine (j0.norm.const_mul Mf).mono' ?_ (Ev fun η => ?_)
    ·
     have hc : Continuous (hk k) :=
      (cR.comp (WW.continuous.comp
       ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).mul j1
     exact (hc.mul (continuous_conj.comp (hc.comp (cId.sub cC)))).aestronglyMeasurable
    ·
     simp only [hk, norm_mul, map_mul, Complex.conj_ofReal, cNr, rNa,
      aOn (WX _), RCLike.norm_conj]
     have h1 : WV (M * η 1 - (k : ℝ)) * ‖Ff η‖ ≤ ‖Ff η‖ :=
      mul_le_of_le_one_left (nN _) (WY _)
     have h2 : WV (M * (η - ζ) 1 - (k : ℝ)) * ‖Ff (η - ζ)‖ ≤ Mf :=
      (mul_le_of_le_one_left (nN _) (WY _)).trans (hFb _)
     exact (mul_le_mul h1 h2 (mN (WX _) (nN _)) (nN _)).trans
      (lEq (mul_comm _ _))
  have j13 : ∀ η : R2,
    HasSum (fun k : ℤ => hk k η * starRingEnd ℂ (hk k (η - ζ)))
     ((Y1 (M * η 1) (M * ζ 1) : ℂ) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))) := by
   intro η
   have j14 : ∀ k : ℤ, hk k η * starRingEnd ℂ (hk k (η - ζ)) =
     ((WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ)) : ℝ) : ℂ) *
      (Ff η * starRingEnd ℂ (Ff (η - ζ))) := fun k => by
    simp only [hk, map_mul, Complex.conj_ofReal, PiLp.sub_apply]
    push_cast
    have j15 : M * (η 1 - ζ 1) - (k : ℝ) = M * η 1 - M * ζ 1 - (k : ℝ) := by ring
    rw [j15]; ring
   simp_rw [j14]
   have j16 : HasSum (fun k : ℤ =>
     WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ)))
     (Y1 (M * η 1) (M * ζ 1)) := by
    rw [Y3]
    refine (summable_of_ne_finset_zero (s := Finset.Icc (⌊M * η 1⌋ - 2) (⌊M * η 1⌋ + 2)) fun k hnot => ?_).hasSum
    have j17 : M * η 1 - (k : ℝ) ∉ Ioo (-2 : ℝ) 2 := by
     intro hm; apply hnot; rw [Finset.mem_Icc]
     have j18 := Int.floor_le (M * η 1)
     have j19 := Int.lt_floor_add_one (M * η 1)
     have h1 : ⌊M * η 1⌋ - 2 < k + 1 := by exact_mod_cast (show ((⌊M * η 1⌋ - 2 : ℤ) : ℝ) < (k : ℝ) + 1 by push_cast; linarith [hm.2])
     have h2 : k < ⌊M * η 1⌋ + 2 + 1 := by exact_mod_cast (show (k : ℝ) < ((⌊M * η 1⌋ + 2 : ℤ) : ℝ) + 1 by push_cast; linarith [hm.1])
     omega
    rw [Y0 j17, zero_mul]
   exact (Complex.ofRealCLM.hasSum j16).mul_right (Ff η * starRingEnd ℂ (Ff (η - ζ)))
  have j20 : Summable (fun k : ℤ => ∫ η : R2, ‖hk k η * starRingEnd ℂ (hk k (η - ζ))‖) := by
   refine summable_of_sum_le (c := ∫ η : R2, (5 : ℝ) * (‖Ff η‖ * ‖Ff (η - ζ)‖))
    (fun k => iNn fun _ => nN _) fun s => ?_
   rw [← integral_finsetSum s fun k _ => (j12 k).norm]
   refine integral_mono (integrable_finsetSum s fun k _ => (j12 k).norm) hdom_η fun η => ?_
   have j21 : ∑ k ∈ s, ‖hk k η * starRingEnd ℂ (hk k (η - ζ))‖ ≤
     Y1 (M * η 1) (M * ζ 1) * (‖Ff η‖ * ‖Ff (η - ζ)‖) := by
    have j22 : ∀ k : ℤ, ‖hk k η * starRingEnd ℂ (hk k (η - ζ))‖ =
      (WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ))) *
       (‖Ff η‖ * ‖Ff (η - ζ)‖) := fun k => by
     simp only [hk, norm_mul, map_mul, Complex.conj_ofReal, cNr, rNa,
      aOn (WX _), RCLike.norm_conj, PiLp.sub_apply]
     have j15 : M * (η 1 - ζ 1) - (k : ℝ) = M * η 1 - M * ζ 1 - (k : ℝ) := by ring
     rw [j15]; ring
    simp_rw [j22, ← Finset.sum_mul]
    refine mR ?_ (mN (nN _) (nN _))
    rw [Y2 (S := s ∪ Finset.Icc (⌊M * η 1⌋ - 2) (⌊M * η 1⌋ + 2))
     Finset.subset_union_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
     mN (WX _) (WX _)
   exact j21.trans (mR (Y6 _ _)
    (mN (nN _) (nN _)))
  have j23 := hasSum_integral_of_summable_integral_norm j12 j20
  have j24 : ∀ η : R2,
    (∑' k : ℤ, hk k η * starRingEnd ℂ (hk k (η - ζ))) =
     (Y1 (M * η 1) (M * ζ 1) : ℂ) * (Ff η * starRingEnd ℂ (Ff (η - ζ))) :=
   fun η => (j13 η).tsum_eq
  simp_rw [j24] at j23
  exact j23
 have j25 : AEStronglyMeasurable j10 volume := by
  have j26 : ∀ k : ℤ, AEStronglyMeasurable (Ak k) volume := fun k => by
   have j9 : Integrable (fun w : R2 => starRingEnd ℂ (hk k (-w))) volume :=
    Y9 (j7 k)
   have heq : Ak k = fun ζ => ∫ η : R2, hk k η * (fun w => starRingEnd ℂ (hk k (-w))) (ζ - η) := by
    ext ζ; simp only [Ak, neg_sub]
   rw [heq]
   exact ((j7 k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) j9).aestronglyMeasurable
  have j27 : ∀ ζ : R2, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Ak k ζ)
    atTop (𝓝 (j10 ζ)) := by
   intro ζ
   have hhs := j11 ζ
   rw [HasSum] at hhs
   refine hhs.comp ?_
   change Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop
   rw [Filter.tendsto_atTop]
   intro s
   refine Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun n hn k hk => ?_⟩
   rw [Finset.mem_Icc]
   exact Y8 k ((Finset.le_sup (f := Int.natAbs) hk).trans hn)
  exact aestronglyMeasurable_of_tendsto_ae atTop
   (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => j26 k)
   (Ev j27)
 have j28 : ∀ ζ : R2, ‖j10 ζ‖ ≤ 5 * ∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖ := fun ζ => by
  refine (nI _).trans ?_
  have hdom_η : Integrable (fun η : R2 => (5 : ℝ) * (‖Ff η‖ * ‖Ff (η - ζ)‖)) volume := by
   refine (j0.norm.const_mul (5 * Mf)).mono' ?_ (Ev fun η => ?_)
   ·
    exact (cC.mul (j1.norm.mul
     (j1.comp (cId.sub cC)).norm)).aestronglyMeasurable
   ·
    rw [rNa, aOn (by positivity)]
    have := mL (hFb (η - ζ)) (nN (Ff η))
    nlinarith
  have hle : (∫ η : R2, ‖(Y1 (M * η 1) (M * ζ 1) : ℂ) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))‖) ≤
    ∫ η : R2, 5 * (‖Ff η‖ * ‖Ff (η - ζ)‖) := by
   refine integral_mono ?_ hdom_η fun η => ?_
   ·
    refine hdom_η.mono' ?_ (Ev fun η => ?_)
    ·
     have j29 : ∀ η' : R2, Tendsto (fun N : ℕ =>
       ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), hk k η' * starRingEnd ℂ (hk k (η' - ζ)))
       atTop (𝓝 ((Y1 (M * η' 1) (M * ζ 1) : ℂ) * (Ff η' * starRingEnd ℂ (Ff (η' - ζ))))) := by
      intro η'
      have hhs : HasSum (fun k : ℤ => hk k η' * starRingEnd ℂ (hk k (η' - ζ)))
        ((Y1 (M * η' 1) (M * ζ 1) : ℂ) * (Ff η' * starRingEnd ℂ (Ff (η' - ζ)))) := by
       have j14 : ∀ k : ℤ, hk k η' * starRingEnd ℂ (hk k (η' - ζ)) =
         ((WV (M * η' 1 - (k : ℝ)) * WV (M * η' 1 - M * ζ 1 - (k : ℝ)) : ℝ) : ℂ) *
          (Ff η' * starRingEnd ℂ (Ff (η' - ζ))) := fun k => by
        simp only [hk, map_mul, Complex.conj_ofReal, PiLp.sub_apply]
        push_cast
        have j15 : M * (η' 1 - ζ 1) - (k : ℝ) = M * η' 1 - M * ζ 1 - (k : ℝ) := by ring
        rw [j15]; ring
       simp_rw [j14]
       have j16 : HasSum (fun k : ℤ =>
         WV (M * η' 1 - (k : ℝ)) * WV (M * η' 1 - M * ζ 1 - (k : ℝ)))
         (Y1 (M * η' 1) (M * ζ 1)) := by
        rw [Y3]
        refine (summable_of_ne_finset_zero (s := Finset.Icc (⌊M * η' 1⌋ - 2) (⌊M * η' 1⌋ + 2)) fun k hnot => ?_).hasSum
        have j17 : M * η' 1 - (k : ℝ) ∉ Ioo (-2 : ℝ) 2 := by
         intro hm; apply hnot; rw [Finset.mem_Icc]
         have j18 := Int.floor_le (M * η' 1)
         have j19 := Int.lt_floor_add_one (M * η' 1)
         have h1 : ⌊M * η' 1⌋ - 2 < k + 1 := by exact_mod_cast (show ((⌊M * η' 1⌋ - 2 : ℤ) : ℝ) < (k : ℝ) + 1 by push_cast; linarith [hm.2])
         have h2 : k < ⌊M * η' 1⌋ + 2 + 1 := by exact_mod_cast (show (k : ℝ) < ((⌊M * η' 1⌋ + 2 : ℤ) : ℝ) + 1 by push_cast; linarith [hm.1])
         omega
        rw [Y0 j17, zero_mul]
       exact (Complex.ofRealCLM.hasSum j16).mul_right _
      rw [HasSum] at hhs
      refine hhs.comp ?_
      change Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop
      rw [Filter.tendsto_atTop]
      intro s
      refine Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun n hn k hk => ?_⟩
      rw [Finset.mem_Icc]
      exact Y8 k ((Finset.le_sup (f := Int.natAbs) hk).trans hn)
     have j30 : AEStronglyMeasurable (fun η' : R2 =>
       (Y1 (M * η' 1) (M * ζ 1) : ℂ) * (Ff η' * starRingEnd ℂ (Ff (η' - ζ)))) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => by
       have hc : Continuous (hk k) :=
        (cR.comp (WW.continuous.comp
         ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).mul j1
       exact (hc.mul (continuous_conj.comp (hc.comp (cId.sub cC)))).aestronglyMeasurable)
       (Ev j29)
     exact j30.norm
    ·
     rw [rNa, aOn (nN _), norm_mul, norm_mul,
      cNr, rNa, aOn (Y5 _ _), RCLike.norm_conj]
     exact mR (Y6 _ _) (mN (nN _) (nN _))
   ·
    rw [norm_mul, norm_mul, cNr, rNa,
     aOn (Y5 _ _), RCLike.norm_conj]
    exact mR (Y6 _ _) (mN (nN _) (nN _))
  exact hle.trans (lEq (integral_const_mul _ _))
 have j31 : Integrable j10 volume :=
  (j4.const_mul 5).mono' j25 (Ev j28)
 have j32 : MemLp j10 2 volume :=
  WT j31
   (mN (by positivity) (mN hMf (iNn fun _ => nN _)))
   fun ζ => (j28 ζ).trans (mL (j6 ζ) (by positivity))
 have j33 : ∀ x : R2,
   ∑ k ∈ idx, ‖Yb M k f x‖ ^ 2 ≤ ‖𝓕⁻ j10 x‖ := by
  intro x
  have j34 : ∀ k : ℤ, Integrable (fun ζ : R2 => 𝐞 (inner ℝ ζ x) • Ak k ζ) volume := fun k => by
   have j9 : Integrable (fun w : R2 => starRingEnd ℂ (hk k (-w))) volume :=
    Y9 (j7 k)
   have heq : Ak k = fun ζ => ∫ η : R2, hk k η * (fun w => starRingEnd ℂ (hk k (-w))) (ζ - η) := by
    ext ζ; simp only [Ak, neg_sub]
   have hi : Integrable (Ak k) volume := by
    rw [heq]; exact (j7 k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) j9
   refine hi.norm.mono' ?_ (Ev fun ζ => by
    rw [Csm, sEq, norm_mul, cNc, one_mul])
   have j35 : Continuous (fun ζ : R2 => Complex.exp (↑(2 * π * inner ℝ ζ x) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cId.inner cC))).mul cC)
   have j36 : (fun ζ : R2 => 𝐞 (inner ℝ ζ x) • Ak k ζ) =
     fun ζ => Complex.exp (↑(2 * π * inner ℝ ζ x) * I) * Ak k ζ := by
    ext ζ; simp [Csm, sEq, rFc]
   rw [j36]; exact j35.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have j37 : Summable (fun k : ℤ => ∫ ζ : R2, ‖𝐞 (inner ℝ ζ x) • Ak k ζ‖) := by
   refine summable_of_sum_le (c := 5 * ∫ ζ : R2, ∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖)
    (fun k => iNn fun _ => nN _) fun s => ?_
   rw [← integral_finsetSum s fun k _ => (j34 k).norm, ← integral_const_mul]
   refine integral_mono (integrable_finsetSum s fun k _ => (j34 k).norm)
    (j4.const_mul 5) fun ζ => ?_
   have j38 : ∀ k : ℤ, ‖𝐞 (inner ℝ ζ x) • Ak k ζ‖ ≤
     ∫ η : R2, (WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ))) *
      (‖Ff η‖ * ‖Ff (η - ζ)‖) := fun k => by
    rw [Csm, sEq, norm_mul, cNc, one_mul]
    refine (nI _).trans (lEq ?_)
    congr 1; ext η
    simp only [hk, norm_mul, map_mul, Complex.conj_ofReal, cNr, rNa,
     aOn (WX _), RCLike.norm_conj, PiLp.sub_apply]
    have j15 : M * (η 1 - ζ 1) - (k : ℝ) = M * η 1 - M * ζ 1 - (k : ℝ) := by ring
    rw [j15]; ring
   refine (Finset.sum_le_sum fun k _ => j38 k).trans ?_
   have hint_η : ∀ k : ℤ, Integrable (fun η : R2 =>
     (WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ))) *
      (‖Ff η‖ * ‖Ff (η - ζ)‖)) volume := fun k => by
    refine (j0.norm.const_mul Mf).mono' ?_ (Ev fun η => ?_)
    ·
     have hc1 : Continuous (fun η : R2 => WV (M * η 1 - (k : ℝ))) :=
      WW.continuous.comp ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC)
     have hc2 : Continuous (fun η : R2 => WV (M * η 1 - M * ζ 1 - (k : ℝ))) :=
      WW.continuous.comp
       (((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC).sub cC)
     exact ((hc1.mul hc2).mul (j1.norm.mul (j1.comp (cId.sub cC)).norm)).aestronglyMeasurable
    ·
     rw [rNa, aOn (mN (mN (WX _) (WX _))
      (mN (nN _) (nN _)))]
     have hw : WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ)) ≤ 1 := by
      have h1 := WY (M * η 1 - (k : ℝ))
      have h2 := WY (M * η 1 - M * ζ 1 - (k : ℝ))
      nlinarith [WX (M * η 1 - (k : ℝ)), WX (M * η 1 - M * ζ 1 - (k : ℝ))]
     have j39 : ‖Ff η‖ * ‖Ff (η - ζ)‖ ≤ Mf * ‖Ff η‖ := by
      rw [mul_comm]; exact mR (hFb _) (nN _)
     exact (mul_le_of_le_one_left (mN (nN _) (nN _)) hw).trans j39
   rw [← integral_finsetSum s fun k _ => hint_η k, ← integral_const_mul]
   refine integral_mono (integrable_finsetSum s fun k _ => hint_η k)
    ((j0.norm.const_mul (5 * Mf)).mono'
     (cC.mul (j1.norm.mul (j1.comp (cId.sub cC)).norm)).aestronglyMeasurable
     (Ev fun η => by
      rw [rNa, aOn (by positivity)]
      have := mL (hFb (η - ζ)) (nN (Ff η))
      nlinarith))
    fun η => ?_
   rw [← Finset.sum_mul]
   refine mR ?_ (mN (nN _) (nN _))
   have j15 : ∑ k ∈ s, WV (M * η 1 - (k : ℝ)) * WV (M * η 1 - M * ζ 1 - (k : ℝ)) ≤
     Y1 (M * η 1) (M * ζ 1) := by
    rw [Y2 (S := s ∪ Finset.Icc (⌊M * η 1⌋ - 2) (⌊M * η 1⌋ + 2))
     Finset.subset_union_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
     mN (WX _) (WX _)
   exact j15.trans (Y6 _ _)
  have j40 := hasSum_integral_of_summable_integral_norm j34 j37
  have j24 : ∀ ζ : R2, (∑' k : ℤ, 𝐞 (inner ℝ ζ x) • Ak k ζ) = 𝐞 (inner ℝ ζ x) • j10 ζ := fun ζ => by
   have hhs := j11 ζ
   exact ((ContinuousLinearMap.lsmul ℂ ℂ (𝐞 (inner ℝ ζ x) : ℂ)).hasSum hhs).tsum_eq
  simp_rw [j24] at j40
  have j41 : HasSum (fun k : ℤ => ((‖Yb M k f x‖ ^ 2 : ℝ) : ℂ)) (𝓕⁻ j10 x) := by
   have j42 : (fun k : ℤ => ∫ ζ : R2, 𝐞 (inner ℝ ζ x) • Ak k ζ) =
     fun k : ℤ => ((‖Yb M k f x‖ ^ 2 : ℝ) : ℂ) := funext fun k => by
    rw [← rFi, j8 k x]
   rw [j42, ← rFi] at j40
   exact j40
  have hre : (𝓕⁻ j10 x).re = ∑' k : ℤ, ‖Yb M k f x‖ ^ 2 := by
   have h1 := (Complex.reCLM.hasSum j41).tsum_eq
   simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
   exact h1.symm
  have j43 : Summable (fun k : ℤ => ‖Yb M k f x‖ ^ 2) := by
   have h1 := (Complex.reCLM.hasSum j41).summable
   simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
   exact h1
  have j44 : ∑ k ∈ idx, ‖Yb M k f x‖ ^ 2 ≤ (𝓕⁻ j10 x).re := by
   rw [hre]
   exact j43.sum_le_tsum idx fun _ _ => sN _
  exact j44.trans (Complex.re_le_norm _)
 let B : ℤ → R2 → ℂ := fun m ζ =>
  ∫ η : R2, 𝐞 (inner ℝ η (Q0 0 ((m : ℝ) * M))) • (Ff η * starRingEnd ℂ (Ff (η - ζ)))
 have j45 : ∀ m : ℤ, Integrable (B m) volume := fun m => by
  have j46 : Integrable (fun η : R2 => 𝐞 (inner ℝ η (Q0 0 ((m : ℝ) * M))) • Ff η) volume := by
   refine j0.norm.mono' ?_ (Ev fun η => by
    rw [Csm, sEq, norm_mul, cNc, one_mul])
   have j35 : Continuous (fun η : R2 => Complex.exp (↑(2 * π * inner ℝ η (Q0 0 ((m : ℝ) * M))) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cId.inner cC))).mul cC)
   have heq : (fun η : R2 => 𝐞 (inner ℝ η (Q0 0 ((m : ℝ) * M))) • Ff η) =
     fun η => Complex.exp (↑(2 * π * inner ℝ η (Q0 0 ((m : ℝ) * M))) * I) * Ff η := by
    ext η; simp [Csm, sEq, rFc]
   rw [heq]; exact j35.aestronglyMeasurable.mul j1.aestronglyMeasurable
  have heq : B m = fun ζ => ∫ η : R2, (𝐞 (inner ℝ η (Q0 0 ((m : ℝ) * M))) • Ff η) * j2 (ζ - η) := by
   ext ζ; simp only [B, j2, neg_sub, Csm, sEq, mul_assoc]
  rw [heq]
  exact j46.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) j3
 have j47 : ∀ (m : ℤ) (ζ : R2), ‖B m ζ‖ ≤ ∫ η : R2, ‖Ff η‖ * ‖Ff (η - ζ)‖ := fun m ζ => by
  refine (nI _).trans (lEq ?_)
  congr 1; ext η
  rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul, RCLike.norm_conj]
 have j48 : ∀ m : ℤ, MemLp (B m) 2 volume := fun m =>
  WT (j45 m) (mN hMf (iNn fun _ => nN _))
   fun ζ => (j47 m ζ).trans (j6 ζ)
 have j49 : ∀ (m : ℤ) (x : R2),
   𝓕⁻ (B m) x = (f : R2 → ℂ) (x + Q0 0 ((m : ℝ) * M)) * starRingEnd ℂ ((f : R2 → ℂ) x) := by
  intro m x
  let em := Q0 0 ((m : ℝ) * M)
  have j46 : Integrable (fun η : R2 => 𝐞 (inner ℝ η em) • Ff η) volume := by
   refine j0.norm.mono' ?_ (Ev fun η => by
    rw [Csm, sEq, norm_mul, cNc, one_mul])
   have j35 : Continuous (fun η : R2 => Complex.exp (↑(2 * π * inner ℝ η em) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cId.inner cC))).mul cC)
   have heq : (fun η : R2 => 𝐞 (inner ℝ η em) • Ff η) =
     fun η => Complex.exp (↑(2 * π * inner ℝ η em) * I) * Ff η := by
    ext η; simp [Csm, sEq, rFc]
   rw [heq]; exact j35.aestronglyMeasurable.mul j1.aestronglyMeasurable
  have heq : B m = fun ζ => ∫ η : R2, (𝐞 (inner ℝ η em) • Ff η) * j2 (ζ - η) := by
   ext ζ; simp only [B, j2, em, neg_sub, Csm, sEq, mul_assoc]
  rw [heq, WM j46 j3 x, WN Ff x]
  have j50 : ∀ y : R2, 𝓕⁻ Ff y = (f : R2 → ℂ) y := fun y => by
   have h1 : Ff = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
    ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
   have h2 : 𝓕⁻ ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) y = ((𝓕⁻ (𝓕 f) : SchwartzMap R2 ℂ) : R2 → ℂ) y := by
    rw [SchwartzMap.fourierInv_coe]
   rw [h1, h2, FourierPair.fourierInv_fourier_eq]
  have j51 : 𝓕⁻ (fun η : R2 => 𝐞 (inner ℝ η em) • Ff η) x = 𝓕⁻ Ff (x + em) := by
   rw [rFi, rFi]
   congr 1; ext η
   rw [smul_smul, ← AddChar.map_add_eq_mul, ← inner_add_right]
  rw [j51, j50 (x + em), j50 x]
 have j52 : ∀ m : ℤ, eLpNorm (B m) 2 volume ≤ (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
  intro m
  let em := Q0 0 ((m : ℝ) * M)
  have j53 : (eLpNorm (B m) 2 volume) ^ (2 : ℝ) ≤ (eLpNorm (f : R2 → ℂ) 4 volume) ^ (4 : ℝ) := by
   rw [← Qt (j45 m) (j48 m),
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
   have j54 : (2 : ENNReal).toReal = 2 := by norm_num
   have j55 : (4 : ENNReal).toReal = 4 := by norm_num
   rw [j54, j55, one_div, one_div, ← eRm, ← eRm,
    inv_mul_cancel₀ (by norm_num), inv_mul_cancel₀ (by norm_num),
    eRo, eRo]
   have hpt : ∀ x : R2, ‖𝓕⁻ (B m) x‖ₑ ^ (2 : ℝ) ≤
     ((‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ)) + (‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ))) / 2 := fun x => by
    rw [j49 m x, eNn]
    set a : ℝ := ‖(f : R2 → ℂ) (x + em)‖
    set b : ℝ := ‖(f : R2 → ℂ) x‖
    have ha : 0 ≤ a := nN _
    have hb : 0 ≤ b := nN _
    have h1 : ‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (a ^ 4) := by
     rw [eNn, ← oRc, cNn,
      oRr ha (by norm_num)]; norm_cast
    have h2 : ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (b ^ 4) := by
     rw [eNn, ← oRc, cNn,
      oRr hb (by norm_num)]; norm_cast
    have h3 : (‖(f : R2 → ℂ) (x + em) * starRingEnd ℂ ((f : R2 → ℂ) x)‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
      ENNReal.ofReal (a ^ 2 * b ^ 2) := by
     rw [← oRc, cNn, norm_mul, RCLike.norm_conj,
      oRr (mN ha hb) (by norm_num), Real.rpow_two, mul_pow]
    rw [h1, h2, h3, ← eOa (by positivity) (by positivity),
     show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
     ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact oRl (by nlinarith [sN (a ^ 2 - b ^ 2)])
   have j56 : AEMeasurable (fun x : R2 => ‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ)) volume :=
    ((f.continuous.comp (cId.add cC)).aestronglyMeasurable.enorm.pow_const (4 : ℝ))
   have j57 : AEMeasurable (fun x : R2 => ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ)) volume :=
    f.continuous.aestronglyMeasurable.enorm.pow_const (4 : ℝ)
   have j58 : (∫⁻ x : R2, ‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ)) =
     ∫⁻ x : R2, ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ) :=
    (measurePreserving_add_right (volume : Measure R2) em).lintegral_comp_emb
     (MeasurableEquiv.addRight em).measurableEmbedding (fun x => ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ))
   have j59 : AEMeasurable (fun x : R2 => ‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ) +
     ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ)) volume := j56.add j57
   calc
    ∫⁻ x : R2, ‖𝓕⁻ (B m) x‖ₑ ^ (2 : ℝ)
     ≤ ∫⁻ x : R2, (‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ) + ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ)) / 2 :=
      lintegral_mono hpt
    _ = (∫⁻ x : R2, (‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ) + ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ))) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const'' _ j59]
    _ = ((∫⁻ x : R2, ‖(f : R2 → ℂ) (x + em)‖ₑ ^ (4 : ℝ)) +
       (∫⁻ x : R2, ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ))) / 2 := by
      rw [lintegral_add_left' j56]
    _ = ∫⁻ x : R2, ‖(f : R2 → ℂ) x‖ₑ ^ (4 : ℝ) := by
      rw [j58, ← two_mul, div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc,
       ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have j60 := eRp j53 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← eRm, ← eRm, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
   show (4 : ℝ) * (1 / 2) = 2 by norm_num, eRo] at j60
 have j61 : ∀ ζ : R2,
   ‖j10 ζ‖ₑ ≤ ∑' m : ℤ, ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ := by
  intro ζ
  obtain ⟨hc_bd, hc_sum⟩ := hψ_exp (M * ζ 1)
  set c : ℤ → ℂ := fun m => fourierCoeffOn zLt (fun t => (Y1 t (M * ζ 1) : ℂ)) m
  have j12 : ∀ m : ℤ, Integrable (fun η : R2 =>
    (c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))) volume := fun m => by
   refine (j0.norm.const_mul (‖c m‖ * Mf)).mono' ?_ (Ev fun η => ?_)
   ·
    have j35 : Continuous (fun η : R2 => Complex.exp (↑(2 * π * ((m : ℝ) * (M * η 1))) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cC.mul (cC.mul
       (PiLp.continuous_apply 2 _ 1))))).mul cC)
    have heq : (fun η : R2 => (c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))) =
      fun η => (c m * Complex.exp (↑(2 * π * ((m : ℝ) * (M * η 1))) * I)) *
       (Ff η * starRingEnd ℂ (Ff (η - ζ))) := by
     ext η; simp [rFc]
    rw [heq]
    exact ((cC.mul j35).mul
     (j1.mul (continuous_conj.comp (j1.comp (cId.sub cC))))).aestronglyMeasurable
   ·
    rw [norm_mul, norm_mul, cNc, mul_one, norm_mul, RCLike.norm_conj]
    have := mL (hFb (η - ζ)) (nN (Ff η))
    have h1 := mL this (nN (c m))
    linarith [show ‖c m‖ * (‖Ff η‖ * Mf) = ‖c m‖ * Mf * ‖Ff η‖ by ring]
  have j20 : Summable (fun m : ℤ => ∫ η : R2,
    ‖(c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))‖) := by
   have j62 : Summable (fun m : ℤ => (Cψ / (1 + (m : ℝ) ^ 2)) * (Mf * ∫ η : R2, ‖Ff η‖)) := by
    simpa [div_eq_mul_inv, mul_assoc] using (Y7.mul_left Cψ).mul_right (Mf * ∫ η : R2, ‖Ff η‖)
   refine j62.of_nonneg_of_le (fun _ => iNn fun _ => nN _) fun m => ?_
   have j63 : (∫ η : R2, ‖(c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))‖) ≤
     ∫ η : R2, (Cψ / (1 + (m : ℝ) ^ 2)) * (Mf * ‖Ff η‖) := by
    refine integral_mono (j12 m).norm (j0.norm.const_mul _ |>.const_mul _) fun η => ?_
    rw [norm_mul, norm_mul, cNc, mul_one, norm_mul, RCLike.norm_conj]
    have h1 : ‖Ff η‖ * ‖Ff (η - ζ)‖ ≤ Mf * ‖Ff η‖ := by
     rw [mul_comm]; exact mR (hFb _) (nN _)
    exact mul_le_mul (hc_bd m) h1 (by positivity) (by positivity)
   refine j63.trans (lEq ?_)
   rw [integral_const_mul, integral_const_mul]
  have hhs_ζ := hasSum_integral_of_summable_integral_norm j12 j20
  have j24 : ∀ η : R2,
    (∑' m : ℤ, (c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))) =
     (Y1 (M * η 1) (M * ζ 1) : ℂ) * (Ff η * starRingEnd ℂ (Ff (η - ζ))) := fun η =>
   ((hc_sum (M * η 1)).mul_right _).tsum_eq
  simp_rw [j24] at hhs_ζ
  have j14 : ∀ m : ℤ, (∫ η : R2,
    (c m * 𝐞 ((m : ℝ) * (M * η 1))) * (Ff η * starRingEnd ℂ (Ff (η - ζ)))) = c m * B m ζ := fun m => by
   simp only [B, ← integral_const_mul]
   congr 1; ext η
   have j64 : inner ℝ η (Q0 0 ((m : ℝ) * M)) = (m : ℝ) * (M * η 1) := by
    rw [Q4, Q1, mk2_apply_one]; ring
   rw [j64, Csm, sEq]; ring
  simp_rw [j14] at hhs_ζ
  have j65 : Summable (fun m : ℤ => ‖c m * B m ζ‖) := by
   refine j20.of_nonneg_of_le (fun _ => nN _) fun m => ?_
   rw [← j14 m]; exact nI _
  have j66 : Summable (fun m : ℤ => (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖) := by
   refine ((Y7.mul_left Cψ).mul_right (Mf * ∫ η : R2, ‖Ff η‖)).of_nonneg_of_le
    (fun _ => by positivity) fun m => ?_
   have hle := (j47 m ζ).trans (j6 ζ)
   have := mL hle (by positivity : 0 ≤ Cψ / (1 + (m : ℝ) ^ 2))
   simpa [div_eq_mul_inv, mul_assoc] using this
  have j67 : ‖j10 ζ‖ ≤ ∑' m : ℤ, (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ := by
   have h1 : ‖j10 ζ‖ ≤ ∑' m : ℤ, ‖c m * B m ζ‖ := by
    have hts : (∑' m : ℤ, c m * B m ζ) = j10 ζ := hhs_ζ.tsum_eq
    rw [← hts]
    exact norm_tsum_le_tsum_norm j65
   refine h1.trans (j65.tsum_le_tsum (fun m => ?_) j66)
   rw [norm_mul]
   exact mR (hc_bd m) (nN _)
  calc
   ‖j10 ζ‖ₑ = ENNReal.ofReal ‖j10 ζ‖ := by
     rw [eNn, ← oRc, cNn]
   _ ≤ ENNReal.ofReal (∑' m : ℤ, (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖) :=
     oRl j67
   _ = ∑' m : ℤ, ENNReal.ofReal ((Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖) :=
     ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) j66
   _ = ∑' m : ℤ, ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ := by
     congr 1; ext m
     rw [oRm (by positivity), eNn, ← oRc, cNn]
 have j68 : ∀ N : ℕ, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ 4 := by
  intro N
  have j69 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 3 / 2 := by
   intro n
   by_cases hn0 : n = 0
   · subst hn0; simp; norm_num
   ·
    have j70 : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 3 / 2 - 1 / (m : ℝ) := by
     intro m hm
     induction m with
     | zero => omega
     | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      ·
       have hm1 : 1 ≤ m := by omega
       have hih := ih hm1
       have j71 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
       rw [j71, Finset.sum_insert (by simp)]
       have j72 : (0 : ℝ) < (m : ℝ) := by positivity
       have j73 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
       have hstep : (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have j74 : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
          1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
         field_simp [j72.ne', j73.ne']; push_cast; ring
        rw [j74]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith
       linarith
    have h1 := j70 n (by omega)
    have h2 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have j75 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℝ) / (1 + (m : ℝ) ^ 2) =
    1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
   have j76 : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc (0 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
   have j77 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
     Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (N : ℤ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
   have j78 : Disjoint ({0} : Finset ℤ) (Finset.Icc (1 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2; omega
   have j79 : Finset.Icc (0 : ℤ) (N : ℤ) = {0} ∪ Finset.Icc (1 : ℤ) (N : ℤ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
   rw [j77, Finset.sum_union j76, j79, Finset.sum_union j78, Finset.sum_singleton]
   have j80 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (-1), (1 : ℝ) / (1 + (m : ℝ) ^ 2) =
     ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun m _ => (-m).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    ·
     intro k hk; refine ⟨-(k : ℤ), ?_, ?_⟩
     · simp only [Finset.mem_Icc] at hk ⊢; omega
     · simp
    ·
     intro m hm; simp only [Finset.mem_Icc] at hm
     have heq : ((-m).toNat : ℝ) = -(m : ℝ) := by
      have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
     rw [heq, neg_sq]
   have j81 : ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) / (1 + (m : ℝ) ^ 2) =
     ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun m _ => m.toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro k hk; refine ⟨(k : ℤ), ?_, by simp⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
    ·
     intro m hm; simp only [Finset.mem_Icc] at hm
     have heq : (m.toNat : ℝ) = (m : ℝ) := by
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
     rw [heq]
   rw [j80, j81]; norm_num; ring
  rw [j75]; linarith [j69 N]
 have j82 : eLpNorm j10 2 volume ≤
   ENNReal.ofReal (4 * Cψ) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
  let S : ℕ → R2 → ℝ := fun N ζ =>
   ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖
  have j83 : ∀ N : ℕ, S N = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (Cψ / (1 + (m : ℝ) ^ 2)) • (fun ζ => ‖B m ζ‖) := fun N => by
   ext ζ; simp only [S, Finset.sum_apply, Pi.smul_apply, sEq]
  have j84 : ∀ N ζ, 0 ≤ S N ζ := fun N ζ =>
   Finset.sum_nonneg fun _ _ => mN (by positivity) (nN _)
  have j85 : ∀ N : ℕ, eLpNorm (S N) 2 volume ≤
    ENNReal.ofReal (4 * Cψ) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
   intro N
   rw [j83 N]
   have j86 : eLpNorm (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
     (Cψ / (1 + (m : ℝ) ^ 2)) • (fun ζ => ‖B m ζ‖)) 2 volume ≤
     ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * eLpNorm (B m) 2 volume := by
    refine (eLpNorm_sum_le (fun m _ => (j45 m).aestronglyMeasurable.norm.const_smul _)
     (by norm_num)).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [eLpNorm_const_smul, rEn (by positivity), eLpNorm_norm]
   calc
    eLpNorm (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
       (Cψ / (1 + (m : ℝ) ^ 2)) • (fun ζ => ‖B m ζ‖)) 2 volume
     ≤ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
       ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) :=
      j86.trans (Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (j52 m))
    _ = (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2))) *
       (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ ENNReal.ofReal (4 * Cψ) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
      refine mul_le_mul' ?_ le_rfl
      rw [← eOs fun _ _ => by positivity]
      apply oRl
      have h1 := j68 N
      have j87 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Cψ / (1 + (m : ℝ) ^ 2) =
        Cψ * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 1 / (1 + (m : ℝ) ^ 2) := by
       rw [Finset.mul_sum]; congr 1; ext m; ring
      rw [j87]; nlinarith
  have j88 : ∀ ζ : R2,
    (∑' m : ℤ, ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ) = ⨆ N : ℕ, ‖S N ζ‖ₑ := by
   intro ζ
   have hSN : ∀ N : ℕ, ‖S N ζ‖ₑ =
     ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ := fun N => by
    rw [rEn (j84 N ζ)]
    simp only [S]
    rw [eOs fun _ _ => by positivity]
    congr 1; ext m
    rw [oRm (by positivity), eNn, ← oRc, cNn]
   simp_rw [hSN]
   apply le_antisymm
   ·
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    set N := s.sup Int.natAbs
    refine lTr ?_ (le_iSup (fun K : ℕ => ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
     ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ) N)
    refine Finset.sum_le_sum_of_subset fun m hm => ?_
    rw [Finset.mem_Icc]
    exact Y8 m (Finset.le_sup (f := Int.natAbs) hm)
   · exact iSup_le fun N => ENNReal.sum_le_tsum _
  have j89 : ∀ ζ : R2, Monotone (fun N : ℕ => ‖S N ζ‖ₑ ^ (2 : ℝ)) := fun ζ n₁ n₂ hn => by
   refine eRp ?_ (by norm_num)
   rw [rEn (j84 n₁ ζ), rEn (j84 n₂ ζ)]
   apply oRl
   exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
    fun _ _ _ => mN (by positivity) (nN _)
  have j90 : (eLpNorm j10 2 volume) ^ (2 : ℝ) ≤
    (ENNReal.ofReal (4 * Cψ) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) ^ (2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   have j91 : ∀ ζ : R2,
     (∑' m : ℤ, ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ) ^ (2 : ℝ) =
      ⨆ N : ℕ, ‖S N ζ‖ₑ ^ (2 : ℝ) := fun ζ => by
    rw [j88 ζ]
    exact (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
     (tendsto_atTop_iSup (fun n₁ n₂ hn => by
      have := j89 ζ hn
      have h2 := eRp this (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← eRm, ← eRm,
       show (2 : ℝ) * (1 / 2) = 1 by norm_num, eRo, eRo] at h2))
     |> tendsto_nhds_unique (tendsto_atTop_iSup (j89 ζ)) |>.symm
   calc
    ∫⁻ ζ : R2, ‖j10 ζ‖ₑ ^ (2 : ℝ)
     ≤ ∫⁻ ζ : R2, (∑' m : ℤ, ENNReal.ofReal (Cψ / (1 + (m : ℝ) ^ 2)) * ‖B m ζ‖ₑ) ^ (2 : ℝ) :=
      lintegral_mono fun ζ => eRp (j61 ζ) (by norm_num)
    _ = ∫⁻ ζ : R2, ⨆ N : ℕ, ‖S N ζ‖ₑ ^ (2 : ℝ) := by simp_rw [j91]
    _ = ⨆ N : ℕ, ∫⁻ ζ : R2, ‖S N ζ‖ₑ ^ (2 : ℝ) :=
      lintegral_iSup' (fun N => by
       have j92 : AEStronglyMeasurable (S N) volume := by
        rw [j83 N]
        exact Finset.aestronglyMeasurable_sum _ fun m _ =>
         (j45 m).aestronglyMeasurable.norm.const_smul _
       exact j92.enorm.pow_const (2 : ℝ)) (Ev j89)
    _ ≤ (ENNReal.ofReal (4 * Cψ) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) ^ (2 : ℝ) := by
      refine iSup_le fun N => ?_
      have h1 := eRp (j85 N) (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
       ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
       eRo] at h1
  have j60 := eRp j90 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← eRm, ← eRm, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
   eRo, eRo] at j60
 have j93 : eLpNorm (fun x : R2 => ∑ k ∈ idx, ‖Yb M k f x‖ ^ 2) 2 volume ≤
   eLpNorm (𝓕⁻ j10) 2 volume := by
  refine eLpNorm_mono_enorm fun x => ?_
  rw [rEn (Finset.sum_nonneg fun _ _ => sN _),
   eNn, ← oRc, cNn]
  exact oRl (j33 x)
 exact j93.trans (by rw [Qt j31 j32]; exact j82)
lemma Yf (δ : ℝ) (j : ℕ) {k : ℤ}
  (hk : k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)) (f : SchwartzMap R2 ℂ) (x : R2) :
  WO δ j k f x = ∫ y : R2,
   𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * Yb (ZI j : ℝ) k f (x - y) := by
 obtain ⟨_, _, hcap⟩ := Wb δ
 have j0 : Integrable (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))) volume := (hcap j k hk).1
 have j1 := WQ f
 let ψ : R2 → ℂ := fun ξ => (WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ
 have hψ_int : Integrable ψ volume := by
  refine j1.norm.mono' ?_ (Ev fun ξ => ?_)
  ·
   exact (cR.comp (WW.continuous.comp
    ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).aestronglyMeasurable.mul
    (WR f).aestronglyMeasurable
  ·
   simp only [ψ, norm_mul, cNr, rNa, aOn (WX _)]
   exact mul_le_of_le_one_left (nN _) (WY _)
 have j2 : Integrable (fun p : R2 × R2 =>
   𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) p.1 * (𝐞 (inner ℝ p.2 (x - p.1)) • ψ p.2))
   (volume.prod volume) := by
  refine (j0.norm.mul_prod hψ_int.norm).mono' ?_ (Ev fun ⟨y, ξ⟩ => ?_)
  ·
   have j3 : Continuous (fun p : R2 × R2 => Complex.exp (↑(2 * π * inner ℝ p.2 (x - p.1)) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cSn.inner (cC.sub cFs)))).mul cC)
   have heq : (fun p : R2 × R2 =>
     𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) p.1 * (𝐞 (inner ℝ p.2 (x - p.1)) • ψ p.2)) =
     fun p => (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) p.1 * ψ p.2) *
      Complex.exp (↑(2 * π * inner ℝ p.2 (x - p.1)) * I) := by
    ext ⟨y, ξ⟩; simp only [Csm, sEq, rFc]; ring
   rw [heq]
   have hψ_cont : Continuous ψ :=
    (cR.comp (WW.continuous.comp
     ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).mul
     (WR f)
   exact (((Yd δ j k).comp cFs).mul
    (hψ_cont.comp cSn)).aestronglyMeasurable.mul j3.aestronglyMeasurable
  · rw [norm_mul, Csm, sEq, norm_mul, cNc, one_mul]
 have j4 : (∫ y : R2, 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * Yb (ZI j : ℝ) k f (x - y)) =
   ∫ y : R2, ∫ ξ : R2,
    𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * (𝐞 (inner ℝ ξ (x - y)) • ψ ξ) := by
  congr 1; ext y
  change 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * 𝓕⁻ ψ (x - y) = _
  rw [rFi (f := ψ), ← integral_const_mul]
 rw [j4, integral_integral_swap j2]
 have j5 : Integrable (𝓕 (fun ξ : R2 => (ZS δ j k ξ : ℂ))) volume := by
  have heq : 𝓕 (fun ξ : R2 => (ZS δ j k ξ : ℂ)) =
    fun x => 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-x) := by
   ext x; rw [rFe, rFi]; congr 1; ext ξ; rw [inner_neg_right]
  rw [heq]
  exact ((Measure.measurePreserving_neg (volume : Measure R2)).integrable_comp_emb
   (MeasurableEquiv.neg R2).measurableEmbedding).2 j0
 have j6 : ∀ ξ : R2, 𝓕 (𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))) ξ = (ZS δ j k ξ : ℂ) := fun ξ =>
  congrFun (Continuous.fourier_fourierInv_eq (cR.comp (ZT δ j k).continuous)
   (W9 δ j k) j5) ξ
 have j7 : (∫ ξ : R2, ∫ y : R2,
    𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * (𝐞 (inner ℝ ξ (x - y)) • ψ ξ)) =
   ∫ ξ : R2, 𝐞 (inner ℝ ξ x) • ((ZS δ j k ξ : ℂ) * ψ ξ) := by
  congr 1; ext ξ
  have j8 : ∀ y : R2,
    𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y * (𝐞 (inner ℝ ξ (x - y)) • ψ ξ) =
     (𝐞 (inner ℝ ξ x) • ψ ξ) * (𝐞 (-inner ℝ y ξ) • 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y) := fun y => by
   simp only [Csm, sEq, rFc, inner_sub_right]
   have j3 : Complex.exp (↑(2 * π * (inner ℝ ξ x - inner ℝ ξ y)) * I) =
     Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * Complex.exp (↑(2 * π * -inner ℝ ξ y) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
   rw [real_inner_comm ξ y, j3]; ring
  simp_rw [j8, integral_const_mul]
  rw [← rFe, j6 ξ]
  simp only [Csm, sEq]; ring
 rw [j7]
 change 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x = _
 rw [rFi]
 congr 1; ext ξ; congr 1
 simp only [ψ]
 by_cases h0 : ZS δ j k ξ = 0
 · simp [h0]
 ·
  have j9 := (WJ h0).2.2.2.2
  have he1 : WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) = 1 :=
   WZ (abs_le.mp j9.le)
  rw [he1, Complex.ofReal_one, one_mul]
lemma Yg (δ : ℝ) :
  ∃ Ckak : ℝ, 0 < Ckak ∧ ∀ (j : ℕ) {h : R2 → ℝ},
   (∀ x, 0 ≤ h x) → Integrable h volume → MemLp h 2 volume →
   eLpNorm (fun z : R2 =>
    (Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
     (fun k => ∫ w : R2,
      ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))) 2 volume ≤
    ENNReal.ofReal (Ckak * √((j : ℝ) + 1)) * eLpNorm h 2 volume := by
 obtain ⟨Cdec, hCdec, hdec⟩ := W8 δ
 refine ⟨Cdec * (16 * Real.exp (2 * π) * 64 * √(3000)), by positivity,
  fun j h hh_nn hh_int hh_L2 => ?_⟩
 set idx := Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)
 have j0 : idx.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
 set L : ℝ := ZK j
 set W : ℝ := ZL j
 have hW : 0 < W := ZM j
 have hWL : W ≤ L := ZP j
 have hL : 0 < L := lt_of_lt_of_le hW hWL
 have hLW : L / W ≤ (2 : ℝ) ^ (j + 1) := by
  rw [div_le_iff₀ hW]
  unfold L W ZK ZL ZI
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j / 2) := by
   have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j / 2) := one_le_pow₀ (by norm_num)
   have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
   nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
  push_cast; linarith
 let Θ : Finset ℝ := idx.image (fun k => ZR j k)
 have hΘ : Θ.Nonempty := j0.image _
 have j1 := WI hW hWL (K := j + 1) hLW hΘ hh_nn hh_int hh_L2
 have hpt : ∀ z : R2,
   idx.sup' j0 (fun k => ∫ w : R2,
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) ≤
   Cdec * Θ.sup' hΘ (fun θ => ∫ w : R2,
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w)) := by
  intro z
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup' j0
   (fun k => ∫ w : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))
  rw [hk₀_eq]
  set θ := ZR j k₀
  have hθ_mem : θ ∈ Θ := Finset.mem_image_of_mem _ hk₀
  have j2 : Integrable (fun w : R2 => h (z - w)) volume :=
   ((volume : Measure R2).measurePreserving_sub_left z).integrable_comp_emb
    (MeasurableEquiv.subLeft z).measurableEmbedding |>.2 hh_int
  have j3 : Integrable (fun w : R2 =>
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w)) volume := by
   refine (j2.norm.const_mul (L * W)⁻¹).mono' ?_ (Ev fun w => ?_)
   ·
    have h0 : Continuous (fun w : R2 => Qc (-θ) w 0) :=
     (PiLp.continuous_apply 2 _ 0).comp (Qc (-θ)).continuous
    have h1 : Continuous (fun w : R2 => Qc (-θ) w 1) :=
     (PiLp.continuous_apply 2 _ 1).comp (Qc (-θ)).continuous
    have hc : Continuous (fun w : R2 =>
      (L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ * (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) :=
     (cC.mul ((cC.add ((cC.mul h0).pow 2)).inv₀
      (fun w => (add_pos_of_pos_of_nonneg zLt (sN _)).ne'))).mul
      ((cC.add ((cC.mul h1).pow 2)).inv₀
      (fun w => (add_pos_of_pos_of_nonneg zLt (sN _)).ne'))
    exact hc.aestronglyMeasurable.mul j2.aestronglyMeasurable
   ·
    rw [rNa, abs_mul, aOn (by positivity)]
    have h1 : (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ ≤ 1 :=
     inv_le_one_of_one_le₀ (by linarith [sN (L⁻¹ * Qc (-θ) w 0)])
    have h2 : (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹ ≤ 1 :=
     inv_le_one_of_one_le₀ (by linarith [sN (W⁻¹ * Qc (-θ) w 1)])
    have h3 : (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ * (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹ ≤ 1 := by
     nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + (L⁻¹ * Qc (-θ) w 0) ^ 2),
      inv_nonneg.mpr (by positivity : 0 ≤ 1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)]
    have j4 : 0 ≤ (L * W)⁻¹ := by positivity
    exact mR (by nlinarith) (aN _)
  have j5 : ∀ w : R2,
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k₀ ξ : ℂ)) (-w)‖ ≤
     Cdec * ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
      (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) := fun w => by
   have hp := hdec j k₀ hk₀ (Qc (-θ) (-w) 0) (Qc (-θ) (-w) 1)
   have j6 : Qc (ZR j k₀) (Q0 (Qc (-θ) (-w) 0) (Qc (-θ) (-w) 1)) = -w := by
    rw [mk2_eta, show ZR j k₀ = θ from rfl, ← Qf, LinearIsometryEquiv.apply_symm_apply]
   rw [j6] at hp
   have j7 : Qc (-θ) (-w) 0 = -(Qc (-θ) w 0) := by simp [map_neg]
   have j8 : Qc (-θ) (-w) 1 = -(Qc (-θ) w 1) := by simp [map_neg]
   rw [j7, j8] at hp
   have j9 : (L⁻¹ * -(Qc (-θ) w 0)) ^ 2 = (L⁻¹ * Qc (-θ) w 0) ^ 2 := by ring
   have j10 : (W⁻¹ * -(Qc (-θ) w 1)) ^ 2 = (W⁻¹ * Qc (-θ) w 1) ^ 2 := by ring
   exact hp.trans (lEq (by simp only [L, W, θ, j9, j10]))
  have j11 : Integrable (fun w : R2 =>
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k₀ ξ : ℂ)) (-w)‖ * h (z - w)) volume := by
   refine (j3.const_mul Cdec).mono' ?_ (Ev fun w => ?_)
   ·
    have j12 : Continuous (𝓕⁻ (fun ξ : R2 => (ZS δ j k₀ ξ : ℂ))) := by
     rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 (W9 δ j k₀))]
     exact bCc _
    exact (j12.comp continuous_neg).norm.aestronglyMeasurable.mul j2.aestronglyMeasurable
   ·
    rw [rNa, aOn (mN (nN _) (hh_nn _)), ← mul_assoc]
    exact mR (j5 w) (hh_nn _)
  have h1 : (∫ w : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k₀ ξ : ℂ)) (-w)‖ * h (z - w)) ≤
    Cdec * ∫ w : R2, ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w) := by
   rw [← integral_const_mul]
   refine integral_mono j11 (j3.const_mul Cdec) fun w => ?_
   rw [← mul_assoc]; exact mR (j5 w) (hh_nn _)
  exact h1.trans (mL (Finset.le_sup' (f := fun θ =>
   ∫ w : R2, ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
    (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w)) hθ_mem) hCdec.le)
 have j13 : eLpNorm (fun z : R2 =>
    idx.sup' j0 (fun k => ∫ w : R2,
     ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))) 2 volume ≤
   ENNReal.ofReal Cdec * eLpNorm (fun z : R2 =>
    Θ.sup' hΘ (fun θ => ∫ w : R2,
     ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
      (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w))) 2 volume := by
  have j14 : ∀ z : R2, 0 ≤ idx.sup' j0 (fun k => ∫ w : R2,
    ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) := fun z =>
   lTr (iNn fun _ => mN (nN _) (hh_nn _))
    (Finset.le_sup' (f := fun k => ∫ w, ‖𝓕⁻ (fun ξ => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))
     (show (0 : ℤ) ∈ idx from Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have j15 : ∀ z : R2, 0 ≤ Θ.sup' hΘ (fun θ => ∫ w : R2,
    ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w)) := fun z => by
   obtain ⟨θ₀, hθ₀⟩ := hΘ
   exact lTr (iNn fun _ => mN (by positivity) (hh_nn _))
    (Finset.le_sup' (f := fun θ => ∫ w, ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
     (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w)) hθ₀)
  calc
   eLpNorm (fun z : R2 => idx.sup' j0 (fun k => ∫ w : R2,
      ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))) 2 volume
    ≤ eLpNorm (Cdec • fun z : R2 => Θ.sup' hΘ (fun θ => ∫ w : R2,
      ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w))) 2 volume := by
     refine eLpNorm_mono_enorm fun z => ?_
     rw [Pi.smul_apply, sEq, rEn (j14 z),
      rEn (mN hCdec.le (j15 z))]
     exact oRl (hpt z)
   _ = ENNReal.ofReal Cdec * eLpNorm (fun z : R2 => Θ.sup' hΘ (fun θ => ∫ w : R2,
      ((L * W)⁻¹ * (1 + (L⁻¹ * Qc (-θ) w 0) ^ 2)⁻¹ *
       (1 + (W⁻¹ * Qc (-θ) w 1) ^ 2)⁻¹) * h (z - w))) 2 volume := by
     rw [eLpNorm_const_smul, rEn hCdec.le]
 refine j13.trans ((mul_le_mul' le_rfl j1).trans ?_)
 rw [← mul_assoc, ← oRm hCdec.le]
 refine mul_le_mul' (oRl ?_) le_rfl
 have j16 : √(1000 * (((j + 1 : ℕ) : ℝ) + 2)) ≤ √3000 * √((j : ℝ) + 1) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
 have j4 : 0 ≤ Cdec * (16 * Real.exp (2 * π) * 64) := by positivity
 calc
  Cdec * (16 * Real.exp (2 * π) * 64 * √(1000 * (((j + 1 : ℕ) : ℝ) + 2)))
   = (Cdec * (16 * Real.exp (2 * π) * 64)) * √(1000 * (((j + 1 : ℕ) : ℝ) + 2)) := by ring
  _ ≤ (Cdec * (16 * Real.exp (2 * π) * 64)) * (√3000 * √((j : ℝ) + 1)) :=
    mL j16 j4
  _ = Cdec * (16 * Real.exp (2 * π) * 64 * √3000) * √((j : ℝ) + 1) := by ring
set_option maxHeartbeats 800000 in
lemma Yh (δ : ℝ) :
  ∃ Carc : ℝ, 0 < Carc ∧ ∀ (j : ℕ) (f : SchwartzMap R2 ℂ),
   eLpNorm (WP δ j f) 4 volume ≤
    ENNReal.ofReal (Carc * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) * eLpNorm (f : R2 → ℂ) 4 volume := by
 obtain ⟨Ccap, hCcap, hcap⟩ := Wb δ
 obtain ⟨Csq, hCsq, hsq_fn⟩ := Ye
 obtain ⟨Ckak, hCkak, hkak⟩ := Yg δ
 refine ⟨(770 : ℝ) ^ ((1 : ℝ) / 4) * √(Ccap * Csq * Ckak), by positivity, fun j f => ?_⟩
 set idx := Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ)
 have j0 : idx.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
 let h : R2 → ℝ := fun x => ∑ k ∈ idx, ‖WO δ j k f x‖ ^ 2
 have j1 : ∀ x, 0 ≤ h x := fun x => Finset.sum_nonneg fun _ _ => sN _
 obtain ⟨Mf, hMf, hFb⟩ := WS f
 have j2 : ∀ k ∈ idx, Continuous (WO δ j k f) ∧
   Integrable (fun x : R2 => ‖WO δ j k f x‖ ^ 2) volume ∧
   ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R2, ‖WO δ j k f x‖ ≤ B := by
  intro k hk
  let j3 : R2 → ℂ := fun ξ => (ZS δ j k ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ
  have j4 : Integrable j3 volume := by
   refine ((W9 δ j k).norm.const_mul Mf).mono' ?_ (Ev fun ξ => ?_)
   ·
    exact (cR.comp (ZT δ j k).continuous).aestronglyMeasurable.mul
     (WR f).aestronglyMeasurable
   · simp only [j3, norm_mul]; rw [mul_comm]; exact mR (hFb ξ) (nN _)
  have j5 : Continuous (WO δ j k f) := by
   change Continuous (𝓕⁻ j3)
   rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 j4)]
   exact bCc _
  have j6 : MemLp j3 2 volume := by
   have j7 : IsCompact (Metric.closedBall (0 : R2) 1) := isCompact_closedBall _ _
   obtain ⟨B0, hB0⟩ := j7.exists_bound_of_continuousOn (ZT δ j k).continuous.norm.continuousOn
   refine WT j4 (mN (lMr B0 0) hMf) fun ξ => ?_
   simp only [j3, norm_mul, cNr]
   by_cases hmem : ξ ∈ Metric.closedBall (0 : R2) 1
   · exact mul_le_mul (lTr (by simpa using hB0 ξ hmem) (lMl _ _)) (hFb ξ) (nN _) (lMr _ _)
   ·
    have hgt : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hnsq : 1 < ‖ξ‖ ^ 2 := by nlinarith [nN ξ]
    have j8 : mj δ j ξ = 0 := Z7 δ j fun hc => by
     have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
     nlinarith [hc.1]
    simp [ZS, j8]; positivity
  have j9 : MemLp (WO δ j k f) 2 volume := by
   refine ⟨j5.aestronglyMeasurable, ?_⟩
   change eLpNorm (𝓕⁻ j3) 2 volume < ⊤
   rw [Qt j4 j6]; exact j6.eLpNorm_lt_top
  have j10 : Integrable (fun x : R2 => ‖WO δ j k f x‖ ^ 2) volume :=
   (memLp_two_iff_integrable_sq_norm j5.aestronglyMeasurable).mp j9
  refine ⟨j5, j10, ∫ ξ : R2, ‖j3 ξ‖, iNn fun _ => nN _, fun x => ?_⟩
  change ‖𝓕⁻ j3 x‖ ≤ _
  rw [rFi]
  refine (nI _).trans (lEq ?_)
  congr 1; ext ξ; rw [Csm, sEq, norm_mul, cNc, one_mul]
 have j11 : Integrable h volume := integrable_finsetSum idx fun k hk => (j2 k hk).2.1
 have j12 : MemLp h 2 volume := by
  have j13 : ∃ Bh : ℝ, 0 ≤ Bh ∧ ∀ x : R2, ‖h x‖ ≤ Bh := by
   have j14 : ∀ k ∈ idx, ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ x : R2, ‖WO δ j k f x‖ ^ 2 ≤ Bk := fun k hk => by
    obtain ⟨B, hB, hb⟩ := (j2 k hk).2.2
    exact ⟨B ^ 2, sN B, fun x => pow_le_pow_left₀ (nN _) (hb x) 2⟩
   choose Bk hBk using j14
   refine ⟨∑ k ∈ idx.attach, Bk k.1 k.2, Finset.sum_nonneg fun k _ => (hBk k.1 k.2).1, fun x => ?_⟩
   rw [rNa, aOn (j1 x)]
   simp only [h]
   rw [← Finset.sum_attach idx]
   exact Finset.sum_le_sum fun k _ => (hBk k.1 k.2).2 x
  obtain ⟨Bh, hBh, hhb⟩ := j13
  exact WT j11 hBh hhb
 have j15 : ∀ k ∈ idx, ∀ x : R2,
   ‖WO δ j k f x‖ ^ 2 ≤
    Ccap * ∫ y : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
     ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2 ∧
   Integrable (fun y : R2 => ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
     ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2) volume := by
  intro k hk x
  rw [Yf δ j hk f x]
  set K := 𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ))
  set P := Yb (ZI j : ℝ) k f
  have j16 : Integrable K volume := (hcap j k hk).1
  have j17 : ∫ y : R2, ‖K y‖ ≤ Ccap := (hcap j k hk).2
  have j18 : ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ z : R2, ‖P z‖ ≤ Mp := by
   refine ⟨∫ ξ : R2, ‖𝓕 (f : R2 → ℂ) ξ‖, iNn fun _ => nN _, fun z => ?_⟩
   change ‖𝓕⁻ (fun ξ => (WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) z‖ ≤ _
   rw [rFi]
   refine (nI _).trans ?_
   refine integral_mono ?_ (WQ f).norm fun ξ => ?_
   ·
    refine (WQ f).norm.mono' ?_ (Ev fun ξ => ?_)
    ·
     have j19 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ z) * I)) :=
      cE.comp ((cR.comp
       (cC.mul (cId.inner cC))).mul cC)
     have h1 : Continuous (fun ξ : R2 => (WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) :=
      (cR.comp (WW.continuous.comp
       ((cC.mul (PiLp.continuous_apply 2 _ 1)).sub cC))).mul
       (WR f)
     have heq : (fun ξ : R2 => ‖𝐞 (inner ℝ ξ z) • ((WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ)‖) =
       fun ξ => ‖Complex.exp (↑(2 * π * inner ℝ ξ z) * I) * ((WV ((ZI j : ℝ) * ξ 1 - (k : ℝ)) : ℂ) * 𝓕 (f : R2 → ℂ) ξ)‖ := by
      ext ξ; simp [Csm, sEq, rFc]
     rw [heq]; exact (j19.mul h1).norm.aestronglyMeasurable
    ·
     rw [rNa, aOn (nN _), Csm, sEq,
      norm_mul, cNc, one_mul, norm_mul, cNr, rNa,
      aOn (WX _)]
     exact mul_le_of_le_one_left (nN _) (WY _)
   ·
    rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul,
     cNr, rNa, aOn (WX _)]
    exact mul_le_of_le_one_left (nN _) (WY _)
  obtain ⟨Mp, hMp, hPb⟩ := j18
  have j20 : Continuous P := Yc (ZI j : ℝ) k f
  have j21 : Integrable (fun y : R2 => ‖K y‖ * ‖P (x - y)‖) volume := by
   refine (j16.norm.const_mul Mp).mono'
    (j16.aestronglyMeasurable.norm.mul (j20.comp (cC.sub cId)).norm.aestronglyMeasurable)
    (Ev fun y => by
     rw [rNa, aOn (mN (nN _) (nN _)), mul_comm]
     exact mR (hPb _) (nN _))
  have j22 : Integrable (fun y : R2 => ‖K y‖ * ‖P (x - y)‖ ^ 2) volume := by
   refine (j16.norm.const_mul (Mp ^ 2)).mono'
    (j16.aestronglyMeasurable.norm.mul ((j20.comp (cC.sub cId)).norm.pow 2).aestronglyMeasurable)
    (Ev fun y => by
     rw [rNa, aOn (mN (nN _) (sN _)), mul_comm]
     exact mR (pow_le_pow_left₀ (nN _) (hPb _) 2) (nN _))
  have hcs : (∫ y : R2, ‖K y‖ * ‖P (x - y)‖) ^ 2 ≤
    (∫ y : R2, ‖K y‖) * (∫ y : R2, ‖K y‖ * ‖P (x - y)‖ ^ 2) := by
   set A := ∫ y : R2, ‖K y‖
   set B := ∫ y : R2, ‖K y‖ * ‖P (x - y)‖
   set C := ∫ y : R2, ‖K y‖ * ‖P (x - y)‖ ^ 2
   have j23 : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t => by
    have hnn : 0 ≤ ∫ y : R2, ‖K y‖ * (‖P (x - y)‖ - t) ^ 2 :=
     iNn fun y => mN (nN _) (sN _)
    have j19 : (fun y : R2 => ‖K y‖ * (‖P (x - y)‖ - t) ^ 2) =
      fun y => (t ^ 2 * ‖K y‖ - (2 * t) * (‖K y‖ * ‖P (x - y)‖)) + ‖K y‖ * ‖P (x - y)‖ ^ 2 := by
     ext y; ring
    have j24 : Integrable (fun y : R2 => t ^ 2 * ‖K y‖ - (2 * t) * (‖K y‖ * ‖P (x - y)‖)) volume :=
     (j16.norm.const_mul (t ^ 2)).sub (j21.const_mul (2 * t))
    rw [j19, integral_add j24 j22,
     integral_sub (j16.norm.const_mul (t ^ 2)) (j21.const_mul (2 * t)),
     integral_const_mul, integral_const_mul] at hnn
    linarith
   by_cases hA : A = 0
   ·
    have hB0 : B = 0 := by
     by_contra hne
     have h1 := j23 ((C + 1) / (2 * B))
     rw [hA, zero_mul, zero_sub] at h1
     have j25 : 2 * B * ((C + 1) / (2 * B)) = C + 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
     linarith
    rw [hB0, hA]; norm_num
   ·
    have hApos : 0 < A := lt_of_le_of_ne (iNn fun _ => nN _) (Ne.symm hA)
    have h1 := j23 (B / A)
    have h2 : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
     field_simp [hA]; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have j26 : ‖∫ y : R2, K y * P (x - y)‖ ≤ ∫ y : R2, ‖K y‖ * ‖P (x - y)‖ := by
   refine (nI _).trans (lEq ?_)
   congr 1; ext y; rw [norm_mul]
  refine ⟨?_, j22⟩
  calc
   ‖∫ y : R2, K y * P (x - y)‖ ^ 2
    ≤ (∫ y : R2, ‖K y‖ * ‖P (x - y)‖) ^ 2 := pow_le_pow_left₀ (nN _) j26 2
   _ ≤ (∫ y : R2, ‖K y‖) * (∫ y : R2, ‖K y‖ * ‖P (x - y)‖ ^ 2) := hcs
   _ ≤ Ccap * (∫ y : R2, ‖K y‖ * ‖P (x - y)‖ ^ 2) :=
     mR j17 (iNn fun _ => mN (nN _) (sN _))
 set Psq : R2 → ℝ := fun z => ∑ k ∈ idx, ‖Yb (ZI j : ℝ) k f z‖ ^ 2
 set j27 : R2 → ℝ := fun z => idx.sup' j0 (fun k => ∫ w : R2,
  ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))
 have j28 : Continuous j27 := by
  have j29 : ∀ k ∈ idx, Continuous (fun z : R2 =>
    ∫ w : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) := fun k _ => by
   have heq : (fun z : R2 => ∫ w : R2,
     ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) =
     fun z => ∫ u : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (u - z)‖ * h u := by
    ext z
    have hmp := (volume : Measure R2).measurePreserving_sub_left z
    have j30 := (MeasurableEquiv.subLeft z).measurableEmbedding
    rw [← hmp.integral_comp j30 (fun u => ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (u - z)‖ * h u)]
    congr 1; ext w; simp [sub_sub_cancel_left]
   rw [heq]
   have hKc := Yd δ j k
   refine continuous_of_dominated
    (bound := fun u => (∫ ξ : R2, ‖(ZS δ j k ξ : ℂ)‖) * |h u|)
    (fun z => (hKc.comp (cId.sub cC)).norm.aestronglyMeasurable.mul
     j11.aestronglyMeasurable)
    (fun z => Ev fun u => by
     rw [rNa, abs_mul, aOn (nN _)]
     refine mR ?_ (aN _)
     rw [rFi]
     refine (nI _).trans (lEq ?_)
     congr 1; ext ξ; rw [Csm, sEq, norm_mul, cNc, one_mul])
    (j11.norm.const_mul _)
    (Ev fun u =>
     (hKc.comp (cC.sub cId)).norm.mul cC)
  classical
  have j31 : ∀ {s : Finset ℤ} (hs : s.Nonempty) {F : ℤ → R2 → ℝ},
    (∀ k ∈ s, Continuous (F k)) → Continuous (fun z => s.sup' hs (fun k => F k z)) := by
   intro s; induction s using Finset.induction_on with
   | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
   | @insert a t hnot ih =>
    intro _ F hF
    by_cases ht : t.Nonempty
    ·
     have heq : (fun z => (insert a t).sup' (Finset.insert_nonempty a t) (fun k => F k z)) =
       fun z => max (F a z) (t.sup' ht (fun k => F k z)) := by
      ext z; exact Finset.sup'_insert ht (fun k => F k z)
     rw [heq]
     exact (hF a (Finset.mem_insert_self a t)).max
      (ih ht fun k hk => hF k (Finset.mem_insert_of_mem hk))
    ·
     rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
     simpa using hF a (Finset.mem_singleton_self a)
  exact j31 j0 j29
 have j32 : AEMeasurable (fun z : R2 => ENNReal.ofReal (j27 z)) volume :=
  (eCc.comp j28).measurable.aemeasurable
 have hhc : Continuous h := continuous_finsetSum idx fun k' hk' =>
  continuous_pow 2 |>.comp (j2 k' hk').1.norm
 have j33 : (eLpNorm h 2 volume) ^ (2 : ℝ) ≤
   ENNReal.ofReal Ccap * eLpNorm Psq 2 volume * eLpNorm j27 2 volume := by
  have j34 : (eLpNorm h 2 volume) ^ (2 : ℝ) = ∫⁻ x : R2, ENNReal.ofReal (h x * h x) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   congr 1; ext x
   rw [rEn (j1 x), oRr (j1 x) (by norm_num),
    Real.rpow_two, sq]
  rw [j34]
  have j35 : ∀ x : R2, ENNReal.ofReal (h x * h x) ≤
    ENNReal.ofReal Ccap * ∑ k ∈ idx, ∫⁻ y : R2,
     ENNReal.ofReal (h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
      ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2)) := by
   intro x
   have h1 : h x * h x ≤ Ccap * ∑ k ∈ idx, ∫ y : R2,
     h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ * ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2) := by
    calc
     h x * h x = h x * ∑ k ∈ idx, ‖WO δ j k f x‖ ^ 2 := rfl
     _ ≤ h x * ∑ k ∈ idx, (Ccap * ∫ y : R2,
        ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ * ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2) :=
       mL (Finset.sum_le_sum fun k hk => (j15 k hk x).1) (j1 x)
     _ = Ccap * ∑ k ∈ idx, ∫ y : R2,
        h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ * ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2) := by
       rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
       congr 1; refine Finset.sum_congr rfl fun k _ => ?_
       rw [← integral_const_mul]
   refine (oRl h1).trans ?_
   rw [oRm hCcap.le, eOs fun _ _ =>
    iNn fun _ => mN (j1 x) (mN (nN _) (sN _))]
   refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k hk => lEq ?_)
   exact ofReal_integral_eq_lintegral_ofReal ((j15 k hk x).2.const_mul (h x))
    (Ev fun _ => mN (j1 x) (mN (nN _) (sN _)))
  have j36 : (∫⁻ x : R2, ENNReal.ofReal (h x * h x)) ≤
    ENNReal.ofReal Ccap * ∫⁻ z : R2, ENNReal.ofReal (Psq z) * ENNReal.ofReal (j27 z) := by
   have j37 : ∀ k ∈ idx, AEMeasurable (fun p : R2 × R2 =>
     ENNReal.ofReal (h p.1 * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) p.2‖ *
      ‖Yb (ZI j : ℝ) k f (p.1 - p.2)‖ ^ 2))) (volume.prod volume) := fun k _ =>
    (eCc.comp ((hhc.comp cFs).mul
     (((Yd δ j k).comp cSn).norm.mul
      (continuous_pow 2 |>.comp ((Yc (ZI j : ℝ) k f).comp
       (cFs.sub cSn)).norm)))).measurable.aemeasurable
   calc
    (∫⁻ x : R2, ENNReal.ofReal (h x * h x))
     ≤ ∫⁻ x : R2, ENNReal.ofReal Ccap * ∑ k ∈ idx, ∫⁻ y : R2,
       ENNReal.ofReal (h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
        ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2)) := lintegral_mono j35
    _ = ENNReal.ofReal Ccap * ∑ k ∈ idx, ∫⁻ y : R2, ∫⁻ x : R2,
       ENNReal.ofReal (h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
        ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2)) := by
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun k hk => (j37 k hk).lintegral_prod_right'),
       lintegral_finset_sum' _ fun k hk => (j37 k hk).lintegral_prod_right']
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      exact lintegral_lintegral_swap (j37 k hk)
    _ = ENNReal.ofReal Ccap * ∑ k ∈ idx, ∫⁻ z : R2,
       ENNReal.ofReal (‖Yb (ZI j : ℝ) k f z‖ ^ 2) *
        ∫⁻ w : R2, ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) := by
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      have j38 : ∀ y : R2,
        (∫⁻ x : R2, ENNReal.ofReal (h x * (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ *
         ‖Yb (ZI j : ℝ) k f (x - y)‖ ^ 2))) =
        ∫⁻ z : R2, ENNReal.ofReal (‖Yb (ZI j : ℝ) k f z‖ ^ 2) *
         ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ * h (z + y)) := fun y => by
       rw [← (measurePreserving_add_right (volume : Measure R2) y).lintegral_comp_emb
        (MeasurableEquiv.addRight y).measurableEmbedding]
       congr 1; ext z
       rw [add_sub_cancel_right, ← oRm (sN _)]
       congr 1; ring
      simp_rw [j38]
      have j39 : AEMeasurable (fun p : R2 × R2 =>
        ENNReal.ofReal (‖Yb (ZI j : ℝ) k f p.2‖ ^ 2) *
         ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) p.1‖ * h (p.2 + p.1)))
        (volume.prod volume) :=
       ((eCc.comp
        (continuous_pow 2 |>.comp ((Yc (ZI j : ℝ) k f).comp cSn).norm)).measurable.mul
        (eCc.comp (((Yd δ j k).comp cFs).norm.mul
         (hhc.comp (cSn.add cFs)))).measurable).aemeasurable
      rw [lintegral_lintegral_swap j39]
      congr 1; ext z
      have j40 : AEMeasurable (fun y : R2 =>
        ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) y‖ * h (z + y))) volume :=
       (eCc.comp ((Yd δ j k).norm.mul
        (hhc.comp (cC.add cId)))).measurable.aemeasurable
      rw [lintegral_const_mul'' _ j40]
      congr 1
      rw [← (Measure.measurePreserving_neg (volume : Measure R2)).lintegral_comp_emb
       (MeasurableEquiv.neg R2).measurableEmbedding]
      congr 1
    _ ≤ ENNReal.ofReal Ccap * ∫⁻ z : R2, ENNReal.ofReal (Psq z) * ENNReal.ofReal (j27 z) := by
      refine mul_le_mul' le_rfl ?_
      have j41 : ∀ k ∈ idx, ∀ z : R2,
        (∫⁻ w : R2, ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))) ≤
         ENNReal.ofReal (j27 z) := by
       intro k hk z
       have j42 : Integrable (fun w : R2 =>
         ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) volume := by
        have hKc := Yd δ j k
        have j43 : ∀ w : R2, ‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ ≤
          ∫ ξ : R2, ‖(ZS δ j k ξ : ℂ)‖ := fun w => by
         rw [rFi]
         refine (nI _).trans (lEq ?_)
         congr 1; ext ξ; rw [Csm, sEq, norm_mul, cNc, one_mul]
        have j44 : Integrable (fun w : R2 => h (z - w)) volume :=
         ((volume : Measure R2).measurePreserving_sub_left z).integrable_comp_emb
          (MeasurableEquiv.subLeft z).measurableEmbedding |>.2 j11
        refine (j44.norm.const_mul (∫ ξ : R2, ‖(ZS δ j k ξ : ℂ)‖)).mono'
         ((hKc.comp continuous_neg).norm.aestronglyMeasurable.mul j44.aestronglyMeasurable)
         (Ev fun w => by
          rw [rNa, aOn (mN (nN _) (j1 _)),
           rNa, aOn (j1 _)]
          exact mR (j43 w) (j1 _))
       rw [← ofReal_integral_eq_lintegral_ofReal j42 (Ev fun _ =>
        mN (nN _) (j1 _))]
       exact oRl (Finset.le_sup' (f := fun k =>
        ∫ w, ‖𝓕⁻ (fun ξ => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w)) hk)
      have j45 : (∑ k ∈ idx, ∫⁻ z : R2, ENNReal.ofReal (‖Yb (ZI j : ℝ) k f z‖ ^ 2) *
        ∫⁻ w : R2, ENNReal.ofReal (‖𝓕⁻ (fun ξ : R2 => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))) ≤
        ∑ k ∈ idx, ∫⁻ z : R2, ENNReal.ofReal (‖Yb (ZI j : ℝ) k f z‖ ^ 2) * ENNReal.ofReal (j27 z) :=
       Finset.sum_le_sum fun k hk => lintegral_mono fun z => mul_le_mul' le_rfl (j41 k hk z)
      refine j45.trans ?_
      have j46 : ∀ k ∈ idx, AEMeasurable (fun z : R2 =>
        ENNReal.ofReal (‖Yb (ZI j : ℝ) k f z‖ ^ 2) * ENNReal.ofReal (j27 z)) volume := fun k _ =>
       (eCc.comp
        (continuous_pow 2 |>.comp (Yc (ZI j : ℝ) k f).norm)).measurable.aemeasurable.mul j32
      rw [← lintegral_finset_sum' _ j46]
      refine lintegral_mono fun z => lEq ?_
      rw [← Finset.sum_mul, ← eOs fun _ _ => sN _]
  have j47 : (∫⁻ z : R2, ENNReal.ofReal (Psq z) * ENNReal.ofReal (j27 z)) ≤
    eLpNorm Psq 2 volume * eLpNorm j27 2 volume := by
   have j48 : ∀ z, 0 ≤ Psq z := fun z => Finset.sum_nonneg fun _ _ => sN _
   have j49 : ∀ z, 0 ≤ j27 z := fun z =>
    lTr (iNn fun _ => mN (nN _) (j1 _))
     (Finset.le_sup' (f := fun k => ∫ w, ‖𝓕⁻ (fun ξ => (ZS δ j k ξ : ℂ)) (-w)‖ * h (z - w))
      (show (0 : ℤ) ∈ idx from Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
   have j50 : AEMeasurable (fun z : R2 => ENNReal.ofReal (Psq z)) volume :=
    (eCc.comp (continuous_finsetSum idx fun k _ =>
     continuous_pow 2 |>.comp (Yc (ZI j : ℝ) k f).norm)).measurable.aemeasurable
   have j51 : Real.HolderConjugate 2 2 := by constructor <;> norm_num
   have j25 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume j51 j50 j32
   refine j25.trans (lEq ?_)
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
   congr 1
   · congr 1; congr 1; ext z; rw [rEn (j48 z)]
   · congr 1; congr 1; ext z; rw [rEn (j49 z)]
  exact j36.trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl j47)
 have j52 : eLpNorm h 2 volume ≤
   ENNReal.ofReal (Ccap * Csq * Ckak * √((j : ℝ) + 1)) * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ) := by
  have j45 : (eLpNorm h 2 volume) ^ (2 : ℝ) ≤
    (ENNReal.ofReal (Ccap * Csq * Ckak * √((j : ℝ) + 1)) *
     (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) * eLpNorm h 2 volume := by
   calc
    (eLpNorm h 2 volume) ^ (2 : ℝ)
     ≤ ENNReal.ofReal Ccap * eLpNorm Psq 2 volume * eLpNorm j27 2 volume := j33
    _ ≤ ENNReal.ofReal Ccap * (ENNReal.ofReal Csq * (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) *
       (ENNReal.ofReal (Ckak * √((j : ℝ) + 1)) * eLpNorm h 2 volume) :=
      mul_le_mul' (mul_le_mul' le_rfl (hsq_fn (ZI j : ℝ) idx f)) (hkak j j1 j11 j12)
    _ = (ENNReal.ofReal (Ccap * Csq * Ckak * √((j : ℝ) + 1)) *
       (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) * eLpNorm h 2 volume := by
      rw [oRm (by positivity), oRm (by positivity),
       oRm (by positivity), oRm (by positivity)]; ring
  by_cases hh0 : eLpNorm h 2 volume = 0
  · rw [hh0]; exact bot_le
  ·
   have j53 : eLpNorm h 2 volume ≠ ⊤ := j12.eLpNorm_lt_top.ne
   rw [show (eLpNorm h 2 volume) ^ (2 : ℝ) = eLpNorm h 2 volume * eLpNorm h 2 volume by
    rw [ENNReal.rpow_two, sq]] at j45
   exact (ENNReal.mul_le_mul_iff_left hh0 j53).mp j45
 have j54 : (eLpNorm (WP δ j f) 4 volume) ^ (4 : ℝ) ≤
   (ENNReal.ofReal ((770 : ℝ) ^ ((1 : ℝ) / 4) * √(Ccap * Csq * Ckak) * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) *
    eLpNorm (f : R2 → ℂ) 4 volume) ^ (4 : ℝ) := by
  have j55 : (eLpNorm (WP δ j f) 4 volume) ^ (4 : ℝ) =
    ∫⁻ x : R2, ENNReal.ofReal (‖WP δ j f x‖ ^ 4) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    show (4 : ENNReal).toReal = 4 by norm_num, one_div, ← eRm,
    inv_mul_cancel₀ (by norm_num), eRo]
   congr 1; ext x
   rw [eNn, ← oRc, cNn,
    oRr (nN _) (by norm_num)]
   norm_cast
  have j34 : (eLpNorm h 2 volume) ^ (2 : ℝ) =
    ∫⁻ x : R2, ENNReal.ofReal ((h x) ^ 2) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← eRm, inv_mul_cancel₀ (by norm_num),
    eRo]
   congr 1; ext x
   rw [rEn (j1 x), oRr (j1 x) (by norm_num),
    Real.rpow_two]
  rw [j55]
  calc
   (∫⁻ x : R2, ENNReal.ofReal (‖WP δ j f x‖ ^ 4))
    ≤ ENNReal.ofReal 770 * (eLpNorm h 2 volume) ^ (2 : ℝ) := by
     rw [j34]; exact WU δ j f
   _ ≤ ENNReal.ofReal 770 *
      (ENNReal.ofReal (Ccap * Csq * Ckak * √((j : ℝ) + 1)) *
       (eLpNorm (f : R2 → ℂ) 4 volume) ^ (2 : ℝ)) ^ (2 : ℝ) :=
     mul_le_mul' le_rfl (eRp j52 (by norm_num))
   _ = (ENNReal.ofReal ((770 : ℝ) ^ ((1 : ℝ) / 4) * √(Ccap * Csq * Ckak) * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) *
      eLpNorm (f : R2 → ℂ) 4 volume) ^ (4 : ℝ) := by
     rw [eMr _ _ (by norm_num),
      eMr _ _ (by norm_num),
      ← eRm, show (2 : ℝ) * 2 = 4 by norm_num,
      oRr (by positivity) (show (0 : ℝ) ≤ 2 by norm_num),
      oRr (by positivity) (show (0 : ℝ) ≤ 4 by norm_num),
      ← mul_assoc, ← oRm (by positivity)]
     congr 2
     have j56 : ((770 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) = 770 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
     have hj1 : (((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) = (j : ℝ) + 1 := by
      rw [← Real.rpow_mul (by positivity)]; norm_num
     have j57 : (√(Ccap * Csq * Ckak)) ^ (4 : ℝ) = (Ccap * Csq * Ckak) ^ 2 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
       show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
     rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), j56, hj1, j57]
     ring
 have j58 := eRp j54 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
 rwa [← eRm, ← eRm, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
  eRo, eRo] at j58
lemma Yi (δ : ℝ) :
  ∃ C4 : ℝ, 0 < C4 ∧ ∀ (j : ℕ) (f : SchwartzMap R2 ℂ),
   eLpNorm (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) 4 volume ≤
    ENNReal.ofReal (C4 * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) * eLpNorm (f : R2 → ℂ) 4 volume := by
 obtain ⟨Carc, hCarc, harc⟩ := Yh δ
 refine ⟨16 * Carc, by positivity, fun j f => ?_⟩
 let Tr : Fin 16 → R2 → ℂ := fun r x =>
  WP δ j (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
   (Qc ((r : ℝ) * (π / 8))).toContinuousLinearEquiv f)
   (Qc (-(r : ℝ) * (π / 8)) x)
 have j0 : (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) =
   ∑ r : Fin 16, Tr r := by
  ext x
  rw [Finset.sum_apply]
  have j1 : (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) =
    fun ξ => ∑ r : Fin 16,
     ((mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) : ℝ) : ℂ) *
      𝓕 (f : R2 → ℂ) ξ := by
   ext ξ
   rw [← Finset.sum_mul]
   congr 1
   exact_mod_cast (ZV δ j ξ).symm
  rw [j1, rFi]
  have j2 : ∀ ξ : R2, 𝐞 (inner ℝ ξ x) •
    (∑ r : Fin 16,
     ((mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) : ℝ) : ℂ) *
      𝓕 (f : R2 → ℂ) ξ) =
    ∑ r : Fin 16, 𝐞 (inner ℝ ξ x) •
     (((mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) : ℝ) : ℂ) *
      𝓕 (f : R2 → ℂ) ξ) := fun ξ => by simp only [Finset.smul_sum]
  simp_rw [j2]
  obtain ⟨Mf, _, hFb⟩ := WS f
  have j3 : ∀ r : Fin 16, Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) •
    (((mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) : ℝ) : ℂ) *
     𝓕 (f : R2 → ℂ) ξ)) volume := fun r => by
   have j4 : ∀ ξ : R2,
     ((mj δ j (Qc (-(r : ℝ) * (π / 8)) ξ) * ZE (Qc (-(r : ℝ) * (π / 8)) ξ) : ℝ) : ℂ) =
     ∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ),
      (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ) := fun ξ => by
    exact_mod_cast (ZU δ j _).symm
   simp_rw [j4, Finset.sum_mul, Finset.smul_sum]
   refine integrable_finsetSum _ fun k _ => ?_
   have hi1 : Integrable (fun ξ : R2 => (ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ)) volume :=
    ((Qg _).integrable_comp_emb
     (Qc _).toHomeomorph.toMeasurableEquiv.measurableEmbedding
     (g := fun ξ => (ZS δ j k ξ : ℂ))).2 (W9 δ j k)
   refine (hi1.norm.const_mul Mf).mono' ?_ (Ev fun ξ => ?_)
   ·
    have j5 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have hc : Continuous (fun ξ : R2 => 𝐞 (inner ℝ ξ x) •
      ((ZS δ j k (Qc (-(r : ℝ) * (π / 8)) ξ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) := by
     simp only [Csm, sEq, rFc]
     exact j5.mul ((cR.comp
      ((ZT δ j k).continuous.comp (Qc _).continuous)).mul (WR f))
    exact hc.aestronglyMeasurable
   ·
    rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul, mul_comm]
    exact mR (hFb ξ) (nN _)
  rw [integral_finsetSum _ fun r _ => j3 r]
  refine Finset.sum_congr rfl fun r _ => ?_
  set θ : ℝ := (r : ℝ) * (π / 8)
  let fr : SchwartzMap R2 ℂ :=
   SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Qc θ).toContinuousLinearEquiv f
  have j6 : ∀ η : R2, 𝓕 (fr : R2 → ℂ) η = 𝓕 (f : R2 → ℂ) (Qc θ η) := fun η => by
   change 𝓕 (fun y => (f : R2 → ℂ) (Qc θ y)) η = _
   exact Qj θ (f : R2 → ℂ) η
  have j7 : (∫ ξ : R2, 𝐞 (inner ℝ ξ x) •
    (((mj δ j (Qc (-θ) ξ) * ZE (Qc (-θ) ξ) : ℝ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) =
    𝓕⁻ (fun η : R2 => ((mj δ j η * ZE η : ℝ) : ℂ) * 𝓕 (fr : R2 → ℂ) η) (Qc (-θ) x) := by
   rw [← rFi, ← Qi (-θ)]
   refine congrArg (fun g : R2 → ℂ => 𝓕⁻ g x) (funext fun ξ => ?_)
   rw [j6 (Qc (-θ) ξ), ← Qf, LinearIsometryEquiv.apply_symm_apply]
  have hneg_θ : -(r : ℝ) * (π / 8) = -θ := by simp [θ, neg_mul]
  simp_rw [hneg_θ]
  rw [j7]
  have j8 : (fun η : R2 => ((mj δ j η * ZE η : ℝ) : ℂ) * 𝓕 (fr : R2 → ℂ) η) =
    fun η => ∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ), (ZS δ j k η : ℂ) * 𝓕 (fr : R2 → ℂ) η := by
   ext η; rw [← Finset.sum_mul]; congr 1; exact_mod_cast (ZU δ j η).symm
  rw [j8, rFi]
  have j9 : ∀ η : R2, 𝐞 (inner ℝ η (Qc (-θ) x)) •
    (∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ), (ZS δ j k η : ℂ) * 𝓕 (fr : R2 → ℂ) η) =
    ∑ k ∈ Finset.Icc (-(ZJ j : ℤ)) (ZJ j : ℤ), 𝐞 (inner ℝ η (Qc (-θ) x)) •
     ((ZS δ j k η : ℂ) * 𝓕 (fr : R2 → ℂ) η) := fun η => by simp only [Finset.smul_sum]
  simp_rw [j9]
  obtain ⟨Mfr, _, hFfrb⟩ := WS fr
  rw [integral_finsetSum _ fun k _ => by
   refine ((W9 δ j k).norm.const_mul Mfr).mono' ?_ (Ev fun η => ?_)
   ·
    have j5 : Continuous (fun η : R2 => Complex.exp (↑(2 * π * inner ℝ η (Qc (-θ) x)) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have hc : Continuous (fun η : R2 => 𝐞 (inner ℝ η (Qc (-θ) x)) •
      ((ZS δ j k η : ℂ) * 𝓕 (fr : R2 → ℂ) η)) := by
     simp only [Csm, sEq, rFc]
     exact j5.mul ((cR.comp (ZT δ j k).continuous).mul
      (WR fr))
    exact hc.aestronglyMeasurable
   ·
    rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul, mul_comm]
    exact mR (hFfrb η) (nN _)]
  simp only [Tr, WP, WO, rFi, hneg_θ]; rfl
 have j10 : ∀ r : Fin 16, AEStronglyMeasurable (Tr r) volume := fun r => by
  let fr : SchwartzMap R2 ℂ :=
   SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Qc ((r : ℝ) * (π / 8))).toContinuousLinearEquiv f
  obtain ⟨Mfr, _, hFfrb⟩ := WS fr
  have j11 : Continuous (WP δ j fr) := continuous_finset_sum _ fun k _ => by
   have hi : Integrable (fun ξ : R2 => (ZS δ j k ξ : ℂ) * 𝓕 (fr : R2 → ℂ) ξ) volume := by
    refine ((W9 δ j k).norm.const_mul Mfr).mono' ?_ (Ev fun ξ => ?_)
    ·
     exact (cR.comp (ZT δ j k).continuous).aestronglyMeasurable.mul
      (WR fr).aestronglyMeasurable
    · rw [norm_mul, mul_comm]; exact mR (hFfrb ξ) (nN _)
   change Continuous (𝓕⁻ _)
   rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hi)]
   exact bCc _
  exact (j11.comp (Qc _).continuous).aestronglyMeasurable
 rw [j0]
 calc
  eLpNorm (∑ r : Fin 16, Tr r) 4 volume
   ≤ ∑ r : Fin 16, eLpNorm (Tr r) 4 volume :=
    eLpNorm_sum_le (fun r _ => j10 r) (by norm_num)
  _ ≤ ∑ _r : Fin 16, ENNReal.ofReal (Carc * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) * eLpNorm (f : R2 → ℂ) 4 volume := by
    refine Finset.sum_le_sum fun r _ => ?_
    let fr : SchwartzMap R2 ℂ :=
     SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Qc ((r : ℝ) * (π / 8))).toContinuousLinearEquiv f
    obtain ⟨Mfr, _, hFfrb⟩ := WS fr
    have j11 : Continuous (WP δ j fr) := continuous_finset_sum _ fun k _ => by
     have hi : Integrable (fun ξ : R2 => (ZS δ j k ξ : ℂ) * 𝓕 (fr : R2 → ℂ) ξ) volume := by
      refine ((W9 δ j k).norm.const_mul Mfr).mono' ?_ (Ev fun ξ => ?_)
      ·
       exact (cR.comp (ZT δ j k).continuous).aestronglyMeasurable.mul
        (WR fr).aestronglyMeasurable
      · rw [norm_mul, mul_comm]; exact mR (hFfrb ξ) (nN _)
     change Continuous (𝓕⁻ _)
     rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hi)]
     exact bCc _
    have j12 : eLpNorm (Tr r) 4 volume = eLpNorm (WP δ j fr) 4 volume :=
     Qh _ 4 j11.aestronglyMeasurable
    have j13 : eLpNorm (fr : R2 → ℂ) 4 volume = eLpNorm (f : R2 → ℂ) 4 volume :=
     Qh _ 4 f.continuous.aestronglyMeasurable
    rw [j12, ← j13]
    exact harc j fr
  _ = ENNReal.ofReal (16 * Carc * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) * eLpNorm (f : R2 → ℂ) 4 volume := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_assoc, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
     ← oRm (by norm_num)]
    congr 2; ring
lemma Yj (δ : ℝ) :
  Integrable (fun ξ : R2 => (m0 δ ξ : ℂ)) volume := by
 refine (Qo _).mpr ?_
 refine QF (g := fun u v => (m0 δ (Q0 u v) : ℂ))
  (a₁ := -1) (b₁ := 1) (a₂ := -1) (b₂ := 1)
  (cR.comp ((Z4 δ).comp Zo).continuous) ?_
 intro u v hnot
 have j0 : 3 / 4 ≤ ‖Q0 u v‖ ^ 2 := by
  rw [Q6]
  rcases hnot with hu | hv
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hu
   rcases hu with h1 | h1 <;> nlinarith [sN v]
  ·
   simp only [mem_Ioo, not_and_or, not_lt] at hv
   rcases hv with h1 | h1 <;> nlinarith [sN u]
 simp [Z5 δ j0]
lemma Yk (δ : ℝ) (J : ℕ) (ξ : R2) :
  m0 δ ξ + ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(j : ℝ) * δ) * mj δ j ξ =
   if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ δ * Real.smoothTransition (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
   else 0 := by
 rw [Zc]
 split_ifs with hlt
 ·
  have h1 : 0 ≤ 1 - ‖ξ‖ ^ 2 := by nlinarith [nN ξ]
  rw [max_eq_left h1]; unfold QK; congr 2; ring
 ·
  push Not at hlt
  have h1 : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [nN ξ]
  have h2 : (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) ≤ 1 / 4 := by
   have hp : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
   nlinarith
  rw [QS h2, mul_zero]
lemma Yl {p q : ℝ} (hconj : Real.HolderConjugate p q)
  {f g : R2 → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
  (hg : MemLp g (ENNReal.ofReal q) volume) :
  (∫ x : R2, ‖f x * g x‖) ≤
   (eLpNorm f (ENNReal.ofReal p) volume).toReal * (eLpNorm g (ENNReal.ofReal q) volume).toReal := by
 have j0 : 0 < p := hconj.pos
 have j1 : 0 < q := hconj.symm.pos
 have j2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
 have j3 : (∫⁻ x : R2, ‖f x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x : R2, ‖g x‖ₑ ^ q) ^ (1 / q) =
   eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
   eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
   eTr j0.le, eTr j1.le]
 rw [j3] at j2
 have j4 : AEStronglyMeasurable (fun x : R2 => ‖f x * g x‖) volume :=
  (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).norm
 rw [integral_eq_lintegral_of_nonneg_ae (Ev fun _ => nN _) j4]
 have j5 : (∫⁻ x : R2, ENNReal.ofReal ‖f x * g x‖) = ∫⁻ x : R2, ‖f x‖ₑ * ‖g x‖ₑ := by
  congr 1; ext x
  rw [norm_mul, oRm (nN _), eNn, eNn,
   ← oRc, ← oRc, cNn, cNn]
 rw [j5, ← ENNReal.toReal_mul]
 exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) j2
def Ym (K f : R2 → ℂ) (x : R2) : ℂ := ∫ y : R2, K y * f (x - y)
lemma Yn {K f g : R2 → ℂ} (hK : Integrable K volume)
  {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hf : MemLp f p volume) (hg : MemLp g p volume) :
  eLpNorm (Ym K f - Ym K g) p volume ≤
   ENNReal.ofReal (∫ y : R2, ‖K y‖) * eLpNorm (f - g) p volume := by
 have hmem1 : MemLp (Ym K f) p volume := by
  have hle := Qq hp1 hK hf.aestronglyMeasurable
  have hae : AEStronglyMeasurable (Ym K f) volume :=
   (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).integral_prod_right'
  exact ⟨hae, lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩
 have j0 : (Ym K f - Ym K g) =ᵐ[volume] Ym K (f - g) := by
  have j1 : ∀ {u : R2 → ℂ}, MemLp u p volume →
    ∀ᵐ x : R2 ∂volume, Integrable (fun y : R2 => K y * u (x - y)) volume := by
   intro u hu
   have j2 : AEMeasurable (fun q : R2 × R2 => ‖K q.2‖ₑ * ‖u (q.1 - q.2)‖ₑ)
     (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun q : R2 × R2 => K q.2 * u (q.1 - q.2))
      (volume.prod volume) :=
     hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hu.aestronglyMeasurable
    simpa [enorm_mul] using h1.enorm
   have j3 : ∀ᵐ x : R2 ∂volume, (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ) < ⊤ := by
    by_cases hpinf : p = (∞ : ℝ≥0∞)
    ·
     subst hpinf
     have hb : ∀ᵐ x : R2 ∂volume, ‖u x‖ₑ ≤ eLpNorm u (∞ : ℝ≥0∞) volume := ae_le_eLpNormEssSup
     have j4 : ∀ᵐ q : R2 × R2 ∂(volume.prod volume),
       ‖u (q.1 - q.2)‖ₑ ≤ eLpNorm u (∞ : ℝ≥0∞) volume :=
      (measurePreserving_sub_prod volume volume).quasiMeasurePreserving.ae
       (Measure.quasiMeasurePreserving_fst.ae hb)
     filter_upwards [Measure.ae_ae_of_ae_prod j4] with x hx
     calc
      (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ)
       ≤ ∫⁻ y : R2, ‖K y‖ₑ * eLpNorm u (∞ : ℝ≥0∞) volume :=
        lintegral_mono_ae (by filter_upwards [hx] with y hy; exact mul_le_mul' le_rfl hy)
      _ = (∫⁻ y : R2, ‖K y‖ₑ) * eLpNorm u (∞ : ℝ≥0∞) volume :=
        lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm
      _ < ⊤ := ENNReal.mul_lt_top hK.2 hu.eLpNorm_lt_top
    ·
     have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by exact ne_of_gt (lt_of_lt_of_le zLt hp1)) hpinf
     have j5 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpinf hp1
     have j6 : (∫⁻ x : R2, (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ) ^ p.toReal) < ⊤ := by
      by_cases hK0 : ∫⁻ y : R2, ‖K y‖ₑ = 0
      ·
       have j7 : ∀ᵐ y : R2 ∂volume, ‖K y‖ₑ = 0 := (lintegral_eq_zero_iff' hK.aestronglyMeasurable.enorm).mp hK0
       have j8 : ∀ x : R2, (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ) = 0 := fun x =>
        lintegral_eq_zero_iff' (by
         have h1 : AEStronglyMeasurable (fun y => K y * u (x - y)) volume :=
          hK.aestronglyMeasurable.mul
           (((volume : Measure R2).measurePreserving_sub_left x).aestronglyMeasurable_comp_iff
            (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 hu.aestronglyMeasurable)
         simpa [enorm_mul] using h1.enorm) |>.mpr (by filter_upwards [j7] with y hy; simp [hy])
       simp [j8, eZr hp0]
      ·
       have j9 : ∫⁻ y : R2, ‖K y‖ₑ < ⊤ := hK.2
       have j10 : ∀ x : R2,
         (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ) ^ p.toReal ≤
          (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
           ∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ ^ p.toReal := by
        intro x
        by_cases hp1eq : p.toReal = 1
        · simp [hp1eq]
        ·
         have j11 : 1 < p.toReal := lt_of_le_of_ne j5 (Ne.symm hp1eq)
         set q := p.toReal / (p.toReal - 1)
         have j12 : Real.HolderConjugate p.toReal q := Real.holderConjugate_iff.mpr ⟨j11, by
          have j4 : p.toReal - 1 ≠ 0 := by linarith
          simp only [q]; field_simp [j4]; ring⟩
         have j13 : ∀ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ =
           (‖K y‖ₑ ^ (1 / q)) * (‖K y‖ₑ ^ (1 / p.toReal) * ‖u (x - y)‖ₑ) := fun y => by
          rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := ‖K y‖ₑ)
           (1 / q) (1 / p.toReal) (by positivity) (by positivity),
           add_comm, one_div, one_div, j12.inv_add_inv_eq_one, eRo]
         simp_rw [j13]
         have ha1 : AEMeasurable (fun y : R2 => ‖K y‖ₑ ^ (1 / q)) volume :=
          hK.aestronglyMeasurable.enorm.pow_const _
         have ha2 : AEMeasurable (fun y : R2 => ‖K y‖ₑ ^ (1 / p.toReal) * ‖u (x - y)‖ₑ) volume :=
          (hK.aestronglyMeasurable.enorm.pow_const _).mul
           (((volume : Measure R2).measurePreserving_sub_left x).aestronglyMeasurable_comp_iff
            (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 hu.aestronglyMeasurable).enorm
         have j14 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume j12.symm ha1 ha2
         have j15 := eRp j14 hp0.le
         rw [eMr _ _ hp0.le] at j15
         have h1 : ((∫⁻ y : R2, (‖K y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q)) ^ p.toReal =
           (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) := by
          have hq0 : 0 < q := j12.symm.pos
          simp_rw [← eRm, one_div_mul_cancel hq0.ne', eRo]
          congr 1; simp only [q]; field_simp [(by linarith : p.toReal - 1 ≠ 0)]
         have h2 : ((∫⁻ y : R2, (‖K y‖ₑ ^ (1 / p.toReal) * ‖u (x - y)‖ₑ) ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal =
           ∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ ^ p.toReal := by
          rw [← eRm, one_div_mul_cancel hp0.ne', eRo]
          congr 1; ext y
          rw [eMr _ _ hp0.le, ← eRm,
           one_div_mul_cancel hp0.ne', eRo]
         rwa [h1, h2] at j15
       have j16 : AEMeasurable (fun q : R2 × R2 => ‖K q.2‖ₑ * ‖u (q.1 - q.2)‖ₑ ^ p.toReal)
         (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun q : R2 × R2 => u (q.1 - q.2)) (volume.prod volume) :=
         hu.aestronglyMeasurable.comp_quasiMeasurePreserving
          ((measurePreserving_sub_prod volume volume).quasiMeasurePreserving |> fun hmp =>
           Measure.quasiMeasurePreserving_fst.comp hmp)
        exact (hK.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
         (h1.enorm.pow_const p.toReal)
       calc
        (∫⁻ x : R2, (∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ) ^ p.toReal)
         ≤ ∫⁻ x : R2, (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
           ∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ ^ p.toReal := lintegral_mono j10
        _ = (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
           ∫⁻ x : R2, ∫⁻ y : R2, ‖K y‖ₑ * ‖u (x - y)‖ₑ ^ p.toReal :=
          lintegral_const_mul'' _ j16.lintegral_prod_right'
        _ = (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
           ∫⁻ y : R2, ‖K y‖ₑ * ∫⁻ x : R2, ‖u (x - y)‖ₑ ^ p.toReal := by
          rw [lintegral_lintegral_swap j16]
          congr 1; congr 1; ext y
          have j17 : AEMeasurable (fun x : R2 => ‖u (x - y)‖ₑ ^ p.toReal) volume := by
           have heq : (fun x : R2 => u (x - y)) = fun x => u (x + -y) := by ext x; rw [sub_eq_add_neg]
           have ha : AEStronglyMeasurable (fun x : R2 => u (x - y)) volume := by
            rw [heq]
            exact ((measurePreserving_add_right (volume : Measure R2) (-y)).aestronglyMeasurable_comp_iff
             (MeasurableEquiv.addRight (-y)).measurableEmbedding).2 hu.aestronglyMeasurable
           exact ha.enorm.pow_const p.toReal
          exact lintegral_const_mul'' _ j17
        _ = (∫⁻ y : R2, ‖K y‖ₑ) ^ (p.toReal - 1) *
           ((∫⁻ y : R2, ‖K y‖ₑ) * ∫⁻ x : R2, ‖u x‖ₑ ^ p.toReal) := by
          congr 1
          have htr : ∀ y : R2, (∫⁻ x : R2, ‖u (x - y)‖ₑ ^ p.toReal) = ∫⁻ x : R2, ‖u x‖ₑ ^ p.toReal := fun y => by
           have heq : (fun x : R2 => ‖u (x - y)‖ₑ ^ p.toReal) = fun x => ‖u (x + -y)‖ₑ ^ p.toReal := by
            ext x; rw [sub_eq_add_neg]
           rw [heq]
           exact (measurePreserving_add_right (volume : Measure R2) (-y)).lintegral_comp_emb
            (MeasurableEquiv.addRight (-y)).measurableEmbedding (fun x => ‖u x‖ₑ ^ p.toReal)
          simp_rw [htr]
          exact lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm
        _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) j9.ne) ?_
          refine ENNReal.mul_lt_top j9 ?_
          exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ne_of_gt (lt_of_lt_of_le zLt hp1)) hpinf).mp
           hu.eLpNorm_lt_top
     filter_upwards [ae_lt_top' (j2.lintegral_prod_right'.pow_const p.toReal) j6.ne] with x hx
     by_contra htop
     rw [not_lt, top_le_iff] at htop
     rw [htop, ENNReal.top_rpow_of_pos hp0] at hx
     exact lt_irrefl ⊤ hx
   filter_upwards [j3] with x hx
   refine ⟨hK.aestronglyMeasurable.mul
    (((volume : Measure R2).measurePreserving_sub_left x).aestronglyMeasurable_comp_iff
     (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 hu.aestronglyMeasurable), ?_⟩
   simpa [HasFiniteIntegral, enorm_mul] using hx
  filter_upwards [j1 hf, j1 hg] with x hfx hgx
  simp only [Pi.sub_apply, Ym]
  rw [← integral_sub hfx hgx]
  congr 1; ext y; ring
 rw [eLpNorm_congr_ae j0]
 exact Qq hp1 hK (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
lemma Yo {K : R2 → ℂ} (hK : Integrable K volume)
  {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
  (hsch : ∀ g : SchwartzMap R2 ℂ,
   eLpNorm (Ym K (g : R2 → ℂ)) p volume ≤ ENNReal.ofReal M * eLpNorm (g : R2 → ℂ) p volume)
  {f : R2 → ℂ} (hf : MemLp f p volume) :
  eLpNorm (Ym K f) p volume ≤ ENNReal.ofReal M * eLpNorm f p volume := by
 set K1 : ℝ := ∫ y : R2, ‖K y‖
 have hK1 : 0 ≤ K1 := iNn fun _ => nN _
 have j0 : ∀ ε : ℝ, 0 < ε →
   eLpNorm (Ym K f) p volume ≤
    ENNReal.ofReal M * eLpNorm f p volume + ENNReal.ofReal ((K1 + M) * ε) := by
  intro ε hε
  obtain ⟨g, hgsupp, hgcd, hdist⟩ := hf.exist_eLpNorm_sub_le hptop hp1 hε
  let gs : SchwartzMap R2 ℂ := hgsupp.toSchwartzMap hgcd
  have j1 : (gs : R2 → ℂ) = g := by ext x; simp [gs]
  have j2 : MemLp g p volume := hgcd.continuous.memLp_of_hasCompactSupport hgsupp
  have j3 : AEStronglyMeasurable (Ym K f) volume :=
   (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).integral_prod_right'
  have j4 : AEStronglyMeasurable (Ym K g) volume :=
   (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) j2.aestronglyMeasurable).integral_prod_right'
  have j5 : eLpNorm (Ym K f) p volume ≤
    eLpNorm (Ym K f - Ym K g) p volume + eLpNorm (Ym K g) p volume := by
   have heq : Ym K f = (Ym K f - Ym K g) + Ym K g := by ext x; simp
   conv_lhs => rw [heq]
   exact eLpNorm_add_le (j3.sub j4) j4 hp1
  have j6 : eLpNorm g p volume ≤ eLpNorm f p volume + eLpNorm (f - g) p volume := by
   have heq : g = f + (-(f - g)) := by ext x; simp
   conv_lhs => rw [heq]
   refine (eLpNorm_add_le hf.aestronglyMeasurable (hf.aestronglyMeasurable.sub j2.aestronglyMeasurable).neg hp1).trans ?_
   rw [eLpNorm_neg]
  have h1 := Yn hK hp1 hf j2
  have h2 : eLpNorm (Ym K g) p volume ≤ ENNReal.ofReal M * eLpNorm g p volume := by
   simpa [j1] using hsch gs
  calc
   eLpNorm (Ym K f) p volume
    ≤ ENNReal.ofReal K1 * eLpNorm (f - g) p volume + ENNReal.ofReal M * eLpNorm g p volume :=
     j5.trans (add_le_add h1 h2)
   _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal ε +
      ENNReal.ofReal M * (eLpNorm f p volume + ENNReal.ofReal ε) :=
     add_le_add (mul_le_mul' le_rfl hdist)
      (mul_le_mul' le_rfl (j6.trans (add_le_add le_rfl hdist)))
   _ = ENNReal.ofReal M * eLpNorm f p volume + ENNReal.ofReal ((K1 + M) * ε) := by
     rw [mul_add, ← oRm hK1, ← oRm hM,
      add_left_comm, ← eOa (mN hK1 hε.le) (mN hM hε.le)]
     congr 2; ring
 refine le_of_forall_pos_le_add fun δ hδ => ?_
 by_cases hKM : K1 + M = 0
 ·
  have h1 := j0 1 zLt
  rw [hKM, zero_mul, ENNReal.ofReal_zero, add_zero] at h1
  exact h1.trans (le_self_add)
 ·
  have j7 : 0 < K1 + M := lt_of_le_of_ne (add_nonneg hK1 hM) (Ne.symm hKM)
  obtain ⟨δr, hδr_pos, hδr_le⟩ : ∃ δr : ℝ, 0 < δr ∧ ENNReal.ofReal δr ≤ δ := by
   by_cases hdt : δ = ⊤
   · exact ⟨1, zLt, by simp [hdt]⟩
   · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hdt, by rw [eOr hdt]⟩
  have h1 := j0 (δr / (K1 + M)) (div_pos hδr_pos j7)
  rw [mul_div_cancel₀ _ j7.ne'] at h1
  exact h1.trans (add_le_add le_rfl hδr_le)
lemma Yp {p q : ℝ} (hp1 : 1 < p) (hconj : Real.HolderConjugate p q)
  {F : R2 → ℂ} (hF : MemLp F (ENNReal.ofReal p) volume) {C : ℝ} (hC : 0 ≤ C)
  (hdual : ∀ v : SimpleFunc R2 ℂ, MemLp v (ENNReal.ofReal q) volume →
   ‖∫ x : R2, F x * v x‖ ≤ C * (eLpNorm v (ENNReal.ofReal q) volume).toReal) :
  eLpNorm F (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C := by
 have j0 : 0 < p := by linarith
 have j1 : 0 < q := hconj.symm.pos
 have hq1 : 1 < q := by
  have h := hconj.inv_add_inv_eq_one
  have h1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h2 : q⁻¹ < 1 := by linarith [inv_pos.mpr j0]
  exact (inv_lt_one_iff₀.mp h2).resolve_left (by linarith)
 have j2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact oRl hp1.le
 have j3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact oRl hq1.le
 have j4 : ENNReal.ofReal p ≠ ⊤ := eNt
 have j5 : ENNReal.ofReal q ≠ ⊤ := eNt
 have j6 : ENNReal.ofReal p ≠ 0 := by positivity
 have j7 : ENNReal.ofReal q ≠ 0 := by positivity
 have j8 : ∀ ε : ℝ, 0 < ε → eLpNorm F (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C + 2 * ε) := by
  intro ε hε
  obtain ⟨u, hu_lt, hu_mem⟩ := hF.exists_simpleFunc_eLpNorm_sub_lt j4 (ENNReal.ofReal_pos.mpr hε).ne'
  let v : SimpleFunc R2 ℂ := u.map (fun c : ℂ =>
   if c = 0 then 0 else ((‖c‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ c)
  have j9 : ∀ x : R2, ‖v x‖ = ‖u x‖ ^ (p - 1) := fun x => by
   simp only [v, SimpleFunc.map_apply]
   by_cases h0 : u x = 0
   · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
   ·
    rw [if_neg h0, norm_mul, cNr, rNa,
     aOn (rRn (nN _) _), RCLike.norm_conj]
    have j10 : 0 < ‖u x‖ := norm_pos_iff.mpr h0
    rw [← Real.rpow_add_one j10.ne']
    congr 1; ring
  have j11 : ∀ x : R2, u x * v x = ((‖u x‖ ^ p : ℝ) : ℂ) := fun x => by
   simp only [v, SimpleFunc.map_apply]
   by_cases h0 : u x = 0
   · simp [h0, Real.zero_rpow j0.ne']
   ·
    rw [if_neg h0]
    have j10 : 0 < ‖u x‖ := norm_pos_iff.mpr h0
    calc
     u x * (((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (u x))
      = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * (u x * starRingEnd ℂ (u x)) := by ring
     _ = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * ((‖u x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
       rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two]
     _ = ((‖u x‖ ^ p : ℝ) : ℂ) := by
       rw [← Complex.ofReal_mul, ← Real.rpow_add j10]
       congr 2; ring
  have j12 : ∀ x : R2, ‖v x‖ₑ ^ q = ‖u x‖ₑ ^ p := fun x => by
   rw [eNn, eNn, ← oRc, ← oRc,
    cNn, cNn, j9 x,
    oRr (rRn (nN _) _) j1.le,
    oRr (nN _) j0.le,
    ← Real.rpow_mul (nN _)]
   congr 2
   have j13 : (p - 1) * q = p := by
    have h1 := hconj.inv_add_inv_eq_one
    field_simp [j0.ne', j1.ne'] at h1
    linarith
   exact j13
  have j14 : (∫⁻ x : R2, ‖u x‖ₑ ^ p) < ⊤ := by
   have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top j6 j4).mp hu_mem.eLpNorm_lt_top
   rwa [eTr j0.le] at this
  have j15 : MemLp v (ENNReal.ofReal q) volume := by
   refine ⟨v.aestronglyMeasurable, ?_⟩
   rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top j7 j5, eTr j1.le]
   simp_rw [j12]; exact j14
  have j16 : (eLpNorm v (ENNReal.ofReal q) volume).toReal =
    (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (p - 1) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm j7 j5, eLpNorm_eq_lintegral_rpow_enorm j6 j4,
    eTr j1.le, eTr j0.le]
   simp_rw [j12]
   rw [ENNReal.toReal_rpow, ← eRm]
   congr 2
   have h1 := hconj.inv_add_inv_eq_one
   field_simp [j0.ne', j1.ne'] at h1 ⊢
   linarith
  have j17 : Integrable (fun x : R2 => ‖u x‖ ^ p) volume := by
   refine ⟨(cId.rpow_const fun _ => Or.inr j0.le).comp_aestronglyMeasurable
    u.aestronglyMeasurable.norm, ?_⟩
   simp only [HasFiniteIntegral]
   have heq : ∀ x : R2, ‖‖u x‖ ^ p‖ₑ = ‖u x‖ₑ ^ p := fun x => by
    rw [rEn (rRn (nN _) _),
     eNn, ← oRc, cNn,
     oRr (nN _) j0.le]
   simp_rw [heq]; exact j14
  have j18 : Integrable (fun x : R2 => u x * v x) volume := by
   have heq : (fun x : R2 => u x * v x) = fun x => ((‖u x‖ ^ p : ℝ) : ℂ) := funext j11
   rw [heq]; exact j17.ofReal
  have j19 : ∀ {f1 f2 : R2 → ℂ}, MemLp f1 (ENNReal.ofReal p) volume →
    MemLp f2 (ENNReal.ofReal q) volume → Integrable (fun x : R2 => f1 x * f2 x) volume := fun {f1 f2} hf1 hf2 => by
   refine ⟨hf1.aestronglyMeasurable.mul hf2.aestronglyMeasurable, ?_⟩
   simp only [HasFiniteIntegral, enorm_mul]
   have j20 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf1.aestronglyMeasurable.enorm hf2.aestronglyMeasurable.enorm
   have j21 : (∫⁻ x : R2, ‖f1 x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x : R2, ‖f2 x‖ₑ ^ q) ^ (1 / q) =
     eLpNorm f1 (ENNReal.ofReal p) volume * eLpNorm f2 (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm j6 j4, eLpNorm_eq_lintegral_rpow_enorm j7 j5,
     eTr j0.le, eTr j1.le]
   rw [j21] at j20
   exact lt_of_le_of_lt j20 (ENNReal.mul_lt_top hf1.eLpNorm_lt_top hf2.eLpNorm_lt_top)
  have j22 : Integrable (fun x : R2 => F x * v x) volume := j19 hF j15
  have j23 : Integrable (fun x : R2 => (F x - u x) * v x) volume :=
   j19 (hF.sub hu_mem) j15
  have j24 : (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ p = ∫ x : R2, ‖u x‖ ^ p := by
   rw [eLpNorm_eq_lintegral_rpow_enorm j6 j4, eTr j0.le,
    ENNReal.toReal_rpow, ← eRm, one_div_mul_cancel j0.ne', eRo]
   rw [integral_eq_lintegral_of_nonneg_ae (Ev fun _ => rRn (nN _) _)
    j17.aestronglyMeasurable]
   congr 2; ext x
   rw [eNn, ← oRc, cNn,
    oRr (nN _) j0.le]
  have j25 : ‖∫ x : R2, (F x - u x) * v x‖ ≤
    (eLpNorm (F - (u : R2 → ℂ)) (ENNReal.ofReal p) volume).toReal * (eLpNorm v (ENNReal.ofReal q) volume).toReal :=
   (nI _).trans (Yl hconj (hF.sub hu_mem) j15)
  have j26 : (∫ x : R2, u x * v x) = (∫ x : R2, F x * v x) - ∫ x : R2, (F x - u x) * v x := by
   rw [← integral_sub j22 j23]; congr 1; ext x; ring
  have j27 : (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ p ≤
    (C + ε) * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (p - 1) := by
   have j28 : ‖∫ x : R2, u x * v x‖ = (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ p := by
    rw [j24]
    have heq : (∫ x : R2, u x * v x) = ((∫ x : R2, ‖u x‖ ^ p : ℝ) : ℂ) := by
     simp_rw [j11]
     simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm j17
    rw [heq, cNr, rNa, aOn (iNn fun _ => rRn (nN _) _)]
   have htri : ‖∫ x : R2, u x * v x‖ ≤ ‖∫ x : R2, F x * v x‖ + ‖∫ x : R2, (F x - u x) * v x‖ := by
    rw [j26]; exact norm_sub_le _ _
   have j29 : (eLpNorm (F - (u : R2 → ℂ)) (ENNReal.ofReal p) volume).toReal ≤ ε := by
    have j30 : eLpNorm (F - (u : R2 → ℂ)) (ENNReal.ofReal p) volume ≠ ⊤ :=
     (hF.sub hu_mem).eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le, eOr j30]
    exact hu_lt.le
   have j31 := hdual v j15
   rw [j16] at j31 j25
   have hnn : 0 ≤ (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (p - 1) := rRn ENNReal.toReal_nonneg _
   have hsub2 : (eLpNorm (F - (u : R2 → ℂ)) (ENNReal.ofReal p) volume).toReal *
     (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (p - 1) ≤
     ε * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (p - 1) :=
    mR j29 hnn
   linarith
  have j32 : (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤ C + ε := by
   set U := (eLpNorm u (ENNReal.ofReal p) volume).toReal
   by_cases hU : U = 0
   · rw [hU]; linarith
   ·
    have j33 : 0 < U := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hU)
    have j34 : U ^ p = U * U ^ (p - 1) := by
     rw [mul_comm, ← Real.rpow_add_one j33.ne']; congr 1; ring
    rw [j34] at j27
    exact le_of_mul_le_mul_right j27 (Real.rpow_pos_of_pos j33 _)
  have j35 : eLpNorm F (ENNReal.ofReal p) volume ≤
    eLpNorm (F - (u : R2 → ℂ)) (ENNReal.ofReal p) volume + eLpNorm u (ENNReal.ofReal p) volume := by
   have heq : F = (F - (u : R2 → ℂ)) + (u : R2 → ℂ) := by ext x; simp
   conv_lhs => rw [heq]
   exact eLpNorm_add_le (hF.aestronglyMeasurable.sub hu_mem.aestronglyMeasurable) hu_mem.aestronglyMeasurable j2
  have j36 : eLpNorm u (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C + ε) := by
   rw [← eOr hu_mem.eLpNorm_lt_top.ne]
   exact oRl j32
  calc
   eLpNorm F (ENNReal.ofReal p) volume
    ≤ ENNReal.ofReal ε + ENNReal.ofReal (C + ε) := j35.trans (add_le_add hu_lt.le j36)
   _ = ENNReal.ofReal (C + 2 * ε) := by
     rw [← eOa hε.le (by linarith)]; congr 1; ring
 refine le_of_forall_pos_le_add fun δ hδ => ?_
 obtain ⟨δr, hδr_pos, hδr_le⟩ : ∃ δr : ℝ, 0 < δr ∧ ENNReal.ofReal δr ≤ δ := by
  by_cases hdt : δ = ⊤
  · exact ⟨1, zLt, by simp [hdt]⟩
  · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hdt, by rw [eOr hdt]⟩
 have h1 := j8 (δr / 2) (by linarith)
 rw [show C + 2 * (δr / 2) = C + δr by ring, eOa hC hδr_pos.le] at h1
 exact h1.trans (add_le_add le_rfl hδr_le)
set_option maxHeartbeats 800000 in
lemma Yq {K : R2 → ℂ} (hK : Integrable K volume)
  {p₀ α₁ θ M₀ M₁ : ℝ} (hp0 : 1 < p₀) (hα1_nn : 0 ≤ α₁) (hα1_lt : α₁ < 1 / p₀)
  (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
  (hbd0 : ∀ u : R2 → ℂ, MemLp u (ENNReal.ofReal p₀) volume →
   eLpNorm (Ym K u) (ENNReal.ofReal p₀) volume ≤
    ENNReal.ofReal M₀ * eLpNorm u (ENNReal.ofReal p₀) volume)
  (j74 : ∀ u : R2 → ℂ,
   MemLp u (if α₁ = 0 then ∞ else ENNReal.ofReal (1 / α₁)) volume →
   eLpNorm (Ym K u) (if α₁ = 0 then ∞ else ENNReal.ofReal (1 / α₁)) volume ≤
    ENNReal.ofReal M₁ * eLpNorm u (if α₁ = 0 then ∞ else ENNReal.ofReal (1 / α₁)) volume) :
  let α := (1 - θ) * (1 / p₀) + θ * α₁
  let p := 1 / α
  ∀ f : R2 → ℂ, MemLp f (ENNReal.ofReal p) volume →
   eLpNorm (Ym K f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f (ENNReal.ofReal p) volume := by
 intro α p f hf
 have j0 : 0 < p₀ := by linarith
 have hα0_lt1 : 1 / p₀ < 1 := (div_lt_one j0).mpr hp0
 have hα_pos : 0 < α := by
  have h1 : 0 < (1 - θ) * (1 / p₀) := mul_pos (by linarith) (by positivity)
  have h2 : 0 ≤ θ * α₁ := mN hθ0.le hα1_nn
  linarith
 have hα_lt1 : α < 1 := by
  have h1 : α < (1 - θ) * (1 / p₀) + θ * (1 / p₀) := by nlinarith
  linarith [show (1 - θ) * (1 / p₀) + θ * (1 / p₀) = 1 / p₀ by ring]
 have hp1 : 1 < p := (one_lt_div hα_pos).mpr hα_lt1
 have j1 : 0 < p := by linarith
 have j2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact oRl hp1.le
 have j3 : ENNReal.ofReal p ≠ ⊤ := eNt
 have j4 : ENNReal.ofReal p ≠ 0 := by positivity
 set q : ℝ := p / (p - 1)
 have j5 : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp1, by
  have j6 : p - 1 ≠ 0 := by linarith
  simp only [q]; field_simp [j6]; ring⟩
 have j7 : 0 < q := j5.symm.pos
 have j8 : ENNReal.ofReal q ≠ ⊤ := eNt
 have j9 : ENNReal.ofReal q ≠ 0 := by positivity
 set Mθ : ℝ := M₀ ^ (1 - θ) * M₁ ^ θ
 have hMθ_nn : 0 ≤ Mθ := mN (rRn hM0 _) (rRn hM1 _)
 have j10 : ∀ (u v : SimpleFunc R2 ℂ),
   MemLp u (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal q) volume →
   ‖∫ x : R2, Ym K u x * v x‖ ≤
    Mθ * (eLpNorm u (ENNReal.ofReal p) volume).toReal *
     (eLpNorm v (ENNReal.ofReal q) volume).toReal := by
  intro u v hu hv
  set U := (eLpNorm u (ENNReal.ofReal p) volume).toReal
  set V := (eLpNorm v (ENNReal.ofReal q) volume).toReal
  by_cases hU0 : U = 0
  ·
   have j11 : (u : R2 → ℂ) =ᵐ[volume] 0 := by
    have he0 : eLpNorm u (ENNReal.ofReal p) volume = 0 := by
     have := congr_arg ENNReal.ofReal hU0
     rwa [eOr hu.eLpNorm_lt_top.ne, ENNReal.ofReal_zero] at this
    exact (eLpNorm_eq_zero_iff hu.aestronglyMeasurable j4).mp he0
   have j12 : Ym K u =ᵐ[volume] 0 := by
    have h1 := Yn hK j2 hu (MemLp.zero (p := ENNReal.ofReal p) (μ := volume))
    have h2 : eLpNorm ((u : R2 → ℂ) - (0 : R2 → ℂ)) (ENNReal.ofReal p) volume = 0 := by
     rw [sub_zero]; exact (eLpNorm_eq_zero_iff hu.aestronglyMeasurable j4).mpr j11
    rw [h2, mul_zero, nonpos_iff_eq_zero] at h1
    have j13 : Ym K u - Ym K 0 = Ym K u := by ext x; simp [Ym]
    rw [j13] at h1
    exact (eLpNorm_eq_zero_iff
     ((hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hu.aestronglyMeasurable).integral_prod_right')
     j4).mp h1
   have j14 : (∫ x : R2, Ym K u x * v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [j12] with x hx; simp [hx]
   rw [j14, norm_zero, hU0]; simp
  by_cases hV0 : V = 0
  ·
   have j15 : (v : R2 → ℂ) =ᵐ[volume] 0 := by
    have he0 : eLpNorm v (ENNReal.ofReal q) volume = 0 := by
     have := congr_arg ENNReal.ofReal hV0
     rwa [eOr hv.eLpNorm_lt_top.ne, ENNReal.ofReal_zero] at this
    exact (eLpNorm_eq_zero_iff hv.aestronglyMeasurable j9).mp he0
   have j14 : (∫ x : R2, Ym K u x * v x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [j15] with x hx; simp [hx]
   rw [j14, norm_zero, hV0]; simp
  have j16 : 0 < U := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hU0)
  have j17 : 0 < V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
  let u₁ : SimpleFunc R2 ℂ := u.map (fun c => ((U⁻¹ : ℝ) : ℂ) * c)
  let v₁ : SimpleFunc R2 ℂ := v.map (fun c => ((V⁻¹ : ℝ) : ℂ) * c)
  have j18 : eLpNorm u₁ (ENNReal.ofReal p) volume = 1 := by
   have heq : (u₁ : R2 → ℂ) = ((U⁻¹ : ℝ) : ℂ) • (u : R2 → ℂ) := by ext x; simp [u₁, sEq]
   rw [heq, eLpNorm_const_smul, eNn, ← oRc, cNn,
    cNr, rNa, aOn (inv_pos.mpr j16).le,
    ← eOr hu.eLpNorm_lt_top.ne, ← oRm (inv_pos.mpr j16).le,
    inv_mul_cancel₀ j16.ne', ENNReal.ofReal_one]
  have j19 : eLpNorm v₁ (ENNReal.ofReal q) volume = 1 := by
   have heq : (v₁ : R2 → ℂ) = ((V⁻¹ : ℝ) : ℂ) • (v : R2 → ℂ) := by ext x; simp [v₁, sEq]
   rw [heq, eLpNorm_const_smul, eNn, ← oRc, cNn,
    cNr, rNa, aOn (inv_pos.mpr j17).le,
    ← eOr hv.eLpNorm_lt_top.ne, ← oRm (inv_pos.mpr j17).le,
    inv_mul_cancel₀ j17.ne', ENNReal.ofReal_one]
  suffices hunit : ‖∫ x : R2, Ym K u₁ x * v₁ x‖ ≤ Mθ by
   have j20 : (∫ x : R2, Ym K u₁ x * v₁ x) =
     (((U⁻¹ * V⁻¹ : ℝ) : ℂ)) * ∫ x : R2, Ym K u x * v x := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [u₁, v₁, SimpleFunc.map_apply, Ym]
    have j21 : (∫ y : R2, K y * (((U⁻¹ : ℝ) : ℂ) * u (x - y))) =
      ((U⁻¹ : ℝ) : ℂ) * ∫ y : R2, K y * u (x - y) := by
     rw [← integral_const_mul]; congr 1; ext y; ring
    rw [j21]; push_cast; ring
   rw [j20, norm_mul, cNr, rNa, aOp (by positivity)] at hunit
   have hmul := mL hunit (mul_pos j16 j17).le
   have hlhs : U * V * (U⁻¹ * V⁻¹ * ‖∫ x : R2, Ym K u x * v x‖) =
     ‖∫ x : R2, Ym K u x * v x‖ := by field_simp [j16.ne', j17.ne']
   linarith
  classical
  set Su := u₁.range.erase 0
  set Sv := v₁.range.erase 0
  let αz : ℂ → ℂ := fun z => (1 - z) * ((1 / p₀ : ℝ) : ℂ) + z * (α₁ : ℂ)
  let βz : ℂ → ℂ := fun z => 1 - αz z
  let j22 : ℂ → ℂ → ℂ := fun a z =>
   Complex.exp ((p : ℂ) * αz z * (Real.log ‖a‖ : ℂ)) * (a / (‖a‖ : ℂ))
  let j23 : ℂ → ℂ → ℂ := fun b z =>
   Complex.exp ((q : ℂ) * βz z * (Real.log ‖b‖ : ℂ)) * (b / (‖b‖ : ℂ))
  let uz : ℂ → R2 → ℂ := fun z x =>
   if u₁ x = 0 then 0 else j22 (u₁ x) z
  let vz : ℂ → R2 → ℂ := fun z x =>
   if v₁ x = 0 then 0 else j23 (v₁ x) z
  have j24 : ∀ a ∈ Su, volume (u₁ ⁻¹' {a}) < ⊤ := by
   intro a ha
   have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
   have j25 : (0 : ℝ≥0∞) < ‖a‖ₑ ^ p := by
    rw [eNn, ← oRc, cNn,
     oRr (nN _) j1.le]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) p)
   have hle : ‖a‖ₑ ^ p * volume (u₁ ⁻¹' {a}) ≤ ∫⁻ x : R2, ‖u₁ x‖ₑ ^ p := by
    calc
     ‖a‖ₑ ^ p * volume (u₁ ⁻¹' {a})
      = ∫⁻ x in u₁ ⁻¹' {a}, ‖a‖ₑ ^ p := (setLIntegral_const _ _).symm
     _ = ∫⁻ x in u₁ ⁻¹' {a}, ‖u₁ x‖ₑ ^ p :=
       setLIntegral_congr_fun (u₁.measurableSet_fiber a) fun x hx => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx; rw [hx]
     _ ≤ ∫⁻ x in Set.univ, ‖u₁ x‖ₑ ^ p := lintegral_mono_set (subset_univ _)
     _ = ∫⁻ x : R2, ‖u₁ x‖ₑ ^ p := setLIntegral_univ _
   have j26 : (∫⁻ x : R2, ‖u₁ x‖ₑ ^ p) < ⊤ := by
    have h1 : eLpNorm u₁ (ENNReal.ofReal p) volume < ⊤ := by rw [j18]; exact ENNReal.one_lt_top
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top j4 j3).mp h1
    rwa [eTr j1.le] at h2
   by_contra htop
   rw [not_lt, top_le_iff] at htop
   rw [htop, ENNReal.mul_top j25.ne'] at hle
   exact not_lt_of_ge hle j26
  have j27 : ∀ b ∈ Sv, volume (v₁ ⁻¹' {b}) < ⊤ := by
   intro b hb
   have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
   have j25 : (0 : ℝ≥0∞) < ‖b‖ₑ ^ q := by
    rw [eNn, ← oRc, cNn,
     oRr (nN _) j7.le]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb0) q)
   have hle : ‖b‖ₑ ^ q * volume (v₁ ⁻¹' {b}) ≤ ∫⁻ x : R2, ‖v₁ x‖ₑ ^ q := by
    calc
     ‖b‖ₑ ^ q * volume (v₁ ⁻¹' {b})
      = ∫⁻ x in v₁ ⁻¹' {b}, ‖b‖ₑ ^ q := (setLIntegral_const _ _).symm
     _ = ∫⁻ x in v₁ ⁻¹' {b}, ‖v₁ x‖ₑ ^ q :=
       setLIntegral_congr_fun (v₁.measurableSet_fiber b) fun x hx => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx; rw [hx]
     _ ≤ ∫⁻ x in Set.univ, ‖v₁ x‖ₑ ^ q := lintegral_mono_set (subset_univ _)
     _ = ∫⁻ x : R2, ‖v₁ x‖ₑ ^ q := setLIntegral_univ _
   have j26 : (∫⁻ x : R2, ‖v₁ x‖ₑ ^ q) < ⊤ := by
    have h1 : eLpNorm v₁ (ENNReal.ofReal q) volume < ⊤ := by rw [j19]; exact ENNReal.one_lt_top
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top j9 j8).mp h1
    rwa [eTr j7.le] at h2
   by_contra htop
   rw [not_lt, top_le_iff] at htop
   rw [htop, ENNReal.mul_top j25.ne'] at hle
   exact not_lt_of_ge hle j26
  let j28 : ℂ → R2 → ℂ := fun a => (u₁ ⁻¹' {a}).indicator (fun _ => (1 : ℂ))
  let j29 : ℂ → R2 → ℂ := fun b => (v₁ ⁻¹' {b}).indicator (fun _ => (1 : ℂ))
  let Iab : ℂ → ℂ → ℂ := fun a b => ∫ x : R2, Ym K (j28 a) x * j29 b x
  let F : ℂ → ℂ := fun z => ∑ a ∈ Su, ∑ b ∈ Sv, j22 a z * j23 b z * Iab a b
  have j30 : ∀ z x, uz z x = ∑ a ∈ Su, j22 a z * j28 a x := fun z x => by
   simp only [uz, j28]
   by_cases h0 : u₁ x = 0
   ·
    rw [if_pos h0]; symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [Set.indicator_of_notMem (by simp [h0, ha0.symm]), mul_zero]
   ·
    rw [if_neg h0]; symm
    have j31 : u₁ x ∈ Su := Finset.mem_erase.mpr ⟨h0, u₁.mem_range_self x⟩
    rw [Finset.sum_eq_single (u₁ x)]
    · rw [Set.indicator_of_mem (by simp), mul_one]
    ·
     intro a _ hne
     rw [Set.indicator_of_notMem (by simp [hne.symm]), mul_zero]
    · intro hnot; exact absurd j31 hnot
  have j32 : ∀ z x, vz z x = ∑ b ∈ Sv, j23 b z * j29 b x := fun z x => by
   simp only [vz, j29]
   by_cases h0 : v₁ x = 0
   ·
    rw [if_pos h0]; symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    rw [Set.indicator_of_notMem (by simp [h0, hb0.symm]), mul_zero]
   ·
    rw [if_neg h0]; symm
    have j31 : v₁ x ∈ Sv := Finset.mem_erase.mpr ⟨h0, v₁.mem_range_self x⟩
    rw [Finset.sum_eq_single (v₁ x)]
    · rw [Set.indicator_of_mem (by simp), mul_one]
    ·
     intro b _ hne
     rw [Set.indicator_of_notMem (by simp [hne.symm]), mul_zero]
    · intro hnot; exact absurd j31 hnot
  have j33 : ∀ a ∈ Su, Integrable (j28 a) volume := fun a ha =>
   integrable_indicator_iff (u₁.measurableSet_fiber a) |>.mpr (integrableOn_const (hs := (j24 a ha).ne))
  have j34 : ∀ b ∈ Sv, Integrable (j29 b) volume := fun b hb =>
   integrable_indicator_iff (v₁.measurableSet_fiber b) |>.mpr (integrableOn_const (hs := (j27 b hb).ne))
  have j35 : ∀ a ∈ Su, ∀ x : R2, ‖Ym K (j28 a) x‖ ≤ ∫ y : R2, ‖K y‖ := fun a _ x => by
   refine (nI _).trans ?_
   refine integral_mono ?_ hK.norm fun y => ?_
   ·
    refine hK.norm.mono' ?_ (Ev fun y => ?_)
    ·
     exact (hK.aestronglyMeasurable.mul
      (((volume : Measure R2).measurePreserving_sub_left x).aestronglyMeasurable_comp_iff
       (MeasurableEquiv.subLeft x).measurableEmbedding |>.2
       ((measurable_const.indicator (u₁.measurableSet_fiber a)).aestronglyMeasurable))).norm
    ·
     rw [rNa, aOn (nN _), norm_mul]
     refine mul_le_of_le_one_right (nN _) ?_
     by_cases hm : x - y ∈ u₁ ⁻¹' {a} <;> simp [j28, hm]
   ·
    rw [norm_mul]
    refine mul_le_of_le_one_right (nN _) ?_
    by_cases hm : x - y ∈ u₁ ⁻¹' {a} <;> simp [j28, hm]
  have j36 : ∀ a ∈ Su, ∀ b ∈ Sv, Integrable (fun x : R2 => Ym K (j28 a) x * j29 b x) volume :=
   fun a ha b hb => by
    refine ((j34 b hb).norm.const_mul (∫ y : R2, ‖K y‖)).mono' ?_ (Ev fun x => ?_)
    ·
     exact (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (j33 a ha).aestronglyMeasurable).integral_prod_right'.mul (j34 b hb).aestronglyMeasurable
    ·
     rw [norm_mul]
     exact mR (j35 a ha x) (nN _)
  have j37 : ∀ z : ℂ, F z = ∫ x : R2, Ym K (uz z) x * vz z x := fun z => by
   have j38 : ∀ x : R2, Ym K (uz z) x = ∑ a ∈ Su, j22 a z * Ym K (j28 a) x := fun x => by
    simp only [Ym]
    have heq : (fun y : R2 => K y * uz z (x - y)) =
      fun y => ∑ a ∈ Su, j22 a z * (K y * j28 a (x - y)) := by
     ext y; rw [j30 z (x - y), Finset.mul_sum]; congr 1; ext a; ring
    rw [heq, integral_finsetSum Su fun a ha => ?_]
    · congr 1; ext a; exact integral_const_mul _ _
    ·
     refine (hK.norm.const_mul ‖j22 a z‖).mono' ?_ (Ev fun y => ?_)
     ·
      exact (hK.aestronglyMeasurable.mul
       (((volume : Measure R2).measurePreserving_sub_left x).aestronglyMeasurable_comp_iff
        (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 (j33 a ha).aestronglyMeasurable)).const_mul _
     ·
      calc
       ‖j22 a z * (K y * j28 a (x - y))‖
        = ‖j22 a z‖ * (‖K y‖ * ‖j28 a (x - y)‖) := by rw [norm_mul, norm_mul (K y)]
       _ ≤ ‖j22 a z‖ * (‖K y‖ * 1) := by
         gcongr
         by_cases hm : x - y ∈ u₁ ⁻¹' {a} <;> simp [j28, hm]
       _ = ‖j22 a z‖ * ‖K y‖ := by ring
   have j39 : (fun x : R2 => Ym K (uz z) x * vz z x) =
     fun x => ∑ a ∈ Su, ∑ b ∈ Sv, (j22 a z * j23 b z) * (Ym K (j28 a) x * j29 b x) := by
    ext x; rw [j38 x, j32 z x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
   rw [j39, integral_finsetSum Su fun a ha => integrable_finsetSum Sv fun b hb => (j36 a ha b hb).const_mul _]
   refine Finset.sum_congr rfl fun a ha => ?_
   rw [integral_finsetSum Sv fun b hb => (j36 a ha b hb).const_mul _]
   refine Finset.sum_congr rfl fun b hb => ?_
   rw [integral_const_mul]
  have j40 : F (θ : ℂ) = ∫ x : R2, Ym K u₁ x * v₁ x := by
   rw [j37 (θ : ℂ)]
   have huz_θ : uz (θ : ℂ) = u₁ := by
    ext x; simp only [uz]
    by_cases h0 : u₁ x = 0
    · simp [h0]
    ·
     rw [if_neg h0]
     have hαθ : (p : ℂ) * αz (θ : ℂ) = 1 := by
      have h1 : αz (θ : ℂ) = (α : ℂ) := by simp only [αz, α]; push_cast; ring
      rw [h1]; simp only [p]; push_cast; field_simp [hα_pos.ne']
     simp only [j22, hαθ, one_mul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr h0)]
     have hne : (‖u₁ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
     exact mul_div_cancel₀ _ hne
   have hvz_θ : vz (θ : ℂ) = v₁ := by
    ext x; simp only [vz]
    by_cases h0 : v₁ x = 0
    · simp [h0]
    ·
     rw [if_neg h0]
     have hβθ : (q : ℂ) * βz (θ : ℂ) = 1 := by
      have h1 : βz (θ : ℂ) = ((1 - α : ℝ) : ℂ) := by simp only [βz, αz, α]; push_cast; ring
      have j41 : q * (1 - α) = 1 := by
       simp only [q, p]
       have j42 : 1 / α - 1 ≠ 0 := by
        rw [sub_ne_zero, one_div]; exact inv_ne_one.mpr hα_lt1.ne
       field_simp [hα_pos.ne', j42, (by linarith : 1 - α ≠ 0)]
      rw [h1, ← Complex.ofReal_mul, j41, Complex.ofReal_one]
     simp only [j23, hβθ, one_mul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr h0)]
     have hne : (‖v₁ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
     exact mul_div_cancel₀ _ hne
   rw [huz_θ, hvz_θ]
  have j43 : Differentiable ℂ F := by
   refine Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ => ?_
   have hα_d : Differentiable ℂ αz :=
    ((differentiable_const 1).sub differentiable_id).mul_const _ |>.add (differentiable_id.mul_const _)
   have hβ_d : Differentiable ℂ βz := (differentiable_const 1).sub hα_d
   have j44 : Differentiable ℂ (j22 a) :=
    (Complex.differentiable_exp.comp (((hα_d.const_mul _).mul_const _))).mul_const _
   have j45 : Differentiable ℂ (j23 b) :=
    (Complex.differentiable_exp.comp (((hβ_d.const_mul _).mul_const _))).mul_const _
   exact (j44.mul j45).mul_const _
  have j46 : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
   refine ⟨∑ a ∈ Su, ∑ b ∈ Sv, (max 1 (‖a‖ ^ (p * (1 / p₀)))) * (max 1 (‖b‖ ^ q)) * ‖Iab a b‖, ?_⟩
   rintro _ ⟨z, hz, rfl⟩
   simp only [Function.comp_apply, F]
   refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_))
   have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
   have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
   have j47 : 0 < ‖a‖ := norm_pos_iff.mpr ha0
   have j48 : 0 < ‖b‖ := norm_pos_iff.mpr hb0
   have hα_re : (αz z).re = (1 - z.re) * (1 / p₀) + z.re * α₁ := by simp [αz]
   have hβ_re : (βz z).re = 1 - (αz z).re := by simp [βz]
   have hα_bd : 0 ≤ (αz z).re ∧ (αz z).re ≤ 1 / p₀ := by
    rw [hα_re]; exact ⟨by nlinarith [hz.1, hz.2, j0], by nlinarith [hz.1, hz.2]⟩
   have hβ_bd : 0 ≤ (βz z).re ∧ (βz z).re ≤ 1 := by
    rw [hβ_re]; exact ⟨by linarith [hα_bd.2, hα0_lt1], by linarith [hα_bd.1]⟩
   have hnu : ‖j22 a z‖ ≤ max 1 (‖a‖ ^ (p * (1 / p₀))) := by
    simp only [j22, norm_mul, Complex.norm_exp, norm_div, cNr, rNa,
     aOp j47, div_self j47.ne', mul_one]
    have hre : ((p : ℂ) * αz z * (Real.log ‖a‖ : ℂ)).re = (p * (αz z).re) * Real.log ‖a‖ := by simp
    rw [hre, mul_comm _ (Real.log ‖a‖), ← Real.rpow_def_of_pos j47]
    rcases le_total 1 ‖a‖ with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith [hα_bd.2])).trans (lMr _ _)
    · exact (Real.rpow_le_one j47.le h1 (by nlinarith [hα_bd.1])).trans (lMl _ _)
   have hnv : ‖j23 b z‖ ≤ max 1 (‖b‖ ^ q) := by
    simp only [j23, norm_mul, Complex.norm_exp, norm_div, cNr, rNa,
     aOp j48, div_self j48.ne', mul_one]
    have hre : ((q : ℂ) * βz z * (Real.log ‖b‖ : ℂ)).re = (q * (βz z).re) * Real.log ‖b‖ := by simp
    rw [hre, mul_comm _ (Real.log ‖b‖), ← Real.rpow_def_of_pos j48]
    rcases le_total 1 ‖b‖ with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith [hβ_bd.2])).trans (lMr _ _)
    · exact (Real.rpow_le_one j48.le h1 (by nlinarith [hβ_bd.1])).trans (lMl _ _)
   rw [norm_mul, norm_mul]
   exact mR (mul_le_mul hnu hnv (nN _) (lTr zero_le_one (lMl _ _)))
    (nN _)
  have j49 : ∀ a ∈ Su, ∀ z : ℂ, ‖j22 a z‖ = ‖a‖ ^ (p * (αz z).re) := fun a ha z => by
   have j47 : 0 < ‖a‖ := norm_pos_iff.mpr (Finset.mem_erase.mp ha).1
   simp only [j22, norm_mul, Complex.norm_exp, norm_div, cNr, rNa,
    aOp j47, div_self j47.ne', mul_one]
   have hre : ((p : ℂ) * αz z * (Real.log ‖a‖ : ℂ)).re = Real.log ‖a‖ * (p * (αz z).re) := by simp; ring
   rw [hre, ← Real.rpow_def_of_pos j47]
  have j50 : ∀ b ∈ Sv, ∀ z : ℂ, ‖j23 b z‖ = ‖b‖ ^ (q * (βz z).re) := fun b hb z => by
   have j48 : 0 < ‖b‖ := norm_pos_iff.mpr (Finset.mem_erase.mp hb).1
   simp only [j23, norm_mul, Complex.norm_exp, norm_div, cNr, rNa,
    aOp j48, div_self j48.ne', mul_one]
   have hre : ((q : ℂ) * βz z * (Real.log ‖b‖ : ℂ)).re = Real.log ‖b‖ * (q * (βz z).re) := by simp; ring
   rw [hre, ← Real.rpow_def_of_pos j48]
  have j51 : ∀ z : ℂ, AEStronglyMeasurable (uz z) volume := fun z => by
   have heq : uz z = ∑ a ∈ Su, j22 a z • j28 a := by
    ext x; rw [j30 z x, Finset.sum_apply]; simp [Pi.smul_apply, sEq]
   rw [heq]; exact Finset.aestronglyMeasurable_sum Su fun a ha => (j33 a ha).aestronglyMeasurable.const_smul _
  have j52 : ∀ z : ℂ, AEStronglyMeasurable (vz z) volume := fun z => by
   have heq : vz z = ∑ b ∈ Sv, j23 b z • j29 b := by
    ext x; rw [j32 z x, Finset.sum_apply]; simp [Pi.smul_apply, sEq]
   rw [heq]; exact Finset.aestronglyMeasurable_sum Sv fun b hb => (j34 b hb).aestronglyMeasurable.const_smul _
  have j53 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ M₀ := by
   intro z hz
   have j54 : z.re = 0 := hz
   have hα0 : (αz z).re = 1 / p₀ := by simp [αz, j54]
   have hβ0 : (βz z).re = 1 - 1 / p₀ := by simp [βz, hα0]
   set q₀ : ℝ := p₀ / (p₀ - 1)
   have j55 : Real.HolderConjugate p₀ q₀ := Real.holderConjugate_iff.mpr ⟨hp0, by
    have j6 : p₀ - 1 ≠ 0 := by linarith
    simp only [q₀]; field_simp [j6]; ring⟩
   have j56 : 0 < q₀ := j55.symm.pos
   have j57 : eLpNorm (uz z) (ENNReal.ofReal p₀) volume = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
     eTr j0.le]
    have hpt : ∀ x : R2, ‖uz z x‖ₑ ^ p₀ = ‖u₁ x‖ₑ ^ p := fun x => by
     simp only [uz]
     by_cases h0 : u₁ x = 0
     · simp [h0, eZr j0, eZr j1]
     ·
      rw [if_neg h0, eNn, eNn, ← oRc,
       ← oRc, cNn, cNn,
       j49 (u₁ x) (Finset.mem_erase.mpr ⟨h0, u₁.mem_range_self x⟩) z, hα0,
       oRr (rRn (nN _) _) j0.le,
       oRr (nN _) j1.le,
       ← Real.rpow_mul (nN _)]
      congr 2; field_simp [j0.ne']
    simp_rw [hpt]
    have h1 := j18
    rw [eLpNorm_eq_lintegral_rpow_enorm j4 j3, eTr j1.le] at h1
    have h2 := congr_arg (fun r : ℝ≥0∞ => r ^ p) h1
    rw [← eRm, one_div_mul_cancel j1.ne', eRo, ENNReal.one_rpow] at h2
    rw [h2, ENNReal.one_rpow]
   have j58 : eLpNorm (vz z) (ENNReal.ofReal q₀) volume = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
     eTr j56.le]
    have hpt : ∀ x : R2, ‖vz z x‖ₑ ^ q₀ = ‖v₁ x‖ₑ ^ q := fun x => by
     simp only [vz]
     by_cases h0 : v₁ x = 0
     · simp [h0, eZr j56, eZr j7]
     ·
      rw [if_neg h0, eNn, eNn, ← oRc,
       ← oRc, cNn, cNn,
       j50 (v₁ x) (Finset.mem_erase.mpr ⟨h0, v₁.mem_range_self x⟩) z, hβ0,
       oRr (rRn (nN _) _) j56.le,
       oRr (nN _) j7.le,
       ← Real.rpow_mul (nN _)]
      congr 2
      have h1 : (1 - 1 / p₀) * q₀ = 1 := by
       simp only [q₀]; field_simp [j0.ne', (by linarith : p₀ - 1 ≠ 0)]
      rw [mul_assoc, h1, mul_one]
    simp_rw [hpt]
    have h1 := j19
    rw [eLpNorm_eq_lintegral_rpow_enorm j9 j8, eTr j7.le] at h1
    have h2 := congr_arg (fun r : ℝ≥0∞ => r ^ q) h1
    rw [← eRm, one_div_mul_cancel j7.ne', eRo, ENNReal.one_rpow] at h2
    rw [h2, ENNReal.one_rpow]
   have j59 : MemLp (uz z) (ENNReal.ofReal p₀) volume :=
    ⟨j51 z, by rw [j57]; exact ENNReal.one_lt_top⟩
   have j60 : MemLp (vz z) (ENNReal.ofReal q₀) volume :=
    ⟨j52 z, by rw [j58]; exact ENNReal.one_lt_top⟩
   have j61 : MemLp (Ym K (uz z)) (ENNReal.ofReal p₀) volume :=
    ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (j51 z)).integral_prod_right',
     lt_of_le_of_lt (hbd0 (uz z) j59) (by rw [j57, mul_one]; exact ENNReal.ofReal_lt_top)⟩
   rw [j37 z]
   refine (nI _).trans ?_
   have j62 := Yl j55 j61 j60
   have h1 : (eLpNorm (Ym K (uz z)) (ENNReal.ofReal p₀) volume).toReal ≤ M₀ := by
    have hb := hbd0 (uz z) j59
    rw [j57, mul_one] at hb
    rw [← ENNReal.ofReal_le_ofReal_iff hM0, eOr j61.eLpNorm_lt_top.ne]
    exact hb
   have h2 : (eLpNorm (vz z) (ENNReal.ofReal q₀) volume).toReal = 1 := by rw [j58]; simp
   calc
    (∫ x : R2, ‖Ym K (uz z) x * vz z x‖)
     ≤ (eLpNorm (Ym K (uz z)) (ENNReal.ofReal p₀) volume).toReal *
       (eLpNorm (vz z) (ENNReal.ofReal q₀) volume).toReal := j62
    _ ≤ M₀ := by rw [h2, mul_one]; exact h1
  have j63 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ M₁ := by
   intro z hz
   have j54 : z.re = 1 := hz
   have hα1z : (αz z).re = α₁ := by simp [αz, j54]
   have hβ1z : (βz z).re = 1 - α₁ := by simp [βz, hα1z]
   by_cases hα1_0 : α₁ = 0
   ·
    have j64 : eLpNorm (uz z) ∞ volume ≤ 1 := by
     rw [eLpNorm_exponent_top]
     refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Ev fun x => ?_)).trans (by simp)
     simp only [uz]
     by_cases h0 : u₁ x = 0
     · simp [h0]
     ·
      rw [if_neg h0, j49 (u₁ x) (Finset.mem_erase.mpr ⟨h0, u₁.mem_range_self x⟩) z,
       hα1z, hα1_0, mul_zero, Real.rpow_zero]
    have j65 : eLpNorm (vz z) 1 volume = 1 := by
     rw [eLpNorm_one_eq_lintegral_enorm]
     have hpt : ∀ x : R2, ‖vz z x‖ₑ = ‖v₁ x‖ₑ ^ q := fun x => by
      simp only [vz]
      by_cases h0 : v₁ x = 0
      · simp [h0, eZr j7]
      ·
       rw [if_neg h0, eNn, eNn, ← oRc,
        ← oRc, cNn, cNn,
        j50 (v₁ x) (Finset.mem_erase.mpr ⟨h0, v₁.mem_range_self x⟩) z,
        hβ1z, hα1_0, sub_zero, mul_one,
        oRr (nN _) j7.le]
     simp_rw [hpt]
     have h1 := j19
     rw [eLpNorm_eq_lintegral_rpow_enorm j9 j8, eTr j7.le] at h1
     have h2 := congr_arg (fun r : ℝ≥0∞ => r ^ q) h1
     rwa [← eRm, one_div_mul_cancel j7.ne', eRo, ENNReal.one_rpow] at h2
    have j59 : MemLp (uz z) ∞ volume := ⟨j51 z, lt_of_le_of_lt j64 ENNReal.one_lt_top⟩
    have j66 : eLpNorm (Ym K (uz z)) ∞ volume ≤ ENNReal.ofReal M₁ := by
     have hb := j74 (uz z) (by simpa [hα1_0] using j59)
     simp only [hα1_0, ↓reduceIte] at hb
     exact hb.trans (mul_le_of_le_one_right' j64)
    have j67 : ∀ᵐ x : R2 ∂volume, ‖Ym K (uz z) x‖ ≤ M₁ := by
     filter_upwards [ae_le_eLpNormEssSup (f := Ym K (uz z)) (μ := volume)] with x hx
     have hle := hx.trans (by simpa [eLpNorm_exponent_top] using j66)
     rw [eNn, ← oRc, cNn] at hle
     exact (ENNReal.ofReal_le_ofReal_iff hM1).mp hle
    have j68 : Integrable (vz z) volume := by
     rw [← iLp]; exact ⟨j52 z, by rw [j65]; exact ENNReal.one_lt_top⟩
    have j69 : Integrable (fun x : R2 => Ym K (uz z) x * vz z x) volume := by
     refine (j68.norm.const_mul M₁).mono'
      ((hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (j51 z)).integral_prod_right'.mul (j52 z)) ?_
     filter_upwards [j67] with x hx
     rw [norm_mul]; exact mR hx (nN _)
    rw [j37 z]
    refine (nI _).trans ?_
    calc
     (∫ x : R2, ‖Ym K (uz z) x * vz z x‖)
      ≤ ∫ x : R2, M₁ * ‖vz z x‖ :=
       integral_mono_ae j69.norm (j68.norm.const_mul M₁) (by
        filter_upwards [j67] with x hx; rw [norm_mul]; exact mR hx (nN _))
     _ = M₁ * ∫ x : R2, ‖vz z x‖ := integral_const_mul _ _
     _ = M₁ := by
       have hL1 : (∫ x : R2, ‖vz z x‖) = 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae (Ev fun _ => nN _) j68.norm.aestronglyMeasurable]
        have heq : (∫⁻ x : R2, ENNReal.ofReal ‖vz z x‖) = eLpNorm (vz z) 1 volume := by
         rw [eLpNorm_one_eq_lintegral_enorm]; congr 1; ext x
         rw [eNn, ← oRc, cNn]
        rw [heq, j65]; simp
       rw [hL1, mul_one]
   ·
    have hα1_pos : 0 < α₁ := lt_of_le_of_ne hα1_nn (Ne.symm hα1_0)
    set p₁ : ℝ := 1 / α₁
    set q₁ : ℝ := 1 / (1 - α₁)
    have j70 : 1 < p₁ := (one_lt_div hα1_pos).mpr (lt_trans hα1_lt hα0_lt1)
    have j71 : 0 < p₁ := by linarith
    have j72 : 0 < q₁ := div_pos zLt (by linarith [lt_trans hα1_lt hα0_lt1])
    have j73 : Real.HolderConjugate p₁ q₁ := Real.holderConjugate_iff.mpr ⟨j70, by
     simp only [p₁, q₁, one_div, inv_inv]; ring⟩
    have j57 : eLpNorm (uz z) (ENNReal.ofReal p₁) volume = 1 := by
     rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
      eTr j71.le]
     have hpt : ∀ x : R2, ‖uz z x‖ₑ ^ p₁ = ‖u₁ x‖ₑ ^ p := fun x => by
      simp only [uz]
      by_cases h0 : u₁ x = 0
      · simp [h0, eZr j71, eZr j1]
      ·
       rw [if_neg h0, eNn, eNn, ← oRc,
        ← oRc, cNn, cNn,
        j49 (u₁ x) (Finset.mem_erase.mpr ⟨h0, u₁.mem_range_self x⟩) z, hα1z,
        oRr (rRn (nN _) _) j71.le,
        oRr (nN _) j1.le,
        ← Real.rpow_mul (nN _)]
       congr 2; simp only [p₁]; field_simp [hα1_pos.ne']
     simp_rw [hpt]
     have h1 := j18
     rw [eLpNorm_eq_lintegral_rpow_enorm j4 j3, eTr j1.le] at h1
     have h2 := congr_arg (fun r : ℝ≥0∞ => r ^ p) h1
     rw [← eRm, one_div_mul_cancel j1.ne', eRo, ENNReal.one_rpow] at h2
     rw [h2, ENNReal.one_rpow]
    have j58 : eLpNorm (vz z) (ENNReal.ofReal q₁) volume = 1 := by
     rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
      eTr j72.le]
     have hpt : ∀ x : R2, ‖vz z x‖ₑ ^ q₁ = ‖v₁ x‖ₑ ^ q := fun x => by
      simp only [vz]
      by_cases h0 : v₁ x = 0
      · simp [h0, eZr j72, eZr j7]
      ·
       rw [if_neg h0, eNn, eNn, ← oRc,
        ← oRc, cNn, cNn,
        j50 (v₁ x) (Finset.mem_erase.mpr ⟨h0, v₁.mem_range_self x⟩) z, hβ1z,
        oRr (rRn (nN _) _) j72.le,
        oRr (nN _) j7.le,
        ← Real.rpow_mul (nN _)]
       congr 2; simp only [q₁]; field_simp [(by linarith [lt_trans hα1_lt hα0_lt1] : 1 - α₁ ≠ 0)]
     simp_rw [hpt]
     have h1 := j19
     rw [eLpNorm_eq_lintegral_rpow_enorm j9 j8, eTr j7.le] at h1
     have h2 := congr_arg (fun r : ℝ≥0∞ => r ^ q) h1
     rw [← eRm, one_div_mul_cancel j7.ne', eRo, ENNReal.one_rpow] at h2
     rw [h2, ENNReal.one_rpow]
    have j59 : MemLp (uz z) (ENNReal.ofReal p₁) volume :=
     ⟨j51 z, by rw [j57]; exact ENNReal.one_lt_top⟩
    have j60 : MemLp (vz z) (ENNReal.ofReal q₁) volume :=
     ⟨j52 z, by rw [j58]; exact ENNReal.one_lt_top⟩
    have hbd1' : eLpNorm (Ym K (uz z)) (ENNReal.ofReal p₁) volume ≤ ENNReal.ofReal M₁ := by
     have hb := j74 (uz z) (by simpa [hα1_0, p₁] using j59)
     simp only [hα1_0, ↓reduceIte] at hb
     rw [j57, mul_one] at hb
     exact hb
    have j61 : MemLp (Ym K (uz z)) (ENNReal.ofReal p₁) volume :=
     ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (j51 z)).integral_prod_right',
      lt_of_le_of_lt hbd1' ENNReal.ofReal_lt_top⟩
    rw [j37 z]
    refine (nI _).trans ?_
    have j62 := Yl j73 j61 j60
    have h1 : (eLpNorm (Ym K (uz z)) (ENNReal.ofReal p₁) volume).toReal ≤ M₁ := by
     rw [← ENNReal.ofReal_le_ofReal_iff hM1, eOr j61.eLpNorm_lt_top.ne]
     exact hbd1'
    have h2 : (eLpNorm (vz z) (ENNReal.ofReal q₁) volume).toReal = 1 := by rw [j58]; simp
    calc
     (∫ x : R2, ‖Ym K (uz z) x * vz z x‖)
      ≤ (eLpNorm (Ym K (uz z)) (ENNReal.ofReal p₁) volume).toReal *
        (eLpNorm (vz z) (ENNReal.ofReal q₁) volume).toReal := j62
     _ ≤ M₁ := by rw [h2, mul_one]; exact h1
  have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by simp [hθ0.le], by simp [hθ1.le]⟩
  have j75 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
   hθ_mem j43.diffContOnCl j46 j53 j63
  simpa [j40, Mθ] using j75
 have j76 : ∀ u : SimpleFunc R2 ℂ, MemLp u (ENNReal.ofReal p) volume →
   eLpNorm (Ym K u) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal Mθ * eLpNorm u (ENNReal.ofReal p) volume := by
  intro u hu
  have j61 : MemLp (Ym K u) (ENNReal.ofReal p) volume :=
   ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hu.aestronglyMeasurable).integral_prod_right',
    lt_of_le_of_lt (Qq j2 hK hu.aestronglyMeasurable)
     (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)⟩
  have hle := Yp hp1 j5 j61
   (mN hMθ_nn ENNReal.toReal_nonneg) (fun v hv => j10 u v hu hv)
  rwa [oRm hMθ_nn, eOr hu.eLpNorm_lt_top.ne] at hle
 set K1 : ℝ := ∫ y : R2, ‖K y‖
 have hK1 : 0 ≤ K1 := iNn fun _ => nN _
 have j77 : ∀ ε : ℝ, 0 < ε →
   eLpNorm (Ym K f) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal Mθ * eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal ((K1 + Mθ) * ε) := by
  intro ε hε
  obtain ⟨u, hu_lt, hu_mem⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt j3 (ENNReal.ofReal_pos.mpr hε).ne'
  have j78 : AEStronglyMeasurable (Ym K f) volume :=
   (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).integral_prod_right'
  have j79 : AEStronglyMeasurable (Ym K u) volume :=
   (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hu_mem.aestronglyMeasurable).integral_prod_right'
  have j80 : eLpNorm (Ym K f) (ENNReal.ofReal p) volume ≤
    eLpNorm (Ym K f - Ym K u) (ENNReal.ofReal p) volume +
    eLpNorm (Ym K u) (ENNReal.ofReal p) volume := by
   have heq : Ym K f = (Ym K f - Ym K u) + Ym K u := by ext x; simp
   conv_lhs => rw [heq]
   exact eLpNorm_add_le (j78.sub j79) j79 j2
  have j81 : eLpNorm u (ENNReal.ofReal p) volume ≤
    eLpNorm f (ENNReal.ofReal p) volume + eLpNorm (f - (u : R2 → ℂ)) (ENNReal.ofReal p) volume := by
   have heq : (u : R2 → ℂ) = f + (-(f - (u : R2 → ℂ))) := by ext x; simp
   conv_lhs => rw [heq]
   refine (eLpNorm_add_le hf.aestronglyMeasurable (hf.aestronglyMeasurable.sub hu_mem.aestronglyMeasurable).neg j2).trans ?_
   rw [eLpNorm_neg]
  calc
   eLpNorm (Ym K f) (ENNReal.ofReal p) volume
    ≤ ENNReal.ofReal K1 * eLpNorm (f - (u : R2 → ℂ)) (ENNReal.ofReal p) volume +
      ENNReal.ofReal Mθ * eLpNorm u (ENNReal.ofReal p) volume :=
     j80.trans (add_le_add (Yn hK j2 hf hu_mem) (j76 u hu_mem))
   _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal ε +
      ENNReal.ofReal Mθ * (eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal ε) :=
     add_le_add (mul_le_mul' le_rfl hu_lt.le)
      (mul_le_mul' le_rfl (j81.trans (add_le_add le_rfl hu_lt.le)))
   _ = ENNReal.ofReal Mθ * eLpNorm f (ENNReal.ofReal p) volume + ENNReal.ofReal ((K1 + Mθ) * ε) := by
     rw [mul_add, ← oRm hK1, ← oRm hMθ_nn,
      add_left_comm, ← eOa (mN hK1 hε.le) (mN hMθ_nn hε.le)]
     congr 2; ring
 refine le_of_forall_pos_le_add fun δ hδ => ?_
 by_cases hKM : K1 + Mθ = 0
 ·
  have h1 := j77 1 zLt
  rw [hKM, zero_mul, ENNReal.ofReal_zero, add_zero] at h1
  exact h1.trans le_self_add
 ·
  have j82 : 0 < K1 + Mθ := lt_of_le_of_ne (add_nonneg hK1 hMθ_nn) (Ne.symm hKM)
  obtain ⟨δr, hδr_pos, hδr_le⟩ : ∃ δr : ℝ, 0 < δr ∧ ENNReal.ofReal δr ≤ δ := by
   by_cases hdt : δ = ⊤
   · exact ⟨1, zLt, by simp [hdt]⟩
   · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hdt, by rw [eOr hdt]⟩
  have h1 := j77 (δr / (K1 + Mθ)) (div_pos hδr_pos j82)
  rw [mul_div_cancel₀ _ j82.ne'] at h1
  exact h1.trans (add_le_add le_rfl hδr_le)
lemma Yr {K : R2 → ℂ} (hK : Integrable K volume)
  (hKeven : ∀ y : R2, K (-y) = K y)
  {p q M : ℝ} (hp1 : 1 < p) (hconj : Real.HolderConjugate p q) (hM : 0 ≤ M)
  (hbdq : ∀ g : R2 → ℂ, MemLp g (ENNReal.ofReal q) volume →
   eLpNorm (Ym K g) (ENNReal.ofReal q) volume ≤
    ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal q) volume)
  {f : R2 → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
  eLpNorm (Ym K f) (ENNReal.ofReal p) volume ≤
   ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) volume := by
 have j0 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact oRl hp1.le
 have hq1 : 1 < q := by
  have h := hconj.inv_add_inv_eq_one
  have h1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h2 : q⁻¹ < 1 := by linarith [inv_pos.mpr (show 0 < p by linarith)]
  exact (inv_lt_one_iff₀.mp h2).resolve_left (by linarith [hconj.symm.pos])
 have j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact oRl hq1.le
 have j2 : MemLp (Ym K f) (ENNReal.ofReal p) volume :=
  ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).integral_prod_right',
   lt_of_le_of_lt (Qq j0 hK hf.aestronglyMeasurable)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩
 have hle := Yp hp1 hconj j2
  (mN hM ENNReal.toReal_nonneg) fun v hv => by
  have j3 : Integrable (fun r : R2 × R2 => K r.2 * f (r.1 - r.2) * v r.1) (volume.prod volume) := by
   have j4 : AEStronglyMeasurable (fun r : R2 × R2 => K r.2 * f (r.1 - r.2) * v r.1)
     (volume.prod volume) :=
    (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).mul
     (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
   refine ⟨j4, ?_⟩
   simp only [HasFiniteIntegral]
   have j5 : (∫⁻ r : R2 × R2, ‖K r.2 * f (r.1 - r.2) * v r.1‖ₑ ∂(volume.prod volume)) =
     ∫⁻ y : R2, ‖K y‖ₑ * ∫⁻ x : R2, ‖f (x - y)‖ₑ * ‖v x‖ₑ := by
    rw [lintegral_prod_symm _ j4.enorm]
    congr 1; ext y
    simp_rw [enorm_mul, mul_assoc]
    have j6 : AEStronglyMeasurable (fun x : R2 => f (x - y)) volume := by
     have heq : (fun x : R2 => f (x - y)) = fun x => f (x + -y) := by ext x; rw [sub_eq_add_neg]
     rw [heq]
     exact ((measurePreserving_add_right (volume : Measure R2) (-y)).aestronglyMeasurable_comp_iff
      (MeasurableEquiv.addRight (-y)).measurableEmbedding).2 hf.aestronglyMeasurable
    exact lintegral_const_mul'' _ (j6.enorm.mul hv.aestronglyMeasurable.enorm)
   rw [j5]
   have j7 : ∀ y : R2, (∫⁻ x : R2, ‖f (x - y)‖ₑ * ‖v x‖ₑ) ≤
     eLpNorm f (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal q) volume := fun y => by
    have j6 : AEStronglyMeasurable (fun x : R2 => f (x - y)) volume := by
     have heq : (fun x : R2 => f (x - y)) = fun x => f (x + -y) := by ext x; rw [sub_eq_add_neg]
     rw [heq]
     exact ((measurePreserving_add_right (volume : Measure R2) (-y)).aestronglyMeasurable_comp_iff
      (MeasurableEquiv.addRight (-y)).measurableEmbedding).2 hf.aestronglyMeasurable
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj j6.enorm hv.aestronglyMeasurable.enorm
    have htr : (∫⁻ x : R2, ‖f (x - y)‖ₑ ^ p) = ∫⁻ x : R2, ‖f x‖ₑ ^ p := by
     have heq : (fun x : R2 => ‖f (x - y)‖ₑ ^ p) = fun x => ‖f (x + -y)‖ₑ ^ p := by
      ext x; rw [sub_eq_add_neg]
     rw [heq]
     exact (measurePreserving_add_right (volume : Measure R2) (-y)).lintegral_comp_emb
      (MeasurableEquiv.addRight (-y)).measurableEmbedding (fun x => ‖f x‖ₑ ^ p)
    refine h1.trans (lEq ?_)
    rw [htr, eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
     eLpNorm_eq_lintegral_rpow_enorm (by positivity) eNt,
     eTr (by linarith), eTr hconj.symm.pos.le]
   calc
    (∫⁻ y : R2, ‖K y‖ₑ * ∫⁻ x : R2, ‖f (x - y)‖ₑ * ‖v x‖ₑ)
     ≤ ∫⁻ y : R2, ‖K y‖ₑ * (eLpNorm f (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal q) volume) :=
      lintegral_mono fun y => mul_le_mul' le_rfl (j7 y)
    _ = (∫⁻ y : R2, ‖K y‖ₑ) * (eLpNorm f (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal q) volume) :=
      lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm
    _ < ⊤ := ENNReal.mul_lt_top hK.2 (ENNReal.mul_lt_top hf.eLpNorm_lt_top hv.eLpNorm_lt_top)
  have j8 : (∫ x : R2, Ym K f x * v x) = ∫ w : R2, f w * Ym K v w := by
   have h1 : (∫ x : R2, Ym K f x * v x) = ∫ x : R2, ∫ y : R2, K y * f (x - y) * v x := by
    congr 1; ext x; simp only [Ym]; exact (integral_mul_const _ _).symm
   rw [h1, integral_integral_swap j3]
   have h2 : ∀ y : R2, (∫ x : R2, K y * f (x - y) * v x) =
     ∫ w : R2, f w * (K (-y) * v (w + y)) := fun y => by
    rw [← (measurePreserving_add_right (volume : Measure R2) y).integral_comp
     (MeasurableEquiv.addRight y).measurableEmbedding]
    congr 1; ext w; rw [add_sub_cancel_right, hKeven y]; ring
   simp_rw [h2]
   have j9 : Integrable (fun r : R2 × R2 => f r.2 * (K (-r.1) * v (r.2 + r.1))) (volume.prod volume) := by
    have hmp : MeasurePreserving (fun r : R2 × R2 => (r.2 + r.1, r.1))
      (volume.prod volume) (volume.prod volume) :=
     (measurePreserving_add_prod (volume : Measure R2) (volume : Measure R2)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure R2)) (ν := (volume : Measure R2)))
    let e : (R2 × R2) ≃ᵐ (R2 × R2) :=
     {
      toFun := fun r => (r.2 + r.1, r.1)
      invFun := fun r => (r.2, r.1 - r.2)
      left_inv := fun ⟨y, w⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      measurable_toFun := (measurable_snd.add measurable_fst).prodMk measurable_fst
      measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd) }
    have j10 := (hmp.integrable_comp_emb e.measurableEmbedding).2 j3
    convert j10 using 1; ext ⟨y, w⟩; simp [add_sub_cancel_right, hKeven y]; ring
   rw [integral_integral_swap j9]
   congr 1; ext w
   rw [integral_const_mul]
   congr 1
   have j11 := (Measure.measurePreserving_neg (volume : Measure R2)).integral_comp
    (MeasurableEquiv.neg R2).measurableEmbedding (fun z : R2 => K z * v (w - z))
   rw [Ym]
   simpa [sub_eq_add_neg] using j11
  rw [j8]
  have j12 : MemLp (Ym K v) (ENNReal.ofReal q) volume :=
   ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hv.aestronglyMeasurable).integral_prod_right',
    lt_of_le_of_lt (hbdq v hv) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)⟩
  refine (nI _).trans ?_
  have j13 := Yl hconj hf j12
  have j14 : (eLpNorm (Ym K v) (ENNReal.ofReal q) volume).toReal ≤
    M * (eLpNorm v (ENNReal.ofReal q) volume).toReal := by
   have hb := hbdq v hv
   rw [← eOr hv.eLpNorm_lt_top.ne, ← oRm hM] at hb
   rw [← ENNReal.ofReal_le_ofReal_iff (mN hM ENNReal.toReal_nonneg),
    eOr j12.eLpNorm_lt_top.ne]
   exact hb
  calc
   (∫ w : R2, ‖f w * Ym K v w‖)
    ≤ (eLpNorm f (ENNReal.ofReal p) volume).toReal *
      (eLpNorm (Ym K v) (ENNReal.ofReal q) volume).toReal := j13
   _ ≤ (eLpNorm f (ENNReal.ofReal p) volume).toReal * (M * (eLpNorm v (ENNReal.ofReal q) volume).toReal) :=
     mL j14 ENNReal.toReal_nonneg
   _ = M * (eLpNorm f (ENNReal.ofReal p) volume).toReal * (eLpNorm v (ENNReal.ofReal q) volume).toReal := by ring
 rwa [oRm hM, eOr hf.eLpNorm_lt_top.ne] at hle
lemma Ys {p δ : ℝ} (hp1 : 1 < p) (hp2 : p ≠ 2) (hδ : 0 < δ) :
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (f : SchwartzMap R2 ℂ),
   eLpNorm (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ))
    (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (C * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) *
     (2 : ℝ) ^ ((j : ℝ) * max 0 (2 * |1 / p - 1 / 2| - 1 / 2))) *
     eLpNorm (f : R2 → ℂ) (ENNReal.ofReal p) volume := by
 obtain ⟨C1, hC1, hK1⟩ := Wc δ
 obtain ⟨C4, hC4, hL4⟩ := Yi δ
 have j0 : ∀ (q : ℝ), 2 < q →
   ∃ Cq : ℝ, 0 < Cq ∧ ∀ (j : ℕ) (g : R2 → ℂ), MemLp g (ENNReal.ofReal q) volume →
    eLpNorm (Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) g) (ENNReal.ofReal q) volume ≤
     ENNReal.ofReal (Cq * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((j : ℝ) * max 0 (2 * |1 / q - 1 / 2| - 1 / 2))) *
      eLpNorm g (ENNReal.ofReal q) volume := by
  intro q hq2
  have j1 : ∀ (j : ℕ) (u : R2 → ℂ), MemLp u (ENNReal.ofReal 2) volume →
    eLpNorm (Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) u) (ENNReal.ofReal 2) volume ≤
     ENNReal.ofReal 1 * eLpNorm u (ENNReal.ofReal 2) volume := by
   intro j u hu
   have j2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
   rw [j2] at hu ⊢
   refine Yo (hK1 j).1 (by norm_num) (by norm_num) zero_le_one (fun g => ?_) hu
   have heq : Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) (g : R2 → ℂ) =
     𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (g : R2 → ℂ) ξ) := by
    ext x; exact (Qp (Wa δ j) g x).symm
   rw [heq]
   exact Qv zero_le_one (Wa δ j).aestronglyMeasurable
    (fun ξ => by
     rw [cNr, rNa, aOn (Z8 δ j ξ)]
     exact Z9 hδ j ξ)
    g
  have j3 : ∀ (j : ℕ) (u : R2 → ℂ), MemLp u (ENNReal.ofReal 4) volume →
    eLpNorm (Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) u) (ENNReal.ofReal 4) volume ≤
     ENNReal.ofReal (C4 * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) * eLpNorm u (ENNReal.ofReal 4) volume := by
   intro j u hu
   have j4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
   rw [j4] at hu ⊢
   refine Yo (hK1 j).1 (by norm_num) (by norm_num) (by positivity) (fun g => ?_) hu
   have heq : Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) (g : R2 → ℂ) =
     𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (g : R2 → ℂ) ξ) := by
    ext x; exact (Qp (Wa δ j) g x).symm
   rw [heq]
   exact hL4 j g
  have j5 : ∀ (j : ℕ) (u : R2 → ℂ), MemLp u ∞ volume →
    eLpNorm (Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) u) ∞ volume ≤
     ENNReal.ofReal (C1 * (2 : ℝ) ^ ((j : ℝ) / 2)) * eLpNorm u ∞ volume := by
   intro j u hu
   exact (Qq le_top (hK1 j).1 hu.aestronglyMeasurable).trans
    (mul_le_mul' (oRl (hK1 j).2) le_rfl)
  by_cases hq4 : q = 4
  ·
   subst hq4
   refine ⟨C4, hC4, fun j g hg => ?_⟩
   have j6 : max (0 : ℝ) (2 * |1 / 4 - 1 / 2| - 1 / 2) = 0 := by
    have : |((1 : ℝ) / 4 - 1 / 2)| = 1 / 4 := by norm_num
    rw [this]; norm_num
   simp only [j6, mul_zero, Real.rpow_zero, mul_one]
   exact j3 j g hg
  rcases lt_or_gt_of_ne hq4 with hq_lt4 | hq_gt4
  ·
   set θ : ℝ := 2 - 4 / q
   have hθ0 : 0 < θ := by
    simp only [θ]; rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
   have hθ1 : θ < 1 := by
    simp only [θ]; have : 1 < 4 / q := (one_lt_div (by linarith)).mpr hq_lt4; linarith
   have j7 : 1 / ((1 - θ) * (1 / 2) + θ * (1 / 4)) = q := by
    simp only [θ]; field_simp [(by linarith : q ≠ 0)]; ring
   have j6 : max (0 : ℝ) (2 * |1 / q - 1 / 2| - 1 / 2) = 0 := by
    have h1 : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
    have h2 : 1 / 4 < 1 / q := one_div_lt_one_div_of_lt (by linarith) hq_lt4
    rw [abs_of_neg (by linarith)]
    exact max_eq_left (by linarith)
   refine ⟨max 1 C4, by positivity, fun j g hg => ?_⟩
   have j8 := Yq (hK1 j).1 (p₀ := 2) (α₁ := 1 / 4) (θ := θ)
    (M₀ := 1) (M₁ := C4 * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4))
    (by norm_num) (by norm_num) (by norm_num) hθ0 hθ1 zero_le_one (by positivity)
    (j1 j) (by
     intro u hu
     have hne : (1 / 4 : ℝ) ≠ 0 := by norm_num
     have j9 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
     simp only [hne, ↓reduceIte, j9] at hu ⊢
     exact j3 j u hu)
    g (by rwa [j7])
   rw [j7] at j8
   refine j8.trans (mul_le_mul' (oRl ?_) le_rfl)
   rw [j6, mul_zero, Real.rpow_zero, mul_one, Real.one_rpow, one_mul,
    Real.mul_rpow hC4.le (by positivity)]
   have j10 : C4 ^ θ ≤ max 1 C4 := by
    rcases le_total 1 C4 with hle | hle
    · exact (Real.rpow_le_rpow_of_exponent_le hle hθ1.le).trans (by rw [Real.rpow_one]; exact lMr _ _)
    · exact (Real.rpow_le_one hC4.le hle hθ0.le).trans (lMl _ _)
   have j11 : (((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ θ ≤ ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have j12 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hj1 (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le j12 hθ1.le).trans (by rw [Real.rpow_one])
   exact mul_le_mul j10 j11 (by positivity) (by positivity)
  ·
   set θ : ℝ := 1 - 4 / q
   have hθ0 : 0 < θ := by
    simp only [θ]; rw [sub_pos, div_lt_one (by linarith)]; exact hq_gt4
   have hθ1 : θ < 1 := by
    simp only [θ]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) (by linarith : 0 < q)]
   have j7 : 1 / ((1 - θ) * (1 / 4) + θ * 0) = q := by
    simp only [θ]; field_simp [(by linarith : q ≠ 0)]; ring
   have j13 : max (0 : ℝ) (2 * |1 / q - 1 / 2| - 1 / 2) = θ / 2 := by
    have h1 : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
    have h2 : 1 / q < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hq_gt4
    rw [abs_of_neg (by linarith)]
    have j14 : 2 * -(1 / q - 1 / 2) - 1 / 2 = θ / 2 := by simp only [θ]; ring
    rw [j14]; exact max_eq_right (by linarith)
   refine ⟨C4 ^ (1 - θ) * C1 ^ θ, by positivity, fun j g hg => ?_⟩
   have j8 := Yq (hK1 j).1 (p₀ := 4) (α₁ := 0) (θ := θ)
    (M₀ := C4 * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) (M₁ := C1 * (2 : ℝ) ^ ((j : ℝ) / 2))
    (by norm_num) le_rfl (by norm_num) hθ0 hθ1 (by positivity) (by positivity)
    (j3 j) (by intro u hu; simpa using j5 j u (by simpa using hu))
    g (by rwa [j7])
   rw [j7] at j8
   refine j8.trans (mul_le_mul' (oRl ?_) le_rfl)
   rw [j13, Real.mul_rpow hC4.le (by positivity), Real.mul_rpow hC1.le (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
   have j11 : (((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (1 - θ) ≤ ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have j12 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hj1 (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le j12 (show 1 - θ ≤ 1 by linarith)).trans (by rw [Real.rpow_one])
   have j15 : (j : ℝ) / 2 * θ = (j : ℝ) * (θ / 2) := by ring
   rw [j15]
   calc
    (C4 ^ (1 - θ) * (((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (1 - θ)) * (C1 ^ θ * (2 : ℝ) ^ ((j : ℝ) * (θ / 2)))
     = (C4 ^ (1 - θ) * C1 ^ θ) * (((j : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ (1 - θ) * (2 : ℝ) ^ ((j : ℝ) * (θ / 2)) := by ring
    _ ≤ (C4 ^ (1 - θ) * C1 ^ θ) * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((j : ℝ) * (θ / 2)) := by
      gcongr
 rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
 ·
  set q : ℝ := p / (p - 1)
  have j16 : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp1, by
   have j17 : p - 1 ≠ 0 := by linarith
   simp only [q]; field_simp [j17]; ring⟩
  have hq2 : 2 < q := by
   simp only [q]; rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨Cq, hCq, hq_bd⟩ := j0 q hq2
  have j18 : |1 / q - 1 / 2| = |1 / p - 1 / 2| := by
   have h1 : 1 / q - 1 / 2 = -(1 / p - 1 / 2) := by
    have := j16.inv_add_inv_eq_one
    simp only [one_div]; linarith
   rw [h1, abs_neg]
  refine ⟨Cq, hCq, fun j f => ?_⟩
  rw [← j18]
  have heq : 𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) =
    Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) (f : R2 → ℂ) := by
   ext x; exact Qp (Wa δ j) f x
  have j19 : ∀ y : R2, 𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) (-y) =
    𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ)) y := fun y => by
   rw [rFi, rFi]
   rw [← (Measure.measurePreserving_neg (volume : Measure R2)).integral_comp
    (MeasurableEquiv.neg R2).measurableEmbedding]
   congr 1; ext ξ; rw [Za, inner_neg_left, inner_neg_right, neg_neg]
  rw [heq]
  exact Yr (hK1 j).1 j19 hp1 j16 (by positivity) (hq_bd j)
   (f.memLp (ENNReal.ofReal p) volume)
 ·
  obtain ⟨Cp, hCp, hp_bd⟩ := j0 p hp_gt2
  refine ⟨Cp, hCp, fun j f => ?_⟩
  have heq : 𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) =
    Ym (𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ))) (f : R2 → ℂ) := by
   ext x; exact Qp (Wa δ j) f x
  rw [heq]
  exact hp_bd j (f : R2 → ℂ) (f.memLp (ENNReal.ofReal p) volume)
lemma bochner_riesz_2d_main :
  ∀ p δ : ℝ, 1 < p → p ≠ 2 → 0 < δ →
   (2 : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
   ∃ C : ℕ, ∀ f : SchwartzMap R2 ℂ,
    eLpNorm (f : R2 → ℂ) (ENNReal.ofReal p) volume = 1 →
    eLpNorm (𝓕⁻ (fun ξ : R2 =>
      (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ))
     (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) := by
 intro p δ hp1 hp2 hδ hcrit
 have j0 := Yj δ
 have j1 := Zd δ
 obtain ⟨Cs, hCs, hshell⟩ := Ys hp1 hp2 hδ
 set σ : ℝ := max 0 (2 * |1 / p - 1 / 2| - 1 / 2)
 have hσ_lt : σ < δ := max_lt hδ hcrit
 set γ : ℝ := δ - σ
 have hγ_pos : 0 < γ := by linarith
 have j2 : Summable (fun j : ℕ => Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ)) := by
  have j3 : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have j4 : ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * (γ / 2)) ≤ A := by
   have j5 : 0 < Real.log 2 := Real.log_pos (by norm_num)
   refine ⟨1 + 2 / (γ * Real.log 2), by positivity, fun j => ?_⟩
   have hj1 : ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ (j : ℝ) + 1 := by
    have j6 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (Real.rpow_le_rpow_of_exponent_le j6 (show (1 : ℝ) / 4 ≤ 1 by norm_num)).trans (by rw [Real.rpow_one])
   have j7 : 1 + (j : ℝ) * (γ / 2) * Real.log 2 ≤ (2 : ℝ) ^ ((j : ℝ) * (γ / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.add_one_le_exp (Real.log 2 * ((j : ℝ) * (γ / 2)))
    linarith
   have j8 : 0 < (2 : ℝ) ^ ((j : ℝ) * (γ / 2)) := Real.rpow_pos_of_pos (by norm_num) _
   have j9 : (2 : ℝ) ^ (-(j : ℝ) * (γ / 2)) = ((2 : ℝ) ^ ((j : ℝ) * (γ / 2)))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
   rw [j9]
   calc
    ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ ((j : ℝ) * (γ / 2)))⁻¹
     ≤ ((j : ℝ) + 1) * ((2 : ℝ) ^ ((j : ℝ) * (γ / 2)))⁻¹ :=
      mR hj1 (by positivity)
    _ ≤ (1 + 2 / (γ * Real.log 2)) * 1 := by
      rw [mul_one, ← div_eq_mul_inv, div_le_iff₀ j8]
      have h1 : (j : ℝ) + 1 ≤ (1 + 2 / (γ * Real.log 2)) * (1 + (j : ℝ) * (γ / 2) * Real.log 2) := by
       have j10 : 2 / (γ * Real.log 2) * ((j : ℝ) * (γ / 2) * Real.log 2) = (j : ℝ) := by
        field_simp [hγ_pos.ne', j5.ne']
       have hnn1 : 0 ≤ 2 / (γ * Real.log 2) := by positivity
       have hnn2 : 0 ≤ (j : ℝ) * (γ / 2) * Real.log 2 := by positivity
       linarith
      exact h1.trans (mL j7 (by positivity))
    _ = 1 + 2 / (γ * Real.log 2) := mul_one _
  obtain ⟨A, hA, hAb⟩ := j4
  have j11 : Summable (fun j : ℕ => (Cs * A) * ((2 : ℝ) ^ (-γ / 2)) ^ j) :=
   (summable_geometric_of_lt_one (rRn (by norm_num) _) j3).mul_left (Cs * A)
  refine j11.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
  have j12 : (2 : ℝ) ^ (-(j : ℝ) * γ) = (2 : ℝ) ^ (-(j : ℝ) * (γ / 2)) * ((2 : ℝ) ^ (-γ / 2)) ^ j := by
   rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ / 2)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
   congr 1; ring
  rw [j12]
  calc
   Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(j : ℝ) * (γ / 2)) * ((2 : ℝ) ^ (-γ / 2)) ^ j)
    = Cs * (((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * (γ / 2))) * ((2 : ℝ) ^ (-γ / 2)) ^ j := by ring
   _ ≤ Cs * A * ((2 : ℝ) ^ (-γ / 2)) ^ j := by gcongr; exact hAb j
 set j13 : ℝ := ∫ y : R2, ‖𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ)) y‖
 set j14 : ℝ := j13 + ∑' j : ℕ, Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ)
 have hS_nn : 0 ≤ j14 := add_nonneg (iNn fun _ => nN _)
  (tsum_nonneg fun _ => by positivity)
 refine ⟨⌈j14⌉₊, fun f hf1 => ?_⟩
 have j15 : 0 < p := by linarith
 have j16 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact oRl hp1.le
 have j17 : ENNReal.ofReal p ≠ 0 := by positivity
 have j18 : ENNReal.ofReal p ≠ ⊤ := eNt
 let j19 : R2 → ℂ := fun ξ => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ)
 let SJ : ℕ → R2 → ℂ := fun J x =>
  𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x +
   ∑ j ∈ Finset.range J, Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) *
    𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x
 have j20 : ∀ (J : ℕ) (x : R2),
   SJ J x = 𝓕⁻ (fun ξ : R2 =>
    ((if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ δ * Real.smoothTransition (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
     else 0 : ℝ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) x := by
  intro J x
  have j21 : Integrable (𝓕 (f : R2 → ℂ)) volume := by
   have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
    ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
   rw [h]; exact (𝓕 f).integrable
  have j22 : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ ξ : R2, ‖𝓕 (f : R2 → ℂ) ξ‖ ≤ Mf := by
   refine ⟨∫ y : R2, ‖(f : R2 → ℂ) y‖, iNn fun _ => nN _, fun ξ => ?_⟩
   rw [rFe]
   refine (nI _).trans (lEq ?_)
   congr 1; ext y; rw [Csm, sEq, norm_mul, cNc, one_mul]
  obtain ⟨Mf, hMf, hFb⟩ := j22
  have j23 : ∀ {m : R2 → ℂ}, Integrable m volume →
    Integrable (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • (m ξ * 𝓕 (f : R2 → ℂ) ξ)) volume := fun {m} hm => by
   refine (hm.norm.const_mul Mf).mono' ?_ (Ev fun ξ => ?_)
   ·
    have j24 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
     cE.comp ((cR.comp
      (cC.mul (cId.inner cC))).mul cC)
    have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) • (m ξ * 𝓕 (f : R2 → ℂ) ξ)) =
      fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) * (m ξ * 𝓕 (f : R2 → ℂ) ξ) := by
     ext ξ; simp [Csm, sEq, rFc]
    rw [heq]
    exact j24.aestronglyMeasurable.mul (hm.aestronglyMeasurable.mul j21.aestronglyMeasurable)
   ·
    rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul, mul_comm]
    exact mR (hFb ξ) (nN _)
  simp only [SJ, rFi]
  have j25 : ∀ j : ℕ, Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) *
    (∫ ξ : R2, 𝐞 (inner ℝ ξ x) • ((mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) =
    ∫ ξ : R2, 𝐞 (inner ℝ ξ x) • (Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ) * mj δ j ξ) * 𝓕 (f : R2 → ℂ) ξ) := fun j => by
   rw [← integral_const_mul]; congr 1; ext ξ
   simp only [Csm, sEq, Complex.ofReal_mul]; ring
  simp_rw [j25]
  rw [← integral_finsetSum (Finset.range J) fun j _ =>
    j23 ((Wa δ j).const_mul _ |> fun h => by
     convert h using 1; ext ξ; push_cast; rfl),
   ← integral_add (j23 j0) (integrable_finsetSum (Finset.range J) fun j _ =>
    j23 ((Wa δ j).const_mul _ |> fun h => by
     convert h using 1; ext ξ; push_cast; rfl))]
  congr 1; ext ξ
  rw [← Finset.smul_sum, ← smul_add, ← Finset.sum_mul, ← add_mul]
  congr 2
  have h1 := Yk δ J ξ
  exact_mod_cast h1
 have j26 : ∀ x : R2,
   Tendsto (fun J : ℕ => SJ J x) atTop
    (𝓝 (𝓕⁻ (fun ξ : R2 => j19 ξ * 𝓕 (f : R2 → ℂ) ξ) x)) := by
  intro x
  simp_rw [j20, rFi]
  have j21 : Integrable (𝓕 (f : R2 → ℂ)) volume := by
   have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
    ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
   rw [h]; exact (𝓕 f).integrable
  refine tendsto_integral_of_dominated_convergence (bound := fun ξ => ‖𝓕 (f : R2 → ℂ) ξ‖) ?_ j21.norm ?_ ?_
  ·
   intro J
   have j24 : Continuous (fun ξ : R2 => Complex.exp (↑(2 * π * inner ℝ ξ x) * I)) :=
    cE.comp ((cR.comp
     (cC.mul (cId.inner cC))).mul cC)
   have j27 : Measurable (fun ξ : R2 =>
     ((if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ δ * Real.smoothTransition (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
      else 0 : ℝ) : ℂ)) := by
    refine cR.measurable.comp (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) ?_ measurable_const)
    exact ((cC.sub (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hδ.le).measurable.mul
     (Real.smoothTransition.continuous.comp ((cC.mul (cC.sub (continuous_norm.pow 2))).sub cC)).measurable
   have heq : (fun ξ : R2 => 𝐞 (inner ℝ ξ x) •
     (((if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ δ * Real.smoothTransition (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
      else 0 : ℝ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) =
     fun ξ => Complex.exp (↑(2 * π * inner ℝ ξ x) * I) *
      (((if ‖ξ‖ < 1 then (1 - ‖ξ‖ ^ 2) ^ δ * Real.smoothTransition (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
       else 0 : ℝ) : ℂ) * 𝓕 (f : R2 → ℂ) ξ) := by
    ext ξ; simp [Csm, sEq, rFc]
   rw [heq]; exact j24.aestronglyMeasurable.mul (j27.aestronglyMeasurable.mul j21.aestronglyMeasurable)
  ·
   intro J
   refine Ev fun ξ => ?_
   rw [Csm, sEq, norm_mul, cNc, one_mul, norm_mul, cNr, rNa]
   refine mul_le_of_le_one_left (nN _) ?_
   split_ifs with hlt
   ·
    have h1 : 0 ≤ 1 - ‖ξ‖ ^ 2 := by nlinarith [nN ξ]
    have h2 : 1 - ‖ξ‖ ^ 2 ≤ 1 := by linarith [sN ‖ξ‖]
    have h3 : (1 - ‖ξ‖ ^ 2) ^ δ ≤ 1 := Real.rpow_le_one h1 h2 hδ.le
    have h4 := sTl (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
    have h5 := sTn (4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1)
    rw [aOn (mN (rRn h1 _) h5)]
    nlinarith [rRn h1 δ]
   · simp
  ·
   refine Ev fun ξ => ?_
   by_cases hlt : ‖ξ‖ < 1
   ·
    have j28 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [nN ξ]
    have j29 : j19 ξ = (((1 - ‖ξ‖ ^ 2) ^ δ : ℝ) : ℂ) := by
     simp [j19, max_eq_left j28.le]
    rw [j29]
    obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (1 / (2 * (1 - ‖ξ‖ ^ 2)))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨J₀, fun J hJ => ?_⟩)
    dsimp only
    rw [if_pos hlt]
    have j30 : (J₀ : ℝ) ≤ (2 : ℝ) ^ J := by
     have h1 : J₀ ≤ J := hJ
     have h2 : J ≤ 2 ^ J := Nat.le_of_lt Nat.lt_two_pow_self
     exact_mod_cast lTr h1 h2
    have hge : 1 ≤ 4 * (2 : ℝ) ^ J * (1 - ‖ξ‖ ^ 2) - 1 := by
     have h1 : 1 / (2 * (1 - ‖ξ‖ ^ 2)) < (2 : ℝ) ^ J := lt_of_lt_of_le hJ₀ j30
     have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * (1 - ‖ξ‖ ^ 2))).mp h1
     linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]
   ·
    have j31 : 1 - ‖ξ‖ ^ 2 ≤ 0 := by
     push Not at hlt; nlinarith [nN ξ]
    have j29 : j19 ξ = 0 := by
     simp [j19, max_eq_right j31, Real.zero_rpow hδ.ne']
    simp [j29, hlt]
 have j32 : ∀ J : ℕ, eLpNorm (SJ J) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal j14 := by
  intro J
  have j33 : SJ J =
    𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) +
     ∑ j ∈ Finset.range J, Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) •
      𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) := by
   ext x; simp only [SJ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, sEq]
  have j34 : ∀ {m : R2 → ℂ}, Integrable m volume →
    Continuous (𝓕⁻ (fun ξ : R2 => m ξ * 𝓕 (f : R2 → ℂ) ξ)) := fun {m} hm => by
   have j22 : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ ξ : R2, ‖𝓕 (f : R2 → ℂ) ξ‖ ≤ Mf := by
    refine ⟨∫ y : R2, ‖(f : R2 → ℂ) y‖, iNn fun _ => nN _, fun ξ => ?_⟩
    rw [rFe]
    refine (nI _).trans (lEq ?_)
    congr 1; ext y; rw [Csm, sEq, norm_mul, cNc, one_mul]
   obtain ⟨Mf, _, hFb⟩ := j22
   have j21 : Integrable (𝓕 (f : R2 → ℂ)) volume := by
    have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
     ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
    rw [h]; exact (𝓕 f).integrable
   have hi : Integrable (fun ξ : R2 => m ξ * 𝓕 (f : R2 → ℂ) ξ) volume :=
    (hm.norm.const_mul Mf).mono' (hm.aestronglyMeasurable.mul j21.aestronglyMeasurable)
     (Ev fun ξ => by rw [norm_mul, mul_comm]; exact mR (hFb ξ) (nN _))
   rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hi)]
   exact bCc _
  have j35 : eLpNorm (𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal j13 := by
   have heq : 𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ) =
     fun x => ∫ y : R2, 𝓕⁻ (fun ξ : R2 => (m0 δ ξ : ℂ)) y * (f : R2 → ℂ) (x - y) := by
    ext x; exact Qp j0 f x
   rw [heq]
   have h1 := Qq j16 j1 f.continuous.aestronglyMeasurable
   simpa [hf1, j13] using h1
  have j36 : ∀ j : ℕ, eLpNorm (Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) •
    𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ)) := fun j => by
   rw [eLpNorm_const_smul, eNn, ← oRc, cNn,
    cNr, rNa, aOn (rRn (by norm_num) _)]
   have h1 := hshell j f
   rw [hf1, mul_one] at h1
   refine (mul_le_mul' le_rfl h1).trans (lEq ?_)
   rw [← oRm (rRn (by norm_num) _)]
   congr 1
   have j24 : (2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ ((j : ℝ) * σ) = (2 : ℝ) ^ (-(j : ℝ) * γ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; simp only [γ]; ring
   calc
    (2 : ℝ) ^ (-(j : ℝ) * δ) * (Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((j : ℝ) * σ))
     = Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ ((j : ℝ) * σ)) := by ring
    _ = Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ) := by rw [j24]
  rw [j33]
  have j37 := eLpNorm_add_le (μ := volume) (j34 j0).aestronglyMeasurable
   (Finset.aestronglyMeasurable_sum (Finset.range J) fun j _ =>
    (j34 (Wa δ j)).aestronglyMeasurable.const_smul (Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)))) j16
  have j38 := eLpNorm_sum_le (μ := volume) (s := Finset.range J)
   (f := fun j : ℕ => Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) • 𝓕⁻ (fun ξ : R2 => (mj δ j ξ : ℂ) * 𝓕 (f : R2 → ℂ) ξ))
   (fun j _ => (j34 (Wa δ j)).aestronglyMeasurable.const_smul (Complex.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)))) j16
  calc
   eLpNorm _ (ENNReal.ofReal p) volume
    ≤ ENNReal.ofReal j13 + ∑ j ∈ Finset.range J,
      ENNReal.ofReal (Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ)) :=
     j37.trans (add_le_add j35 (j38.trans (Finset.sum_le_sum fun j _ => j36 j)))
   _ = ENNReal.ofReal (j13 + ∑ j ∈ Finset.range J,
      Cs * ((j : ℝ) + 1) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(j : ℝ) * γ)) := by
     rw [← eOs fun _ _ => by positivity,
      ← eOa (iNn fun _ => nN _)
       (Finset.sum_nonneg fun _ _ => by positivity)]
   _ ≤ ENNReal.ofReal j14 := by
     apply oRl
     exact add_le_add le_rfl (j2.sum_le_tsum (Finset.range J) fun _ _ => by positivity)
 have j39 : eLpNorm (𝓕⁻ (fun ξ : R2 => j19 ξ * 𝓕 (f : R2 → ℂ) ξ)) (ENNReal.ofReal p) volume ≤
   ENNReal.ofReal j14 := by
  have j40 : (eLpNorm (𝓕⁻ (fun ξ : R2 => j19 ξ * 𝓕 (f : R2 → ℂ) ξ)) (ENNReal.ofReal p) volume) ^ p ≤
    (ENNReal.ofReal j14) ^ p := by
   rw [eLpNorm_eq_lintegral_rpow_enorm j17 j18, eTr j15.le,
    ← eRm, one_div_mul_cancel j15.ne', eRo]
   have j41 : ∀ x : R2,
     ‖𝓕⁻ (fun ξ : R2 => j19 ξ * 𝓕 (f : R2 → ℂ) ξ) x‖ₑ ^ p =
      liminf (fun J : ℕ => ‖SJ J x‖ₑ ^ p) atTop := fun x => by
    have ht : Tendsto (fun J : ℕ => ‖SJ J x‖ₑ ^ p) atTop
      (𝓝 (‖𝓕⁻ (fun ξ : R2 => j19 ξ * 𝓕 (f : R2 → ℂ) ξ) x‖ₑ ^ p)) :=
     ((ENNReal.continuous_rpow_const (y := p)).comp continuous_enorm).continuousAt.tendsto.comp (j26 x)
    exact ht.liminf_eq.symm
   simp_rw [j41]
   have j42 : ∀ J : ℕ, Measurable (fun x : R2 => ‖SJ J x‖ₑ ^ p) := fun J => by
    have j22 : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ ξ : R2, ‖𝓕 (f : R2 → ℂ) ξ‖ ≤ Mf := by
     refine ⟨∫ y : R2, ‖(f : R2 → ℂ) y‖, iNn fun _ => nN _, fun ξ => ?_⟩
     rw [rFe]
     refine (nI _).trans (lEq ?_)
     congr 1; ext y; rw [Csm, sEq, norm_mul, cNc, one_mul]
    obtain ⟨Mf, _, hFb⟩ := j22
    have j21 : Integrable (𝓕 (f : R2 → ℂ)) volume := by
     have h : 𝓕 (f : R2 → ℂ) = ((𝓕 f : SchwartzMap R2 ℂ) : R2 → ℂ) := by
      ext ξ; exact (SchwartzMap.fourier_coe f ▸ rfl)
     rw [h]; exact (𝓕 f).integrable
    have j34 : ∀ {m : R2 → ℂ}, Integrable m volume →
      Continuous (𝓕⁻ (fun ξ : R2 => m ξ * 𝓕 (f : R2 → ℂ) ξ)) := fun {m} hm => by
     have hi : Integrable (fun ξ : R2 => m ξ * 𝓕 (f : R2 → ℂ) ξ) volume :=
      (hm.norm.const_mul Mf).mono' (hm.aestronglyMeasurable.mul j21.aestronglyMeasurable)
       (Ev fun ξ => by rw [norm_mul, mul_comm]; exact mR (hFb ξ) (nN _))
     rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hi)]
     exact bCc _
    have j43 : Continuous (SJ J) :=
     (j34 j0).add (continuous_finset_sum _ fun j _ => cC.mul (j34 (Wa δ j)))
    exact ((ENNReal.continuous_rpow_const (y := p)).comp (continuous_enorm.comp j43)).measurable
   calc
    ∫⁻ x : R2, liminf (fun J : ℕ => ‖SJ J x‖ₑ ^ p) atTop
     ≤ liminf (fun J : ℕ => ∫⁻ x : R2, ‖SJ J x‖ₑ ^ p) atTop :=
      lintegral_liminf_le j42
    _ ≤ (ENNReal.ofReal j14) ^ p := by
      refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun J => ?_)
      have h1 := eRp (j32 J) j15.le
      rwa [eLpNorm_eq_lintegral_rpow_enorm j17 j18, eTr j15.le,
       ← eRm, one_div_mul_cancel j15.ne', eRo] at h1
  have j30 := eRp j40 (inv_pos.mpr j15).le
  rwa [← eRm, ← eRm, mul_inv_cancel₀ j15.ne',
   eRo, eRo] at j30
 refine j39.trans ?_
 rw [show ((⌈j14⌉₊ : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((⌈j14⌉₊ : ℕ) : ℝ) by simp]
 exact oRl (Nat.le_ceil j14)
end
end OMA.P_wp_bochner_riesz_2d
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.P_wp_bochner_riesz_2d.bochner_riesz_2d_main
