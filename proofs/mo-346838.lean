import OMAStatements.S_mo_346838

open MeasureTheory Filter Topology Real
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory.AEStronglyMeasurable

private lemma abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => |f x|) μ :=
  continuous_abs.comp_aestronglyMeasurable hf

private lemma pow_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    AEStronglyMeasurable (fun x => (f x) ^ r) μ :=
  (hf.aemeasurable.pow_const r).aestronglyMeasurable

private lemma comp_add_right {n : ℕ} {f : OMA.S_mo_346838.RN n → ℝ}
    (hf : AEStronglyMeasurable f volume) (y : OMA.S_mo_346838.RN n) :
    AEStronglyMeasurable (fun x => f (x + y)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_add_right volume y).quasiMeasurePreserving

private lemma comp_sub_right {n : ℕ} {f : OMA.S_mo_346838.RN n → ℝ}
    (hf : AEStronglyMeasurable f volume) (y : OMA.S_mo_346838.RN n) :
    AEStronglyMeasurable (fun x => f (x - y)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_sub_right volume y).quasiMeasurePreserving

private lemma comp_sub_left {n : ℕ} {f : OMA.S_mo_346838.RN n → ℝ}
    (hf : AEStronglyMeasurable f volume) (y : OMA.S_mo_346838.RN n) :
    AEStronglyMeasurable (fun x => f (y - x)) volume :=
  hf.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving

private lemma min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => min (f x) (g x)) μ :=
  continuous_min.comp_aestronglyMeasurable (hf.prodMk hg)

private lemma div_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable (fun x => f x / c) μ := by
  simpa [div_eq_mul_inv] using hf.mul_const c⁻¹

end MeasureTheory.AEStronglyMeasurable

namespace MeasureTheory.MemLp

private lemma div_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ℝ} (hf : MemLp f p μ) (c : ℝ) : MemLp (fun x => f x / c) p μ := by
  simpa [div_eq_mul_inv, mul_comm] using hf.const_mul c⁻¹

private lemma congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → ℝ} (hf : MemLp f p μ) (h : f =ᵐ[μ] g) : MemLp g p μ :=
  hf.ae_eq h

end MeasureTheory.MemLp

namespace MeasureTheory.Integrable

private lemma integrable_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} (hf : Integrable f (μ.restrict s)) (hs : MeasurableSet s) :
    Integrable (s.indicator f) μ :=
  (MeasureTheory.integrable_indicator_iff hs).mpr hf

private lemma mono_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} {f : α → ℝ} (hf : Integrable f (μ.restrict t)) (hst : s ⊆ t) :
    IntegrableOn f s μ :=
  IntegrableOn.mono_set hf hst

private lemma congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (h : f =ᵐ[μ] g) : Integrable g μ :=
  hf.congr h

end MeasureTheory.Integrable

namespace OMA.P_mo_346838

open OMA.S_mo_346838

private lemma rpn {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y := Real.rpow_nonneg hx y
private lemma rple {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) : x ^ z ≤ y ^ z := Real.rpow_le_rpow hx hxy hz
private lemma rnabs (a : ℝ) : ‖a‖ = |a| := Real.norm_eq_abs a
private lemma rnn {a : ℝ} (ha : 0 ≤ a) : ‖a‖ = a := Real.norm_of_nonneg ha
private lemma indM {α M : Type*} [Zero M] {s : Set α} {a : α} (h : a ∈ s) (f : α → M) : s.indicator f a = f a := Set.indicator_of_mem h f
private lemma indNM {α M : Type*} [Zero M] {s : Set α} {a : α} (h : a ∉ s) (f : α → M) : s.indicator f a = 0 := Set.indicator_of_notMem h f
private lemma abnn (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private lemma sqnn (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma intnn {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ ∫ a, f a ∂μ := integral_nonneg hf
private lemma mlml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma mlmr {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h ha
private lemma mnn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma aeAll {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop} (h : ∀ a, p a) : ∀ᵐ a ∂μ, p a := ae_of_all μ h
private lemma subTs {α β : Type*} [TopologicalSpace α] [Zero β] (f : α → β) : Function.support f ⊆ tsupport f := subset_tsupport f
private lemma hcsSub {α β : Type*} [TopologicalSpace α] [T2Space α] [Zero β] {f : α → β} {K : Set α} (hK : IsCompact K) (hf : Function.support f ⊆ K) : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK hf
private lemma resMono {α : Type*} [MeasurableSpace α] {s t : Set α} (hst : s ⊆ t) {μ ν : Measure α} (h : μ ≤ ν) : μ.restrict s ≤ ν.restrict t := Measure.restrict_mono hst h
private lemma aesmC {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] {μ : Measure α} {b : β} : AEStronglyMeasurable (fun _ : α => b) μ := aestronglyMeasurable_const
private lemma abOfNn {a : ℝ} (ha : 0 ≤ a) : |a| = a := abs_of_nonneg ha
private lemma rpMul {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z := Real.rpow_mul hx y z
private lemma rp1 (x : ℝ) : x ^ (1 : ℝ) = x := Real.rpow_one x
private lemma rpNat (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n
private lemma rp0 {z : ℝ} (hz : z ≠ 0) : (0 : ℝ) ^ z = 0 := Real.zero_rpow hz
private lemma mulRp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {z : ℝ} : (x * y) ^ z = x ^ z * y ^ z := Real.mul_rpow hx hy
private lemma rpAdd {x : ℝ} (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z := Real.rpow_add hx y z
private lemma intCMul {α : Type*} [MeasurableSpace α] {μ : Measure α} (r : ℝ) (f : α → ℝ) : (∫ a, r * f a ∂μ) = r * ∫ a, f a ∂μ := integral_const_mul r f
private lemma intInd {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} : (∫ a, s.indicator f a ∂μ) = ∫ a in s, f a ∂μ := integral_indicator hs
private lemma contC {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {y : β} : Continuous fun _ : α => y := continuous_const
private lemma contId {α : Type*} [TopologicalSpace α] : Continuous (id : α → α) := continuous_id
private lemma tConst {α β : Type*} [TopologicalSpace β] {x : β} {l : Filter α} : Tendsto (fun _ => x) l (𝓝 x) := tendsto_const_nhds
private lemma nrmNn {E : Type*} [SeminormedAddCommGroup E] (a : E) : 0 ≤ ‖a‖ := norm_nonneg a
private lemma ofRLe {p q : ℝ} (hp : p ≤ q) : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hp
private lemma sIntInd {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) {f : α → ℝ} : (∫ a in t, s.indicator f a ∂μ) = ∫ a in t ∩ s, f a ∂μ := setIntegral_indicator hs
private lemma intAdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) : (∫ a, f a + g a ∂μ) = (∫ a, f a ∂μ) + ∫ a, g a ∂μ := integral_add hf hg
private lemma intSub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) : (∫ a, f a - g a ∂μ) = (∫ a, f a ∂μ) - ∫ a, g a ∂μ := integral_sub hf hg
private lemma intMono {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ g) : (∫ a, f a ∂μ) ≤ ∫ a, g a ∂μ := integral_mono hf hg h
private lemma intFsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a => ∑ i ∈ s, f i a) μ := integrable_finsetSum s hf
private lemma intgFsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := integral_finsetSum s hf
private lemma tendFsum {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) : Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := tendsto_finsetSum s hf
private lemma contFsum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := continuous_finsetSum s hf

private lemma aesmFsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ :=
  Finset.aestronglyMeasurable_fun_sum s hf

/-! ### Section 1: Euclidean geometry, radial cutoffs, du Bois-Reymond, and `n = 1` -/

private def ball (n : ℕ) (r : ℝ) : Set (RN n) :=
  { x : RN n | eucNormSq x < r ^ 2 }

private lemma b1Eq (n : ℕ) : ball n 1 = unitBall n := by
  ext x; simp [ball, unitBall]

private lemma eSq_nn {n : ℕ} (v : RN n) : 0 ≤ eucNormSq v := Finset.sum_nonneg fun _ _ => sqnn _

private lemma eN_nn {n : ℕ} (v : RN n) : 0 ≤ eucNorm v := Real.sqrt_nonneg _

private lemma eN_sq {n : ℕ} (v : RN n) : (eucNorm v) ^ 2 = eucNormSq v := Real.sq_sqrt (eSq_nn v)

private lemma abs_le_eN {n : ℕ} (v : RN n) (i : Fin n) : |v i| ≤ eucNorm v := by
  have h1 : (v i) ^ 2 ≤ eucNormSq v := Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sqnn _) (Finset.mem_univ i)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs] at h2

private lemma norm_le_eucNorm {n : ℕ} (v : RN n) : ‖v‖ ≤ eucNorm v := by
  rw [pi_norm_le_iff_of_nonneg (eN_nn v)]
  intro i
  rw [rnabs]
  exact abs_le_eN v i

private lemma eIn_le {n : ℕ} (u v : RN n) :
    |∑ i : Fin n, u i * v i| ≤ eucNorm u * eucNorm v := by
  have hsq : (∑ i : Fin n, u i * v i) ^ 2 ≤ eucNormSq u * eucNormSq v := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (eSq_nn u)] at h1
  exact h1

private lemma eN_add {n : ℕ} (u v : RN n) :
    eucNorm (u + v) ≤ eucNorm u + eucNorm v := by
  have hsq : eucNormSq (u + v) ≤ (eucNorm u + eucNorm v) ^ 2 := by
    have hexp : eucNormSq (u + v) = eucNormSq u + 2 * (∑ i : Fin n, u i * v i) + eucNormSq v := by
      unfold eucNormSq
      have hpt : ∀ i : Fin n, ((u + v) i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i => by
        rw [Pi.add_apply]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : ∑ i : Fin n, u i * v i ≤ eucNorm u * eucNorm v := (le_abs_self _).trans (eIn_le u v)
    rw [hexp, add_sq, eN_sq, eN_sq]
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (eN_nn u) (eN_nn v))] at h1

private lemma eucNorm_neg {n : ℕ} (v : RN n) : eucNorm (-v) = eucNorm v := by
  unfold eucNorm eucNormSq; simp

private lemma eN_sub {n : ℕ} (u v : RN n) :
    eucNorm (u - v) ≤ eucNorm u + eucNorm v := by
  simpa [sub_eq_add_neg, eucNorm_neg] using eN_add u (-v)

private lemma eN_smul {n : ℕ} (c : ℝ) (v : RN n) : eucNorm (c • v) = |c| * eucNorm v := by
  unfold eucNorm eucNormSq
  have h : (∑ i : Fin n, ((c • v) i) ^ 2) = c ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
  rw [h, Real.sqrt_mul (sqnn c), Real.sqrt_sq_eq_abs]

private lemma eN_single {n : ℕ} (k : Fin n) : eucNorm (Pi.single k (1 : ℝ) : RN n) = 1 := by
  unfold eucNorm eucNormSq
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

private lemma eSqCd {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (eucNormSq (n := n)) := by
  unfold eucNormSq
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

private lemma eucNorm_continuous {n : ℕ} : Continuous (eucNorm (n := n)) := Real.continuous_sqrt.comp eSqCd.continuous

private lemma ball_isOpen {n : ℕ} (r : ℝ) : IsOpen (ball n r) := isOpen_lt eSqCd.continuous contC

private lemma bMeas {n : ℕ} (r : ℝ) : MeasurableSet (ball n r) := (ball_isOpen r).measurableSet

private lemma unitBall_isOpen (n : ℕ) : IsOpen (unitBall n) := by
  rw [← b1Eq]; exact ball_isOpen 1

private lemma uBMeas (n : ℕ) : MeasurableSet (unitBall n) := (unitBall_isOpen n).measurableSet

private lemma memB {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : RN n} :
    x ∈ ball n r ↔ eucNorm x < r := by
  constructor
  · intro hx
    have h := Real.sqrt_lt_sqrt (eSq_nn x) hx
    rwa [Real.sqrt_sq hr] at h
  · intro hx
    have h := sq_lt_sq' (by linarith [eN_nn x]) hx
    rwa [eN_sq] at h

private lemma bMono {n : ℕ} {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) : ball n r ⊆ ball n R := by
  intro x hx
  change eucNormSq x < R ^ 2
  have hsq : r ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) h
  exact lt_of_lt_of_le hx hsq

private lemma volume_box_pi {n : ℕ} (a b : Fin n → ℝ) :
    volume (Set.univ.pi fun j : Fin n => Set.Ioo (a j) (b j)) =
    ∏ j : Fin n, ENNReal.ofReal (b j - a j) := by
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    (Set.univ.pi fun j : Fin n => Set.Ioo (a j) (b j)) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo]

private lemma volume_box_pi_lt_top {n : ℕ} (a b : Fin n → ℝ) :
    volume (Set.univ.pi fun j : Fin n => Set.Ioo (a j) (b j)) < ⊤ := by
  rw [volume_box_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

private lemma bFin {n : ℕ} (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball n r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  let R := max |r| 1
  have hsub : ball n r ⊆ Set.univ.pi fun _ : Fin n => Set.Ioo (-R) R := by
    intro x hx i _
    have h1 : |x i| ≤ eucNorm x := abs_le_eN x i
    have h2 : eucNorm x < |r| := by
      have : eucNormSq x < |r| ^ 2 := by rw [sq_abs]; exact hx
      have hs := Real.sqrt_lt_sqrt (eSq_nn x) this
      rwa [Real.sqrt_sq (abnn r)] at hs
    have h3 : |x i| < R := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_max_left _ _))
    exact abs_lt.mp h3
  exact lt_of_le_of_lt (measure_mono hsub) (volume_box_pi_lt_top _ _)

private lemma uBFin (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitBall n)) := by
  rw [← b1Eq]; exact bFin 1

private lemma compact_subset_ball {n : ℕ} {K : Set (RN n)} (hK : IsCompact K) (hsub : K ⊆ unitBall n) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ ball n r := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀K, hmax⟩ := hK.exists_isMaxOn hne eSqCd.continuous.continuousOn
    have hlt1 : eucNormSq x₀ < 1 := hsub hx₀K
    have hnn : 0 ≤ eucNormSq x₀ := eSq_nn x₀
    let r : ℝ := (Real.sqrt (eucNormSq x₀) + 1) / 2
    have hsq1 : Real.sqrt (eucNormSq x₀) < 1 := by
      simpa using Real.sqrt_lt_sqrt hnn hlt1
    refine ⟨r, by dsimp [r]; positivity, by dsimp [r]; linarith, fun x hx => ?_⟩
    have hxle : eucNormSq x ≤ eucNormSq x₀ := hmax hx
    have hrgt : Real.sqrt (eucNormSq x₀) < r := by dsimp [r]; linarith
    have hsq : eucNormSq x₀ < r ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (eucNormSq x₀)]) hrgt
      rwa [Real.sq_sqrt hnn] at this
    exact lt_of_le_of_lt hxle hsq
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1 / 2, by norm_num, by norm_num, Set.empty_subset _⟩

private lemma bCut {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ ζ : RN n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ ball n R ∧ (∀ x : RN n, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧ (∀ x ∈ ball n r, ζ x = 1) ∧ (∀ x : RN n, x ∉ ball n R → ζ x = 0) := by
  let R' : ℝ := (r + R) / 2
  have hR'1 : r < R' := by dsimp [R']; linarith
  have hR'2 : R' < R := by dsimp [R']; linarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hrR'2 : r ^ 2 < R' ^ 2 := sq_lt_sq' (by linarith) hR'1
  let b : ContDiffBump (0 : ℝ) := ⟨r ^ 2, R' ^ 2, hr2, hrR'2⟩
  let ζ : RN n → ℝ := fun x => b (eucNormSq x)
  have hsupp_sub : Function.support ζ ⊆ { x : RN n | eucNormSq x ≤ R' ^ 2 } := by
    intro x hx
    rw [Function.mem_support] at hx
    have hmem : eucNormSq x ∈ Metric.closedBall (0 : ℝ) (R' ^ 2) := b.tsupport_eq ▸ subTs b hx
    rw [Metric.mem_closedBall, dist_zero_right, rnn (eSq_nn x)] at hmem
    exact hmem
  have hclosed : IsClosed { x : RN n | eucNormSq x ≤ R' ^ 2 } := isClosed_le eSqCd.continuous contC
  have hcomp : IsCompact { x : RN n | eucNormSq x ≤ R' ^ 2 } := by
    have hsub_box : { x : RN n | eucNormSq x ≤ R' ^ 2 } ⊆
        Set.univ.pi fun _ : Fin n => Set.Icc (-R') R' := by
      intro x hx i _
      have h1 : |x i| ≤ eucNorm x := abs_le_eN x i
      have h2 : eucNorm x ≤ R' := by
        have := Real.sqrt_le_sqrt hx
        rwa [Real.sqrt_sq (by linarith : 0 ≤ R')] at this
      exact abs_le.mp (h1.trans h2)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub_box
  have hts : tsupport ζ ⊆ ball n R := by
    refine (closure_minimal hsupp_sub hclosed).trans fun x hx => ?_
    have hlt : R' ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hR'2
    exact lt_of_le_of_lt hx hlt
  refine ⟨ζ, b.contDiff.comp eSqCd, hcsSub hcomp hsupp_sub, hts, fun x => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro x hx
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, rnn (eSq_nn x)]
    exact le_of_lt hx
  · intro x hx
    by_contra hne
    exact hx (hts (subTs ζ hne))

private lemma contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cdFd1 {n : ℕ} {φ : RN n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (Pi.single i 1)) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := by
    rw [contDiff_infty]; intro k
    exact (contDiff_infty.mp hφ (k + 1)).fderiv_right le_rfl
  exact hf.clm_apply contDiff_const

private lemma tsFd1Sub {n : ℕ} (φ : RN n → ℝ) (i : Fin n) :
    tsupport (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ φ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  exact hx (by simp [hfd])

private lemma ae_eq_zero_of_forall_rat_Ioc_1d {f : ℝ → ℝ} (hf : Integrable f volume)
    (h0 : ∀ p q : ℚ, ∫ x in Set.Ioc (p : ℝ) (q : ℝ), f x = 0) :
    f =ᵐ[volume] 0 := by
  have hIoc : ∀ a b : ℝ, ∫ x in Set.Ioc a b, f x = 0 := by
    intro a b
    by_cases hab : a < b
    · have hex_p : ∀ n : ℕ, ∃ p : ℚ, a < (p : ℝ) ∧ (p : ℝ) < a + (b - a) / ((n : ℝ) + 3) := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      have hex_q : ∀ n : ℕ, ∃ q : ℚ, b - (b - a) / ((n : ℝ) + 3) < (q : ℝ) ∧ (q : ℝ) < b := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      choose p hp1 hp2 using hex_p
      choose q hq1 hq2 using hex_q
      have hlim : Tendsto (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x)
          atTop (𝓝 (∫ x : ℝ, (Set.Ioo a b).indicator f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
          (fun n => aeAll _ fun x => by
            by_cases hx : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ)
            · simp [indM hx]
            · simp [indNM hx])
          (aeAll _ fun x => ?_)
        by_cases hx : x ∈ Set.Ioo a b
        · rw [indM hx]
          have hgap : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
          obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / min (x - a) (b - x))
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
          have hδ : (b - a) / ((n : ℝ) + 3) < min (x - a) (b - x) := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have h1 := (div_lt_iff₀ hgap).mp hM
            have h2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          have hx' : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ) := ⟨by linarith [hp2 n, lt_min_iff.mp hδ], by linarith [hq1 n, lt_min_iff.mp hδ]⟩
          rw [indM hx']
        · rw [indNM hx]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hnot : x ∉ Set.Ioc (p n : ℝ) (q n : ℝ) := fun hmem =>
            hx ⟨lt_trans (hp1 n) hmem.1, lt_of_le_of_lt hmem.2 (hq2 n)⟩
          rw [indNM hnot]
      have hzero : (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x) = fun _ => 0 := by
        ext n; rw [intInd measurableSet_Ioc]; exact h0 (p n) (q n)
      rw [hzero] at hlim
      have heq := tendsto_nhds_unique hlim tConst
      rw [integral_Ioc_eq_integral_Ioo, ← intInd measurableSet_Ioo]
      exact heq
    · rw [Set.Ioc_eq_empty hab, setIntegral_empty]
  let g : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g volume := hf.congr hg_ae
  let gp : ℝ → ℝ := fun x => max (g x) 0
  let gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgp_meas : Measurable gp := hg_meas.max measurable_const
  have hgm_meas : Measurable gm := hg_meas.neg.max measurable_const
  have hgp_int : Integrable gp volume := hg_int.pos_part
  have hgm_int : Integrable gm volume := hg_int.neg.pos_part
  let ν₁ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gp x))
  let ν₂ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gm x))
  have : IsFiniteMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgp_int.lintegral_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgm_int.lintegral_lt_top⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_Ioc ν₁ ν₂ fun a b _ => ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hgp_int.integrableOn (aeAll _ fun _ => le_max_right _ _), ← ofReal_integral_eq_lintegral_ofReal hgm_int.integrableOn (aeAll _ fun _ => le_max_right _ _)]
    congr 1
    have hsub : ∀ x : ℝ, gp x - gm x = g x := fun x => by
      dsimp [gp, gm]
      rcases le_total (g x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hg0 : ∫ x in Set.Ioc a b, g x = 0 := by
      rw [← setIntegral_congr_ae measurableSet_Ioc (hg_ae.mono fun x hx _ => hx)]
      exact hIoc a b
    have hdiff : (∫ x in Set.Ioc a b, gp x) - (∫ x in Set.Ioc a b, gm x) = 0 := by
      rw [← intSub hgp_int.integrableOn hgm_int.integrableOn]
      simpa [hsub] using hg0
    linarith
  have hg_nonpos : ∀ᵐ x ∂volume, g x ≤ 0 := by
    let S : Set ℝ := {x : ℝ | 0 < g x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg_meas
    have hν2_zero : ν₂ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gm] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν1_zero : ∫⁻ x in S, ENNReal.ofReal (gp x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₁ S = 0; rw [hν_eq, hν2_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgp_meas)).mp hν1_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hgt; push Not at hgt
    have h1 := hx hgt; dsimp [gp] at h1
    rw [max_eq_left hgt.le, ENNReal.ofReal_eq_zero] at h1; linarith
  have hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x := by
    let S : Set ℝ := {x : ℝ | g x < 0}
    have hS : MeasurableSet S := measurableSet_lt hg_meas measurable_const
    have hν1_zero : ν₁ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gp] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν2_zero : ∫⁻ x in S, ENNReal.ofReal (gm x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₂ S = 0; rw [← hν_eq, hν1_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgm_meas)).mp hν2_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hlt; push Not at hlt
    have h1 := hx hlt; dsimp [gm] at h1
    rw [max_eq_left (by linarith), ENNReal.ofReal_eq_zero] at h1; linarith
  exact hg_ae.trans (by filter_upwards [hg_nonpos, hg_nonneg] with x h1 h2; exact le_antisymm h1 h2)

private lemma ae_eq_zero_of_forall_rat_box :
    ∀ {n : ℕ} {f : RN n → ℝ}, Integrable f volume → (∀ p q : Fin n → ℚ, ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f x = 0) → f =ᵐ[volume] 0
  | 0, f, _, h0 => by
    have h1 := h0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have huniv : Set.univ.pi (fun j : Fin 0 => Set.Ioc ((Fin.elim0 j : ℚ) : ℝ) ((Fin.elim0 j : ℚ) : ℝ)) = Set.univ := by
      ext x; simp
    rw [huniv, Measure.restrict_univ] at h1
    have hval : (∫ x : RN 0, f x) = f (fun j => Fin.elim0 j) := by
      have huniq : (fun x : RN 0 => f x) = fun _ => f (fun j => Fin.elim0 j) := by
        ext x; congr 1; ext j; exact Fin.elim0 j
      rw [huniq, integral_const]
      have hvol : (volume : Measure (RN 0)).real Set.univ = 1 := by
        simp [Measure.real, volume]
      rw [hvol, smul_eq_mul, one_mul]
    rw [hval] at h1
    exact aeAll _ fun x => by
      have hx : x = fun j => Fin.elim0 j := by ext j; exact Fin.elim0 j
      rw [hx]; exact h1
  | n + 1, f, hf, h0 => by
    let e : RN (n + 1) ≃ᵐ ℝ × RN n := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let g : ℝ × RN n → ℝ := f ∘ e.symm
    have hg_int : Integrable g (volume.prod volume) := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    have hslice_zero : ∀ p' q' : Fin n → ℚ, ∀ᵐ t ∂volume, ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      intro p' q'
      let S' : Set (RN n) := Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ))
      have hS' : MeasurableSet S' := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      let gS : ℝ × RN n → ℝ := (Set.univ ×ˢ S').indicator g
      have hgS_int : Integrable gS (volume.prod volume) := hg_int.indicator (MeasurableSet.univ.prod hS')
      have h1d_int : Integrable (fun t : ℝ => ∫ y : RN n, gS (t, y)) volume := hgS_int.integral_prod_left
      have h1d_eq : ∀ t : ℝ, (∫ y : RN n, gS (t, y)) = ∫ y in S', g (t, y) := by
        intro t
        have : (fun y => gS (t, y)) = S'.indicator (fun y => g (t, y)) := by
          ext y; by_cases hy : y ∈ S' <;> simp [gS, hy]
        rw [this, intInd hS']
      have h1d_zero : ∀ p₀ q₀ : ℚ, ∫ t in Set.Ioc (p₀ : ℝ) (q₀ : ℝ), (∫ y : RN n, gS (t, y)) = 0 := by
        intro p₀ q₀
        let I₀ : Set ℝ := Set.Ioc (p₀ : ℝ) (q₀ : ℝ)
        have hI₀ : MeasurableSet I₀ := measurableSet_Ioc
        let p : Fin (n + 1) → ℚ := Fin.cons p₀ p'
        let q : Fin (n + 1) → ℚ := Fin.cons q₀ q'
        let B : Set (RN (n + 1)) := Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ))
        have hpre : e.symm ⁻¹' B = I₀ ×ˢ S' := by
          ext ⟨t, y⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, B, I₀, S', p, q]
          constructor
          · intro h
            refine ⟨by simpa [e] using h 0, fun j => by simpa [e] using h j.succ⟩
          · rintro ⟨ht, hy⟩ j
            refine Fin.cases ?_ ?_ j
            · simpa [e] using ht
            · intro i; simpa [e] using hy i
        have hind : (∫ t in I₀, ∫ y : RN n, gS (t, y)) = ∫ z in I₀ ×ˢ S', g z ∂(volume.prod volume) := by
          have h1 : (∫ t in I₀, ∫ y : RN n, gS (t, y)) =
              ∫ t : ℝ, ∫ y : RN n, (I₀ ×ˢ S').indicator g (t, y) := by
            rw [← intInd hI₀]
            congr 1; ext t
            by_cases ht : t ∈ I₀
            · rw [indM ht]
              congr 1; ext y; by_cases hy : y ∈ S' <;> simp [gS, ht, hy]
            · rw [indNM ht]
              symm
              have : (fun y => (I₀ ×ˢ S').indicator g (t, y)) = fun _ => 0 := by
                ext y; simp [ht]
              rw [this, integral_zero]
          rw [h1, ← integral_prod _ (hg_int.indicator (hI₀.prod hS')), intInd (hI₀.prod hS')]
        rw [hind, ← hpre]
        have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
        have hset_eq : (∫ z in e.symm ⁻¹' B, g z ∂(volume.prod volume)) = ∫ x in B, f x := by
          dsimp [g]
          exact hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f B
        rw [hset_eq]
        exact h0 p q
      filter_upwards [ae_eq_zero_of_forall_rat_Ioc_1d h1d_int h1d_zero] with t ht
      rw [← h1d_eq t]; exact ht
    have hall : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume ∧ ∀ p' q' : Fin n → ℚ, ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      have h1 : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume := hg_int.prod_right_ae
      have h2 : ∀ᵐ t ∂volume, ∀ p' q' : Fin n → ℚ, ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
        rw [ae_all_iff]; intro p'; rw [ae_all_iff]; intro q'; exact hslice_zero p' q'
      filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
    have hae_ae : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = 0 := hall.mono fun t ⟨hint, hbox⟩ => ae_eq_zero_of_forall_rat_box hint hbox
    let g' : ℝ × RN n → ℝ := hg_int.aestronglyMeasurable.mk g
    have hg'_meas : Measurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg'_ae : g =ᵐ[volume.prod volume] g' := hg_int.aestronglyMeasurable.ae_eq_mk
    have hg'_zero : g' =ᵐ[volume.prod volume] 0 := by
      have hS : MeasurableSet {z : ℝ × RN n | g' z ≠ 0} := (measurableSet_eq_fun hg'_meas measurable_const).compl
      have hae_eq_slice : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = g' (t, y) := Measure.ae_ae_of_ae_prod hg'_ae
      have hzero_slice : ∀ᵐ t ∂volume, volume {y : RN n | g' (t, y) ≠ 0} = 0 := by
        filter_upwards [hae_ae, hae_eq_slice] with t ht1 ht2
        rw [ae_iff] at ht1 ht2
        have hsub : {y : RN n | g' (t, y) ≠ 0} ⊆ {y | ¬ g (t, y) = 0} ∪ {y | ¬ g (t, y) = g' (t, y)} := by
          intro y hy; by_cases h : g (t, y) = g' (t, y)
          · left; intro h0; exact hy (h.symm.trans h0)
          · right; exact h
        exact measure_mono_null hsub (measure_union_null ht1 ht2)
      rw [Filter.EventuallyEq, ae_iff]
      change (volume.prod volume) {z : ℝ × RN n | g' z ≠ 0} = 0
      rw [Measure.prod_apply hS]
      have hpre_eq : ∀ t : ℝ, Prod.mk t ⁻¹' {z : ℝ × RN n | g' z ≠ 0} = {y : RN n | g' (t, y) ≠ 0} :=
        fun _ => rfl
      simp_rw [hpre_eq]
      rw [lintegral_congr_ae hzero_slice, lintegral_zero]
    have hg_zero : g =ᵐ[volume.prod volume] 0 := hg'_ae.trans hg'_zero
    have hf_zero : (g ∘ e) =ᵐ[volume] ((fun _ : ℝ × RN n => (0 : ℝ)) ∘ e) := hmp.quasiMeasurePreserving.ae_eq_comp hg_zero
    refine hf_zero.mono fun x hx => ?_
    simpa [g] using hx

private lemma box_bump_testFun {n : ℕ} (a b : RN n) (hab : ∀ j : Fin n, a j < b j) (k : ℕ) :
    ∃ ψ : RN n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.univ.pi (fun j => Set.Icc (a j) (b j)) ∧ (∀ x : RN n, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x : RN n, (∀ j : Fin n, |x j - (a j + b j) / 2| ≤ ((b j - a j) / 2) * (1 - 1 / ((k : ℝ) + 2))) → ψ x = 1) ∧
      (∀ x : RN n, x ∉ Set.univ.pi (fun j => Set.Ioo (a j) (b j)) → ψ x = 0) := by
  let c : RN n := fun j => (a j + b j) / 2
  let r : RN n := fun j => (b j - a j) / 2
  have hr : ∀ j, 0 < r j := fun j => by dsimp [r]; linarith [hab j]
  let bump : ∀ j : Fin n, ContDiffBump (c j) := fun j =>
    ⟨r j * (1 - 1 / ((k : ℝ) + 2)), r j, mul_pos (hr j) (by
        have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith),
      by
        have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        nlinarith [hr j]⟩
  let ψ : RN n → ℝ := fun x => ∏ j : Fin n, bump j (x j)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_finset_prod' Finset.univ (fun j (x : RN n) => bump j (x j))
      fun j _ => (bump j).contDiff.comp (contDiff_apply ℝ ℝ j)
  · have hsub : Function.support ψ ⊆ Set.univ.pi (fun j => Set.Icc (a j) (b j)) := by
      intro x hx j _
      rw [Function.mem_support] at hx
      have hne : bump j (x j) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hmem : x j ∈ Metric.closedBall (c j) (r j) := (bump j).tsupport_eq ▸ subTs _ hne
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
      dsimp [c, r] at hmem; exact ⟨by linarith, by linarith⟩
    exact hcsSub (isCompact_univ_pi fun _ => isCompact_Icc) hsub
  · refine closure_minimal (fun x hx j _ => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
    rw [Function.mem_support] at hx
    have hne : bump j (x j) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hmem : x j ∈ Metric.closedBall (c j) (r j) := (bump j).tsupport_eq ▸ subTs _ hne
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    dsimp [c, r] at hmem; exact ⟨by linarith, by linarith⟩
  · intro x
    exact ⟨Finset.prod_nonneg fun j _ => (bump j).nonneg, Finset.prod_le_one (fun j _ => (bump j).nonneg) (fun j _ => (bump j).le_one)⟩
  · intro x hx
    refine Finset.prod_eq_one fun j _ => (bump j).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hx j
  · intro x hx
    simp only [Set.mem_univ_pi, Set.mem_Ioo, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ j) ((bump j).zero_of_le_dist ?_)
    rw [Real.dist_eq]
    by_contra hlt; push Not at hlt
    have habs := abs_lt.mp hlt
    dsimp [bump, c, r] at habs
    exact hj ⟨by linarith, by linarith⟩

private lemma aeZeroBox {n : ℕ} (A B : RN n) {f : RN n → ℝ}
    (hf : IntegrableOn f (Set.univ.pi fun j => Set.Ioo (A j) (B j)) volume)
    (h0 : ∀ φ : RN n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.univ.pi (fun j => Set.Ioo (A j) (B j)) → ∫ x in Set.univ.pi (fun j => Set.Ioo (A j) (B j)), f x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict (Set.univ.pi fun j => Set.Ioo (A j) (B j))), f x = 0 := by
  let U : Set (RN n) := Set.univ.pi fun j => Set.Ioo (A j) (B j)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hsub_zero : ∀ a b : RN n, (∀ j, A j < a j ∧ a j < b j ∧ b j < B j) → ∫ x in Set.univ.pi (fun j => Set.Ioo (a j) (b j)), f x = 0 := by
    intro a b hab
    let K : Set (RN n) := Set.univ.pi fun j => Set.Ioo (a j) (b j)
    have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hK_sub : K ⊆ U := fun x hx j _ =>
      ⟨lt_trans (hab j).1 (hx j trivial).1, lt_trans (hx j trivial).2 (hab j).2.2⟩
    choose ψ hψ_cd hψ_cs hψ_supp hψ_bd hψ_one hψ_zero using
      fun k => box_bump_testFun a b (fun j => (hab j).2.1) k
    have hlim : Tendsto (fun k : ℕ => ∫ x in U, f x * ψ k x)
        atTop (𝓝 (∫ x in U, K.indicator f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun k => hf.aestronglyMeasurable.mul (hψ_cd k).continuous.aestronglyMeasurable)
        hf.norm
        (fun k => aeAll _ fun x => by
          rw [norm_mul, rnn (hψ_bd k x).1]
          exact mul_le_of_le_one_right (nrmNn _) (hψ_bd k x).2)
        (aeAll _ fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indM hx]
        have hgap : ∀ j : Fin n, 0 < (b j - a j) / 2 - |x j - (a j + b j) / 2| := fun j => by
          have hmem := hx j trivial
          have : |x j - (a j + b j) / 2| < (b j - a j) / 2 := by
            rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
          linarith
        have hM_ex : ∃ M : ℕ, ∀ j : Fin n, ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (M : ℝ) := by
          obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin n, ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|))
          refine ⟨M, fun j => lt_of_le_of_lt ?_ hM⟩
          exact Finset.single_le_sum (f := fun i : Fin n =>
            ((b i - a i) / 2) / ((b i - a i) / 2 - |x i - (a i + b i) / 2|))
            (fun i _ => div_nonneg (by linarith [(hab i).2.1]) (hgap i).le) (Finset.mem_univ j)
        obtain ⟨M, hM⟩ := hM_ex
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun k hk => ?_
        have h1 : ψ k x = 1 := hψ_one k x fun j => by
          have hMj := hM j
          have hkj : ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (k : ℝ) + 2 := by
            have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hlt : ((b j - a j) / 2) / ((k : ℝ) + 2) < (b j - a j) / 2 - |x j - (a j + b j) / 2| := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
            have h2 := (div_lt_iff₀ (hgap j)).mp hkj
            linarith
          have h3 : ((b j - a j) / 2) * (1 - 1 / ((k : ℝ) + 2)) =
              (b j - a j) / 2 - ((b j - a j) / 2) / ((k : ℝ) + 2) := by ring
          linarith
        rw [h1, mul_one]
      · rw [indNM hx]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
        rw [hψ_zero k x hx, mul_zero]
    have hzero : (fun k : ℕ => ∫ x in U, f x * ψ k x) = fun _ => 0 := by
      ext k
      refine h0 (ψ k) (hψ_cd k) (hψ_cs k) ((hψ_supp k).trans fun x hx j _ =>
        ⟨lt_of_lt_of_le (hab j).1 (hx j trivial).1, lt_of_le_of_lt (hx j trivial).2 (hab j).2.2⟩)
    rw [hzero] at hlim
    have heq := tendsto_nhds_unique hlim tConst
    rw [sIntInd hK_meas, Set.inter_eq_right.mpr hK_sub] at heq
    exact heq
  let f0 : RN n → ℝ := U.indicator f
  have hf0_int : Integrable f0 volume := (integrable_indicator_iff hU_meas).mpr hf
  have hrat_box : ∀ p q : Fin n → ℚ, ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f0 x = 0 := by
    intro p q
    let BoxIoc : Set (RN n) := Set.univ.pi fun j => Set.Ioc (p j : ℝ) (q j : ℝ)
    let BoxIoo : Set (RN n) := Set.univ.pi fun j => Set.Ioo (p j : ℝ) (q j : ℝ)
    have hIoc_ae : BoxIoc =ᵐ[volume] BoxIoo := Measure.ae_eq_set_pi fun j _ => Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set hIoc_ae]
    by_cases hne : ∀ j : Fin n, max (p j : ℝ) (A j) < min (q j : ℝ) (B j)
    · let a' : RN n := fun j => max (p j : ℝ) (A j)
      let b' : RN n := fun j => min (q j : ℝ) (B j)
      let W : Set (RN n) := Set.univ.pi fun j => Set.Ioo (a' j) (b' j)
      have hW_sub : W ⊆ U := fun x hx j _ =>
        ⟨lt_of_le_of_lt (le_max_right _ _) (hx j trivial).1, lt_of_lt_of_le (hx j trivial).2 (min_le_right _ _)⟩
      have hinter : BoxIoo ∩ U = W := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, BoxIoo, U, W, a', b', max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨h1, h2⟩ j; exact ⟨⟨(h1 j).1, (h2 j).1⟩, ⟨(h1 j).2, (h2 j).2⟩⟩
        · intro h; exact ⟨fun j => ⟨(h j).1.1, (h j).2.1⟩, fun j => ⟨(h j).1.2, (h j).2.2⟩⟩
      dsimp [f0]
      rw [sIntInd hU_meas, hinter]
      let δ : ℕ → RN n := fun k j => (b' j - a' j) / ((k : ℝ) + 3)
      let Wk : ℕ → Set (RN n) := fun k => Set.univ.pi fun j => Set.Ioo (a' j + δ k j) (b' j - δ k j)
      have hWk_sub : ∀ k, Wk k ⊆ W := fun k x hx j _ => by
        have hab' : a' j < b' j := hne j
        have hδ : 0 < δ k j := div_pos (by linarith) (by positivity)
        exact ⟨by linarith [(hx j trivial).1], by linarith [(hx j trivial).2]⟩
      have hfW : IntegrableOn f W volume := hf.mono_set hW_sub
      have hlim : Tendsto (fun k : ℕ => ∫ x in W, (Wk k).indicator f x) atTop (𝓝 (∫ x in W, f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun k => hfW.aestronglyMeasurable.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
          hfW.norm
          (fun k => aeAll _ fun x => by
            by_cases hx : x ∈ Wk k
            · simp [indM hx]
            · simp [indNM hx])
          ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mpr
            (aeAll _ fun x hx => ?_))
        have hgap : ∀ j : Fin n, 0 < min (x j - a' j) (b' j - x j) := fun j =>
          lt_min (sub_pos.mpr (hx j trivial).1) (sub_pos.mpr (hx j trivial).2)
        have hM_ex : ∃ M : ℕ, ∀ j : Fin n, (b' j - a' j) / min (x j - a' j) (b' j - x j) < (M : ℝ) := by
          obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin n, (b' j - a' j) / min (x j - a' j) (b' j - x j))
          refine ⟨M, fun j => lt_of_le_of_lt ?_ hM⟩
          exact Finset.single_le_sum (f := fun i : Fin n => (b' i - a' i) / min (x i - a' i) (b' i - x i))
            (fun i _ => div_nonneg (by linarith [hne i]) (hgap i).le) (Finset.mem_univ j)
        obtain ⟨M, hM⟩ := hM_ex
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun k hk => ?_
        have hx' : x ∈ Wk k := by
          intro j _
          have hδ : δ k j < min (x j - a' j) (b' j - x j) := by
            dsimp [δ]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
            have h1 := (div_lt_iff₀ (hgap j)).mp (hM j)
            have h2 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith [hgap j]
          exact ⟨by linarith [lt_min_iff.mp hδ], by linarith [lt_min_iff.mp hδ]⟩
        rw [indM hx']
      have hzero : (fun k : ℕ => ∫ x in W, (Wk k).indicator f x) = fun _ => 0 := by
        ext k
        rw [sIntInd (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), Set.inter_eq_right.mpr (hWk_sub k)]
        refine hsub_zero (fun j => a' j + δ k j) (fun j => b' j - δ k j) fun j => ?_
        have hab' : a' j < b' j := hne j
        have hδ : 0 < δ k j := div_pos (by linarith) (by positivity)
        have h2δ : 2 * δ k j < b' j - a' j := by
          dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
          nlinarith
        have haA : A j ≤ a' j := le_max_right _ _
        have hbB : b' j ≤ B j := min_le_right _ _
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tConst
    · push Not at hne
      obtain ⟨j₀, hj₀⟩ := hne
      have hemp : BoxIoo ∩ U = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, BoxIoo, U]
        intro ⟨h1, h2⟩
        have hmax : max (p j₀ : ℝ) (A j₀) < x j₀ := max_lt (h1 j₀).1 (h2 j₀).1
        have hmin : x j₀ < min (q j₀ : ℝ) (B j₀) := lt_min (h1 j₀).2 (h2 j₀).2
        linarith
      dsimp [f0]
      rw [sIntInd hU_meas, hemp, setIntegral_empty]
  have hf0_zero : f0 =ᵐ[volume] 0 := ae_eq_zero_of_forall_rat_box hf0_int hrat_box
  rw [ae_restrict_iff' hU_meas]
  filter_upwards [hf0_zero] with x hx hxU
  simpa [f0, indM hxU] using hx

private lemma aeZeroBall {n : ℕ} {R : ℝ} {f : RN n → ℝ}
    (hf : IntegrableOn f (ball n R) volume)
    (h0 : ∀ φ : RN n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball n R → ∫ x in ball n R, f x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict (ball n R)), f x = 0 := by
  let Qbox : (Fin n → ℚ) → (Fin n → ℚ) → Set (RN n) := fun p q =>
    Set.univ.pi fun j => Set.Ioo (p j : ℝ) (q j : ℝ)
  have hbox_zero : ∀ (p q : Fin n → ℚ), Qbox p q ⊆ ball n R → ∀ᵐ x ∂volume, x ∈ Qbox p q → f x = 0 := by
    intro p q hsub
    have hmeas : MeasurableSet (Qbox p q) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    rw [← ae_restrict_iff' hmeas]
    refine aeZeroBox _ _ (hf.mono_set hsub) fun φ hcd hcs hts => ?_
    have h1 := h0 φ hcd hcs (hts.trans hsub)
    have heq : (∫ x in ball n R, f x * φ x) = ∫ x in Qbox p q, f x * φ x := by
      rw [← intInd (bMeas R), ← intInd hmeas]
      congr 1; ext x
      by_cases hx : x ∈ Qbox p q
      · rw [indM (hsub hx), indM hx]
      · rw [indNM hx]
        have hφ0 : φ x = 0 := by by_contra hne; exact hx (hts (subTs φ hne))
        by_cases hxR : x ∈ ball n R <;> simp [hxR, hφ0]
    rwa [heq] at h1
  have hall : ∀ᵐ x ∂volume, ∀ (p q : Fin n → ℚ), Qbox p q ⊆ ball n R → x ∈ Qbox p q → f x = 0 := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
    by_cases hsub : Qbox p q ⊆ ball n R
    · filter_upwards [hbox_zero p q hsub] with x hx _ hmem using hx hmem
    · exact aeAll _ fun _ h => absurd h hsub
  rw [ae_restrict_iff' (bMeas R)]
  filter_upwards [hall] with x hx hxR
  have hopen : IsOpen (ball n R) := ball_isOpen R
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxR
  have hex_pq : ∀ j : Fin n, ∃ p q : ℚ, x j - ε / 2 < (p : ℝ) ∧ (p : ℝ) < x j ∧ x j < (q : ℝ) ∧ (q : ℝ) < x j + ε / 2 := fun j => by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x j - ε / 2 < x j by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x j < x j + ε / 2 by linarith)
    exact ⟨p, q, hp1, hp2, hq1, hq2⟩
  choose p q hp1 hp2 hq1 hq2 using hex_pq
  have hsub : Qbox p q ⊆ ball n R := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖y - x‖ ≤ ε / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Pi.sub_apply, rnabs, abs_le]
      have hyj := hy j trivial
      exact ⟨by linarith [hp1 j, hyj.1], by linarith [hq2 j, hyj.2]⟩
    linarith
  exact hx p q hsub fun j _ => ⟨hp2 j, hq1 j⟩

private lemma caseN1 {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    {u : RN 1 → ℝ} {g : Fin 1 → RN 1 → ℝ} (hsol : IsWeakSol 1 m u g) :
    ∃ (h : Fin 1 → Fin 1 → RN 1 → ℝ), (∀ (i j : Fin 1) (K : Set (RN 1)), IsCompact K → K ⊆ unitBall 1 → IntegrableOn (h i j) K volume) ∧ (∀ i j : Fin 1, HasWeakPartialBall (g i) (h i j) j) ∧ (∀ (K : Set (RN 1)), IsCompact K → K ⊆ unitBall 1 → IntegrableOn
          (fun x => (1 + eucNorm (fun i => g i x)) ^ (m - 2) * ∑ i : Fin 1, ∑ j : Fin 1, (h i j x) ^ 2)
          K volume) := by
  let e : RN 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e.symm ⁻¹' unitBall 1 = Set.Ioo (-1) 1 := by
    ext t
    simp only [Set.mem_preimage, unitBall, Set.mem_ofPred_eq, eucNormSq, Fin.sum_univ_one, Set.mem_Ioo, e]
    change t ^ 2 < 1 ↔ -1 < t ∧ t < 1
    constructor
    · intro h; constructor <;> nlinarith [sqnn (t - 1), sqnn (t + 1)]
    · rintro ⟨h1, h2⟩; nlinarith
  let F1 : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (m / 2 - 1) * t
  have hF1_deriv : ∀ t : ℝ, HasDerivAt F1 ((1 + t ^ 2) ^ (m / 2 - 2) * (1 + (m - 1) * t ^ 2)) t := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    have h2 := h1.rpow_const (p := m / 2 - 1) (Or.inl hpos.ne')
    have h3 := h2.mul (hasDerivAt_id t)
    refine h3.congr_deriv ?_
    have hsplit : (1 + t ^ 2) ^ (m / 2 - 1) = (1 + t ^ 2) ^ (m / 2 - 2) * (1 + t ^ 2) := by
      rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    have hexp : (m / 2 - 1) - 1 = m / 2 - 2 := by ring
    dsimp only [id]
    rw [hexp, hsplit]
    ring
  have hF1_strict : StrictMono F1 := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hF1_deriv t).deriv]
    have h1 : 0 < (1 + t ^ 2) ^ (m / 2 - 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < 1 + (m - 1) * t ^ 2 := by nlinarith [sqnn t]
    exact mul_pos h1 h2
  let g1 : ℝ → ℝ := fun t => g 0 (e.symm t)
  let w : ℝ → ℝ := fun t => F1 (g1 t)
  have hg_memLp : MemLp (g 0) (ENNReal.ofReal m) (volume.restrict (unitBall 1)) := hsol.1.2.1 0
  have hg1_int_m : IntegrableOn (fun t => |g1 t| ^ m) (Set.Ioo (-1) 1) volume := by
    have h1 : Integrable (fun x => ‖g 0 x‖ ^ m) (volume.restrict (unitBall 1)) := by
      have hi := hg_memLp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal (by linarith)] at hi
    have h2 : IntegrableOn (fun x => |g 0 x| ^ m) (unitBall 1) volume := by
      exact h1.congr (aeAll _ fun x => by dsimp only; rw [rnabs])
    have h3 : IntegrableOn (fun t => |g 0 (e.symm t)| ^ m) (e.symm ⁻¹' unitBall 1) volume := (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr h2
    rwa [hpre] at h3
  have hw_int : IntegrableOn w (Set.Ioo (-1) 1) volume := by
    have hm_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioo (-1) 1)) := by
      have hcontF : Continuous F1 := by
        refine (Continuous.rpow (by fun_prop) contC fun t => Or.inl (by positivity)).mul contId
      have hg1_meas : AEStronglyMeasurable g1 (volume.restrict (Set.Ioo (-1) 1)) := by
        have h1 : AEStronglyMeasurable (g 0 ∘ e.symm) (volume.restrict (e.symm ⁻¹' unitBall 1)) := hg_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving
            (hmp.symm.restrict_preimage_emb e.symm.measurableEmbedding (unitBall 1)).quasiMeasurePreserving
        rwa [hpre] at h1
      exact hcontF.comp_aestronglyMeasurable hg1_meas
    have hdom : IntegrableOn (fun t => 2 + 2 * |g1 t| ^ m) (Set.Ioo (-1) 1) volume := (integrableOn_const (by simp [Real.volume_Ioo])).add (hg1_int_m.const_mul 2)
    refine hdom.mono' hm_meas (aeAll _ fun t => ?_)
    rw [rnabs]
    dsimp [w, F1]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + (g1 t) ^ 2) _)]
    have hle1 : (1 + (g1 t) ^ 2) ^ (m / 2 - 1) * |g1 t| ≤ (1 + (g1 t) ^ 2) ^ ((m - 1) / 2) := by
      have habs : |g1 t| ≤ (1 + (g1 t) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      calc
        (1 + (g1 t) ^ 2) ^ (m / 2 - 1) * |g1 t|
          ≤ (1 + (g1 t) ^ 2) ^ (m / 2 - 1) * (1 + (g1 t) ^ 2) ^ ((1 : ℝ) / 2) := mlml habs (rpn (by positivity) _)
        _ = (1 + (g1 t) ^ 2) ^ ((m - 1) / 2) := by
            rw [← rpAdd (by positivity : 0 < 1 + (g1 t) ^ 2)]; congr 1; ring
    have hle2 : (1 + (g1 t) ^ 2) ^ ((m - 1) / 2) ≤ 2 + 2 * |g1 t| ^ m := by
      by_cases hbig : |g1 t| ≤ 1
      · have hsq : 1 + (g1 t) ^ 2 ≤ 2 := by
          have : |g1 t| ^ 2 ≤ 1 := by nlinarith [abnn (g1 t)]
          rw [sq_abs] at this; linarith
        have h1 : (1 + (g1 t) ^ 2) ^ ((m - 1) / 2) ≤ (2 : ℝ) ^ ((m - 1) / 2) := rple (by positivity) hsq (by linarith)
        have h2 : (2 : ℝ) ^ ((m - 1) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [rp1] at h2
        linarith [rpn (abnn (g1 t)) m]
      · push Not at hbig
        have hsq : 1 + (g1 t) ^ 2 ≤ 2 * |g1 t| ^ 2 := by
          have : (1 : ℝ) ≤ |g1 t| ^ 2 := by nlinarith
          rw [sq_abs] at this ⊢; linarith
        have h1 : (1 + (g1 t) ^ 2) ^ ((m - 1) / 2) ≤ (2 * |g1 t| ^ 2) ^ ((m - 1) / 2) := rple (by positivity) hsq (by linarith)
        rw [mulRp (by norm_num) (sqnn _), ← rpNat |g1 t| 2, ← rpMul (abnn _)] at h1
        have hexp : ((2 : ℕ) : ℝ) * ((m - 1) / 2) = m - 1 := by push_cast; ring
        rw [hexp] at h1
        have h2p : (2 : ℝ) ^ ((m - 1) / 2) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) (show (m - 1) / 2 ≤ 1 by linarith)
        have hpow : |g1 t| ^ (m - 1) ≤ |g1 t| ^ m := Real.rpow_le_rpow_of_exponent_le hbig.le (by linarith)
        have hpow2 : (2 : ℝ) ^ ((m - 1) / 2) * |g1 t| ^ (m - 1) ≤ 2 * |g1 t| ^ m := mul_le_mul h2p hpow (rpn (abnn _) _) (by norm_num)
        linarith
    exact hle1.trans hle2
  have hw_orth : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (-1) 1 → ∫ t in Set.Ioo (-1) 1, w t * deriv ψ t = 0 := by
    intro ψ hψ_cd hψ_cs hψ_ts
    let φ : RN 1 → ℝ := fun x => ψ (x 0)
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.comp (contDiff_apply ℝ ℝ 0)
    have hφ_ts : tsupport φ ⊆ unitBall 1 := by
      have hsub : Function.support φ ⊆ e.symm '' tsupport ψ := by
        intro x hx
        rw [Function.mem_support] at hx
        exact ⟨x 0, subTs ψ hx, by ext i; fin_cases i; rfl⟩
      have hcomp_img : IsCompact (e.symm '' tsupport ψ) := hψ_cs.image (continuous_pi fun _ => contId)
      refine (closure_minimal hsub hcomp_img.isClosed).trans ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Set.Ioo (-1) 1 := hψ_ts ht
      rw [← hpre] at ht'
      exact ht'
    have hφ_cs : HasCompactSupport φ := by
      have hsub : Function.support φ ⊆ e.symm '' tsupport ψ := by
        intro x hx
        rw [Function.mem_support] at hx
        exact ⟨x 0, subTs ψ hx, by ext i; fin_cases i; rfl⟩
      exact hcsSub
        (hψ_cs.image (continuous_pi fun _ => contId)) hsub
    have hfd : ∀ x : RN 1, fderiv ℝ φ x (Pi.single 0 1) = deriv ψ (x 0) := by
      intro x
      let γ : ℝ → RN 1 := fun s => x + s • Pi.single 0 (1 : ℝ)
      have hγ0 : γ 0 = x := by simp [γ]
      have hγ : HasDerivAt γ (Pi.single 0 (1 : ℝ)) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add x
        rw [one_smul] at h1; exact h1
      have hd1 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ x (Pi.single 0 1)) 0 := by
        have h := (hφ_cd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
        rwa [hγ0] at h
      have hd2 : HasDerivAt (fun s => φ (γ s)) (deriv ψ (x 0)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hψd : HasDerivAt ψ (deriv ψ (x 0 + 0)) (x 0 + 0) := (hψ_cd.differentiable (by simp) (x 0 + 0)).hasDerivAt
        have hc := hψd.comp 0 hlin
        rw [add_zero, mul_one] at hc
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        dsimp [φ, γ]; simp
      exact hd1.unique hd2
    have h0 := hsol.2 φ ⟨hφ_cd, hφ_cs, hφ_ts⟩
    rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre] at h0
    refine Eq.trans ?_ h0
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [Fin.sum_univ_one, eucNormSq, hfd]
    rfl
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb0_pos : 0 < ∫ t in Set.Ioo (-1 : ℝ) 1, b0 t := by
    have hi : IntegrableOn b0 (Set.Ioo (-1) 1) volume := b0.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsub : Set.Ioo (-1 / 4 : ℝ) (1 / 4) ⊆ Set.Ioo (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : (∫ t in Set.Ioo (-1 / 4 : ℝ) (1 / 4), (1 : ℝ)) ≤ ∫ t in Set.Ioo (-1 / 4 : ℝ) (1 / 4), b0 t := by
      refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) (hi.mono_set hsub)
        measurableSet_Ioo fun t ht => ?_
      rw [b0.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, rnabs, abs_le]
        dsimp [b0]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    have h2 : (∫ t in Set.Ioo (-1 / 4 : ℝ) (1 / 4), b0 t) ≤ ∫ t in Set.Ioo (-1) 1, b0 t := setIntegral_mono_set hi (aeAll _ fun _ => b0.nonneg) (Eventually.of_forall hsub)
    have hvol : (∫ t in Set.Ioo (-1 / 4 : ℝ) (1 / 4), (1 : ℝ)) = 1 / 2 := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith
  let ρ : ℝ → ℝ := fun t => (∫ s in Set.Ioo (-1 : ℝ) 1, b0 s)⁻¹ * b0 t
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_const.mul b0.contDiff
  have hρ_ts : tsupport ρ ⊆ Set.Icc (-1 / 2) (1 / 2) := by
    have hsub : Function.support ρ ⊆ Metric.closedBall (0 : ℝ) (1 / 2) := fun t ht =>
      b0.tsupport_eq ▸ subTs b0 (fun h0 => ht (by simp [ρ, h0]))
    refine (closure_minimal hsub Metric.isClosed_closedBall).trans fun t ht => ?_
    rw [Metric.mem_closedBall, dist_zero_right, rnabs, abs_le] at ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hρ_int1 : ∫ t in Set.Ioo (-1 : ℝ) 1, ρ t = 1 := by
    dsimp [ρ]; rw [intCMul, inv_mul_cancel₀ hb0_pos.ne']
  let c : ℝ := ∫ t in Set.Ioo (-1 : ℝ) 1, w t * ρ t
  have hw_ae_c : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1) 1)), w t = c := by
    let F_diff : RN 1 → ℝ := fun x => w (x 0) - c
    have hbox_eq : Set.univ.pi (fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1) = unitBall 1 := by
      ext x
      simp only [Set.mem_univ_pi, Set.mem_Ioo, unitBall, Set.mem_ofPred_eq, eucNormSq, Fin.sum_univ_one]
      constructor
      · intro h; have := h 0; nlinarith
      · intro h i; fin_cases i; change -1 < x 0 ∧ x 0 < 1
        constructor <;> nlinarith [sqnn (x 0 - 1), sqnn (x 0 + 1)]
    have hF_int : IntegrableOn F_diff (Set.univ.pi fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1) volume := by
      have hw_c : IntegrableOn (fun t => w t - c) (Set.Ioo (-1) 1) volume := hw_int.sub (integrableOn_const (by simp [Real.volume_Ioo]))
      rw [← hpre] at hw_c
      have heq_f : F_diff ∘ e.symm = fun t => w t - c := funext fun _ => rfl
      have h1 := (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mp (heq_f.symm ▸ hw_c)
      rwa [hbox_eq]
    have hF_zero : ∀ᵐ x ∂(volume.restrict (Set.univ.pi fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1)), F_diff x = 0 := by
      refine aeZeroBox _ _ hF_int fun φ hφ_cd hφ_cs hφ_ts => ?_
      let η : ℝ → ℝ := fun t => φ (e.symm t)
      have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := hφ_cd.comp (contDiff_pi.mpr fun _ => contDiff_id)
      have hη_ts : tsupport η ⊆ Set.Ioo (-1) 1 := by
        have hsub : Function.support η ⊆ e '' tsupport φ := fun t ht =>
          ⟨e.symm t, subTs φ ht, by simp [e]⟩
        have hcomp_img : IsCompact (e '' tsupport φ) := hφ_cs.image (continuous_apply 0)
        refine (closure_minimal hsub hcomp_img.isClosed).trans ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hφ_ts hx 0 trivial
      have hη_cs : HasCompactSupport η := by
        have hsub : Function.support η ⊆ e '' tsupport φ := fun t ht =>
          ⟨e.symm t, subTs φ ht, by simp [e]⟩
        exact hcsSub (hφ_cs.image (continuous_apply 0)) hsub
      let Iη : ℝ := ∫ s in Set.Ioo (-1 : ℝ) 1, η s
      let f_in : ℝ → ℝ := fun s => η s - Iη * ρ s
      have hf_in_cd : ContDiff ℝ (⊤ : ℕ∞) f_in := hη_cd.sub (contDiff_const.mul hρ_cd)
      have hf_in_ts : tsupport f_in ⊆ Set.Ioo (-1) 1 := by
        have hsub : Function.support f_in ⊆ tsupport η ∪ Set.Icc (-1 / 2) (1 / 2) := fun s hs => by
          rw [Function.mem_support] at hs
          by_contra hnot
          simp only [Set.mem_union, not_or] at hnot
          have h1 : η s = 0 := by by_contra hne; exact hnot.1 (subTs η hne)
          have h2 : ρ s = 0 := by by_contra hne; exact hnot.2 (hρ_ts (subTs ρ hne))
          exact hs (by simp [f_in, h1, h2])
        refine (closure_minimal hsub (hη_cs.isClosed.union isClosed_Icc)).trans ?_
        rintro s (hs | hs)
        · exact hη_ts hs
        · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hf_in_cs : HasCompactSupport f_in := hcsSub (hη_cs.union isCompact_Icc)
          (subTs f_in |>.trans (closure_minimal (fun s hs => by
            rw [Function.mem_support] at hs
            by_contra hnot; simp only [Set.mem_union, not_or] at hnot
            have h1 : η s = 0 := by by_contra hne; exact hnot.1 (subTs η hne)
            have h2 : ρ s = 0 := by by_contra hne; exact hnot.2 (hρ_ts (subTs ρ hne))
            exact hs (by simp [f_in, h1, h2])) (hη_cs.isClosed.union isClosed_Icc)))
      let ψ : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, f_in s
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (f_in t) t := fun t =>
        intervalIntegral.integral_hasDerivAt_right (hf_in_cd.continuous.intervalIntegrable _ _)
          (hf_in_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hf_in_cd.continuous.continuousAt
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
        rw [contDiff_infty]
        intro k
        cases k with
        | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hψ_deriv t).continuousAt)
        | succ m' =>
          rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
          refine ⟨fun t => (hψ_deriv t).differentiableAt, by simp, ?_⟩
          have hd_eq : deriv ψ = f_in := funext fun t => (hψ_deriv t).deriv
          rw [hd_eq]
          exact contDiff_infty.mp hf_in_cd m'
      obtain ⟨r, hr0, hr1, hr_sub⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ tsupport f_in ⊆ Set.Icc (-r) r := by
        have hK_sub : e.symm '' tsupport f_in ⊆ unitBall 1 := by
          rintro _ ⟨t, ht, rfl⟩
          have ht' := hf_in_ts ht
          rw [← hpre] at ht'; exact ht'
        obtain ⟨r, hr0, hr1, hbr⟩ := compact_subset_ball (hf_in_cs.image (continuous_pi fun _ => contId)) hK_sub
        refine ⟨r, hr0, hr1, fun t ht => ?_⟩
        have hmem := hbr ⟨t, ht, rfl⟩
        have habs : |t| < r := by
          have hlt : eucNorm (e.symm t) < r := (memB hr0.le).mp hmem
          have h1 : |t| ≤ eucNorm (e.symm t) := by
            have := abs_le_eN (e.symm t) 0
            simpa [e] using this
          linarith
        exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
      have hψ_supp_sub : Function.support ψ ⊆ Set.Icc (-r) r := by
        intro t ht
        rw [Function.mem_support] at ht
        by_contra hnot
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        apply ht
        rcases hnot with hlt | hgt
        · dsimp [ψ]
          rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun s hs => by
            by_contra hne
            have hs_in := hr_sub (subTs f_in hne)
            have hle_t : s ≤ max (-1) t := hs.2
            have : max (-1) t < -r := max_lt (by linarith) hlt
            linarith [hs_in.1]), intervalIntegral.integral_zero]
        · dsimp [ψ]
          have hsplit : (∫ s in (-1 : ℝ)..t, f_in s) = (∫ s in (-1 : ℝ)..1, f_in s) + ∫ s in (1 : ℝ)..t, f_in s := (intervalIntegral.integral_add_adjacent_intervals
              (hf_in_cd.continuous.intervalIntegrable _ _)
              (hf_in_cd.continuous.intervalIntegrable _ _)).symm
          have htail0 : ∫ s in (1 : ℝ)..t, f_in s = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun s hs => by
              by_contra hne
              have hs_in := hr_sub (subTs f_in hne)
              have hle : min 1 t ≤ s := hs.1
              have : r < min 1 t := lt_min hr1 hgt
              linarith [hs_in.2]), intervalIntegral.integral_zero]
          have htot0 : ∫ s in (-1 : ℝ)..1, f_in s = 0 := by
            rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
            have hi1 : IntegrableOn η (Set.Ioo (-1) 1) volume := hη_cd.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
            have hi2 : IntegrableOn ρ (Set.Ioo (-1) 1) volume := hρ_cd.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
            dsimp [f_in]
            rw [intSub hi1 (hi2.const_mul Iη), intCMul, hρ_int1, mul_one, sub_self]
          linarith
      have hψ_ts : tsupport ψ ⊆ Set.Ioo (-1) 1 := (closure_minimal hψ_supp_sub isClosed_Icc).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hψ_cs : HasCompactSupport ψ := hcsSub isCompact_Icc hψ_supp_sub
      have h0 := hw_orth ψ hψ_cd hψ_cs hψ_ts
      have hd_eq : ∀ t, deriv ψ t = f_in t := fun t => (hψ_deriv t).deriv
      simp_rw [hd_eq] at h0
      have hi_wη : IntegrableOn (fun t => w t * η t) (Set.Ioo (-1) 1) volume := by
        obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
        refine (hw_int.norm.const_mul (max Mη 0)).mono'
          (hw_int.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (aeAll _ fun t ht => ?_))
        rw [norm_mul, mul_comm]
        exact mlmr ((hMη t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)) (nrmNn _)
      have hi_wρ : IntegrableOn (fun t => w t * ρ t) (Set.Ioo (-1) 1) volume := by
        obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_cd.continuous.continuousOn
        refine (hw_int.norm.const_mul (max Mρ 0)).mono'
          (hw_int.aestronglyMeasurable.mul hρ_cd.continuous.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (aeAll _ fun t ht => ?_))
        rw [norm_mul, mul_comm]
        exact mlmr ((hMρ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)) (nrmNn _)
      have hsplit_w : (fun t => w t * f_in t) = fun t => w t * η t - Iη * (w t * ρ t) := by
        ext t; dsimp [f_in]; ring
      rw [hsplit_w, intSub hi_wη (hi_wρ.const_mul Iη), intCMul] at h0
      have hInt_eq : (∫ t in Set.Ioo (-1) 1, (w t - c) * η t) = 0 := by
        have hsub2 : (fun t => (w t - c) * η t) = fun t => w t * η t - c * η t := by ext t; ring
        have hi_η : IntegrableOn η (Set.Ioo (-1) 1) volume := hη_cd.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [hsub2, intSub hi_wη (hi_η.const_mul c), intCMul]
        dsimp [c, Iη] at h0 ⊢; linarith
      rw [hbox_eq, ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
      exact hInt_eq
    rw [hbox_eq] at hF_zero
    have h1 := (hmp.symm.restrict_preimage_emb e.symm.measurableEmbedding (unitBall 1)).quasiMeasurePreserving.ae_eq_comp hF_zero
    rw [hpre] at h1
    refine h1.mono fun t ht => ?_
    have : w t - c = 0 := by simpa [F_diff, e] using ht
    linarith
  have hpos_meas : (volume.restrict (Set.Ioo (-1 : ℝ) 1)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hex_t0 : ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 1, w t₀ = c := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), t ∈ Set.Ioo (-1 : ℝ) 1 ∧ w t = c := (ae_restrict_mem measurableSet_Ioo).and hw_ae_c
    have hne : ({t : ℝ | t ∈ Set.Ioo (-1 : ℝ) 1 ∧ w t = c}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∀ᵐ _t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), False := h1.mono fun t ht => by
          have : t ∈ (∅ : Set ℝ) := hemp ▸ ht
          exact this
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h0
      exact hpos_meas (by simp [h0])
    exact hne
  obtain ⟨t₀, _, ht₀⟩ := hex_t0
  let a₀ : ℝ := g1 t₀
  have hg_const : ∀ᵐ x ∂(volume.restrict (unitBall 1)), g 0 x = a₀ := by
    have hg1_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), g1 t = a₀ := hw_ae_c.mono fun t ht => hF1_strict.injective (ht.trans ht₀.symm)
    rw [← hpre] at hg1_ae
    have h1 := (hmp.restrict_preimage_emb e.measurableEmbedding (e.symm ⁻¹' unitBall 1)).quasiMeasurePreserving.ae_eq_comp hg1_ae
    have hpre2 : e ⁻¹' (e.symm ⁻¹' unitBall 1) = unitBall 1 := by ext x; simp
    rw [hpre2] at h1
    refine h1.mono fun x hx => ?_
    have hxeq : uniqueElim (x 0) = x := by ext i; fin_cases i; rfl
    simpa [g1, e, hxeq] using hx
  refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ => integrableOn_zero, fun i j φ hφ => ?_, fun _ _ _ => by simp⟩
  fin_cases i; fin_cases j
  simp only [Fin.mk_zero, zero_mul, integral_zero]
  have hae : (fun x => g 0 x * fderiv ℝ φ x (Pi.single 0 1)) =ᵐ[volume.restrict (unitBall 1)]
      fun x => a₀ * fderiv ℝ φ x (Pi.single 0 1) :=
    hg_const.mono fun x hx => by dsimp only; rw [hx]
  rw [integral_congr_ae hae, intCMul, ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
  let ψ : ℝ → ℝ := fun t => φ (e.symm t)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.1.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have hfd : ∀ t : ℝ, fderiv ℝ φ (e.symm t) (Pi.single 0 1) = deriv ψ t := fun t => by
    let γ : ℝ → RN 1 := fun s => e.symm t + s • Pi.single 0 (1 : ℝ)
    have hγ0 : γ 0 = e.symm t := by simp [γ]
    have hγ : HasDerivAt γ (Pi.single 0 (1 : ℝ)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add (e.symm t)
      rw [one_smul] at h1; exact h1
    have hd1 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (e.symm t) (Pi.single 0 1)) 0 := by
      have h := (hφ.1.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at h
    have hd2 : HasDerivAt (fun s => φ (γ s)) (deriv ψ t) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
      have hψd : HasDerivAt ψ (deriv ψ (t + 0)) (t + 0) := (hψ_cd.differentiable (by simp) (t + 0)).hasDerivAt
      have hc := hψd.comp 0 hlin
      rw [add_zero, mul_one] at hc
      refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp [ψ, γ, e]; congr 1; ext i; fin_cases i; simp
    exact hd1.unique hd2
  have hcongr : (∫ t in Set.Ioo (-1 : ℝ) 1, fderiv ℝ φ (e.symm t) (Pi.single 0 1)) =
      ∫ t in (-1 : ℝ)..1, deriv ψ t := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => hfd t
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun t _ => (hψ_cd.differentiable (by simp) t).hasDerivAt)
    (((contDiff_infty.mp hψ_cd 1).continuous_deriv le_rfl).intervalIntegrable (-1) 1)]
  have hψ1 : ψ 1 = 0 := by
    by_contra hne
    have hmem : e.symm 1 ∈ unitBall 1 := hφ.2.2 (subTs φ hne)
    simp [unitBall, eucNormSq, e] at hmem
  have hψm1 : ψ (-1) = 0 := by
    by_contra hne
    have hmem : e.symm (-1) ∈ unitBall 1 := hφ.2.2 (subTs φ hne)
    simp [unitBall, eucNormSq, e] at hmem
  rw [hψ1, hψm1]; ring


/-! ### Section 2: `L^p` Hölder/Jensen, Mollification, Translation Continuity, Weak PDE Extension & Chain Rule -/

private lemma mlpIff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} :
    MemLp f (ENNReal.ofReal p) μ ↔ AEStronglyMeasurable f μ ∧ Integrable (fun x => |f x| ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    refine ⟨h.aestronglyMeasurable, ?_⟩
    have hi := h.integrable_norm_rpow hp0 hp_top
    rwa [ENNReal.toReal_ofReal hp.le] at hi
  · rintro ⟨hm, hi⟩
    refine ⟨hm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top, ENNReal.toReal_ofReal hp.le]
    have hlt : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) < ⊤ := by
      have hf := hi.hasFiniteIntegral
      unfold HasFiniteIntegral at hf
      have hae : (fun x => ‖f x‖ₑ ^ p) = fun x => ‖|f x| ^ p‖ₑ := by
        ext x
        rw [← ofReal_norm, ← ofReal_norm, rnabs, rnn (rpn (abnn _) p), ENNReal.ofReal_rpow_of_nonneg (abnn _) hp.le]
      rwa [hae]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma intHolder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {u v : α → ℝ}
    (hu_m : AEStronglyMeasurable u μ) (hv_m : AEStronglyMeasurable v μ)
    (hu_int : Integrable (fun x => |u x| ^ p) μ) (hv_int : Integrable (fun x => |v x| ^ q) μ) :
    Integrable (fun x => u x * v x) μ ∧
    (∫ x, |u x * v x| ∂μ) ≤ (∫ x, |u x| ^ p ∂μ) ^ (1 / p) * (∫ x, |v x| ^ q ∂μ) ^ (1 / q) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hL_p : (∫⁻ x, ENNReal.ofReal |u x| ^ p ∂μ) = ENNReal.ofReal (∫ x, |u x| ^ p ∂μ) := by
    have heq : (fun x => ENNReal.ofReal |u x| ^ p) = fun x => ENNReal.ofReal (|u x| ^ p) := by
      ext x; exact (ENNReal.ofReal_rpow_of_nonneg (abnn _) hp.le)
    rw [heq, ofReal_integral_eq_lintegral_ofReal hu_int (aeAll _ fun _ => rpn (abnn _) _)]
  have hL_q : (∫⁻ x, ENNReal.ofReal |v x| ^ q ∂μ) = ENNReal.ofReal (∫ x, |v x| ^ q ∂μ) := by
    have heq : (fun x => ENNReal.ofReal |v x| ^ q) = fun x => ENNReal.ofReal (|v x| ^ q) := by
      ext x; exact (ENNReal.ofReal_rpow_of_nonneg (abnn _) hq.le)
    rw [heq, ofReal_integral_eq_lintegral_ofReal hv_int (aeAll _ fun _ => rpn (abnn _) _)]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (ENNReal.measurable_ofReal.comp_aemeasurable hu_m.norm.aemeasurable)
    (ENNReal.measurable_ofReal.comp_aemeasurable hv_m.norm.aemeasurable)
  simp only [rnabs, Pi.mul_apply, Function.comp_apply] at hhold
  rw [hL_p, hL_q] at hhold
  have hprod_eq : (fun x => ENNReal.ofReal |u x| * ENNReal.ofReal |v x|) =
      fun x => ENNReal.ofReal |u x * v x| := by
    ext x; rw [← ENNReal.ofReal_mul (abnn _), abs_mul]
  rw [hprod_eq] at hhold
  have hrhs_eq :
      ENNReal.ofReal (∫ x, |u x| ^ p ∂μ) ^ (1 / p) * ENNReal.ofReal (∫ x, |v x| ^ q ∂μ) ^ (1 / q) =
      ENNReal.ofReal ((∫ x, |u x| ^ p ∂μ) ^ (1 / p) * (∫ x, |v x| ^ q ∂μ) ^ (1 / q)) := by
    have hnn1 : 0 ≤ ∫ x, |u x| ^ p ∂μ := intnn fun _ => rpn (abnn _) _
    have hnn2 : 0 ≤ ∫ x, |v x| ^ q ∂μ := intnn fun _ => rpn (abnn _) _
    rw [ENNReal.ofReal_rpow_of_nonneg hnn1 (by positivity), ENNReal.ofReal_rpow_of_nonneg hnn2 (by positivity), ← ENNReal.ofReal_mul (rpn hnn1 _)]
  rw [hrhs_eq] at hhold
  have hint : Integrable (fun x => u x * v x) μ := by
    refine ⟨hu_m.mul hv_m, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun x => ‖u x * v x‖ₑ) = fun x => ENNReal.ofReal |u x * v x| := by
      ext x; rw [← ofReal_norm, rnabs]
    rw [heq]
    exact lt_of_le_of_lt hhold ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint.abs (aeAll _ fun _ => abnn _)] at hhold
  have hnn_rhs : 0 ≤ (∫ x, |u x| ^ p ∂μ) ^ (1 / p) * (∫ x, |v x| ^ q ∂μ) ^ (1 / q) := mnn (rpn (intnn fun _ => rpn (abnn _) _) _)
      (rpn (intnn fun _ => rpn (abnn _) _) _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hhold

private lemma rpowWtIntLe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f w : α → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hw_m : AEStronglyMeasurable w μ)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w μ) (hw_one : ∫ x, w x ∂μ = 1)
    (hfw_int : Integrable (fun x => |f x| ^ p * w x) μ) :
    |∫ x, f x * w x ∂μ| ^ p ≤ ∫ x, |f x| ^ p * w x ∂μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [rp1]
    calc
      |∫ x, f x * w x ∂μ|
        ≤ ∫ x, |f x * w x| ∂μ := by simpa [rnabs] using norm_integral_le_integral_norm (fun x => f x * w x)
      _ = ∫ x, |f x| * w x ∂μ := by
          congr 1; ext x; rw [abs_mul, abOfNn (hw_nn x)]
  · let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]; ring⟩
    have hq_pos : 0 < q := hpq.symm.pos
    let u : α → ℝ := fun x => |f x| * (w x) ^ (1 / p)
    let v : α → ℝ := fun x => (w x) ^ (1 / q)
    have hu_m : AEStronglyMeasurable u μ := hf_m.abs.mul (hw_m.pow_const (1 / p))
    have hv_m : AEStronglyMeasurable v μ := hw_m.pow_const (1 / q)
    have hu_pow : (fun x => |u x| ^ p) = fun x => |f x| ^ p * w x := by
      ext x
      dsimp [u]
      rw [abOfNn (mnn (abnn _) (rpn (hw_nn x) _)), mulRp (abnn _) (rpn (hw_nn x) _), ← rpMul (hw_nn x), one_div_mul_cancel (by linarith : p ≠ 0), rp1]
    have hv_pow : (fun x => |v x| ^ q) = w := by
      ext x
      dsimp [v]
      rw [abOfNn (rpn (hw_nn x) _), ← rpMul (hw_nn x), one_div_mul_cancel hq_pos.ne', rp1]
    have hu_int : Integrable (fun x => |u x| ^ p) μ := by rw [hu_pow]; exact hfw_int
    have hv_int : Integrable (fun x => |v x| ^ q) μ := by rw [hv_pow]; exact hw_int
    obtain ⟨_, hhold⟩ := intHolder hpq hu_m hv_m hu_int hv_int
    rw [hu_pow, hv_pow, hw_one, Real.one_rpow, mul_one] at hhold
    have huv : (fun x => |u x * v x|) = fun x => |f x * w x| := by
      ext x
      dsimp [u, v]
      rw [abs_mul, abOfNn (mnn (abnn _) (rpn (hw_nn x) _)), abOfNn (rpn (hw_nn x) _), mul_assoc, ← Real.rpow_add_of_nonneg (hw_nn x) (by positivity) (by positivity), one_div, one_div, hpq.inv_add_inv_eq_one, rp1, abs_mul, abOfNn (hw_nn x)]
    rw [huv] at hhold
    have habs : |∫ x, f x * w x ∂μ| ≤ (∫ x, |f x| ^ p * w x ∂μ) ^ (1 / p) := by
      have h1 : |∫ x, f x * w x ∂μ| ≤ ∫ x, |f x * w x| ∂μ := by
        simpa [rnabs] using norm_integral_le_integral_norm (fun x => f x * w x)
      exact h1.trans hhold
    have hrhs_nn : 0 ≤ ∫ x, |f x| ^ p * w x ∂μ := intnn fun x => mnn (rpn (abnn _) _) (hw_nn x)
    calc
      |∫ x, f x * w x ∂μ| ^ p
        ≤ ((∫ x, |f x| ^ p * w x ∂μ) ^ (1 / p)) ^ p := rple (abnn _) habs (by linarith)
      _ = ∫ x, |f x| ^ p * w x ∂μ := by
          rw [← rpMul hrhs_nn, one_div_mul_cancel (by linarith : p ≠ 0), rp1]

private lemma tendIntRpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f_seq : ℕ → α → ℝ} {f : α → ℝ}
    (hf_seq : ∀ k, MemLp (f_seq k) (ENNReal.ofReal p) μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hdiff : Tendsto (fun k => ∫ x, |f_seq k x - f x| ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => (∫ x, |f_seq k x| ^ p ∂μ) ^ (1 / p)) atTop (𝓝 ((∫ x, |f x| ^ p ∂μ) ^ (1 / p))) ∧
    Tendsto (fun k => ∫ x, |f_seq k x| ^ p ∂μ) atTop (𝓝 (∫ x, |f x| ^ p ∂μ)) := by
  have hp_pos : 0 < p := by linarith
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_one⟩
  have hLp_eq : ∀ (q : α → ℝ) (hq : MemLp q (ENNReal.ofReal p) μ), ‖hq.toLp q‖ = (∫ x, |q x| ^ p ∂μ) ^ (1 / p) := fun q hq => by
    rw [Lp.norm_def, eLpNorm_congr_ae hq.coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    have hint_q := ((mlpIff hp_pos).mp hq).2
    have heq : (fun x => ‖q x‖ₑ ^ p) = fun x => ENNReal.ofReal (|q x| ^ p) := by
      ext x; rw [← ofReal_norm, rnabs, ENNReal.ofReal_rpow_of_nonneg (abnn _) hp_pos.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_q (aeAll _ fun _ => rpn (abnn _) _), ENNReal.ofReal_rpow_of_nonneg (intnn fun _ => rpn (abnn _) _) (by positivity), ENNReal.toReal_ofReal (rpn (intnn fun _ => rpn (abnn _) _) _)]
  have hnd : Tendsto (fun k => (∫ x, |f_seq k x - f x| ^ p ∂μ) ^ (1 / p)) atTop (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto).comp hdiff
    rwa [rp0 (by positivity : (1 : ℝ) / p ≠ 0)] at h0
  have hnorm : Tendsto (fun k => (∫ x, |f_seq k x| ^ p ∂μ) ^ (1 / p)) atTop
      (𝓝 ((∫ x, |f x| ^ p ∂μ) ^ (1 / p))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => nrmNn _) (fun k => ?_) hnd
    have hsub_lp : (hf_seq k).toLp (f_seq k) - hf.toLp f = ((hf_seq k).sub hf).toLp (f_seq k - f) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((hf_seq k).toLp _) (hf.toLp _), (hf_seq k).coeFn_toLp, hf.coeFn_toLp, ((hf_seq k).sub hf).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
    rw [← hLp_eq _ (hf_seq k), ← hLp_eq _ hf, rnabs]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [hsub_lp, hLp_eq _ ((hf_seq k).sub hf)]; rfl
  refine ⟨hnorm, ?_⟩
  have hpow := ((Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto).comp hnorm
  have h1 : ∀ k, ((∫ x, |f_seq k x| ^ p ∂μ) ^ (1 / p)) ^ p = ∫ x, |f_seq k x| ^ p ∂μ := fun k => by
    rw [← rpMul (intnn fun _ => rpn (abnn _) _), one_div_mul_cancel hp_pos.ne', rp1]
  have h2 : ((∫ x, |f x| ^ p ∂μ) ^ (1 / p)) ^ p = ∫ x, |f x| ^ p ∂μ := by
    rw [← rpMul (intnn fun _ => rpn (abnn _) _), one_div_mul_cancel hp_pos.ne', rp1]
  rw [h2] at hpow
  exact hpow.congr fun k => h1 k

private lemma intCompSmul :
    ∀ (n : ℕ) {c : ℝ}, 0 < c → ∀ {f : RN n → ℝ}, Continuous f → HasCompactSupport f → ∫ y : RN n, f (c • y) = c ^ (-(n : ℝ)) * ∫ y : RN n, f y := by
  intro n
  induction n with
  | zero =>
    intro c _ f _ _
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
    congr 1; ext y; congr 1; ext i; exact Fin.elim0 i
  | succ n ih =>
    intro c hc f hf_cont hf_cs
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))).symm
    have hcomm : ∀ p : ℝ × RN n, c • e.symm p = e.symm (c * p.1, c • p.2) := fun ⟨t, z⟩ => by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · intro j; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_cs
    have hfc_cont : Continuous (fun y : RN (n + 1) => f (c • y)) := hf_cont.comp (contId.const_smul c)
    have hfc_cs : HasCompactSupport (fun y : RN (n + 1) => f (c • y)) := hf_cs.comp_homeomorph (Homeomorph.smulOfNeZero c hc.ne')
    have hfc_int : Integrable (fun y : RN (n + 1) => f (c • y)) volume := hfc_cont.integrable_of_hasCompactSupport hfc_cs
    have hf_p : Integrable (fun p : ℝ × RN n => f (e.symm p)) (volume.prod volume) := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int
    have hfc_p : Integrable (fun p : ℝ × RN n => f (e.symm (c * p.1, c • p.2))) (volume.prod volume) := by
      have h := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hfc_int
      exact h.congr (aeAll _ fun p => by dsimp [Function.comp]; rw [hcomm])
    have h1 : (∫ y : RN (n + 1), f (c • y)) = ∫ t : ℝ, ∫ z : RN n, f (e.symm (c * t, c • z)) := by
      have h := hmp.integral_comp e.symm.measurableEmbedding (fun y => f (c • y))
      rw [← h, show (fun p : ℝ × RN n => f (c • e.symm p)) = fun p => f (e.symm (c * p.1, c • p.2)) from
        funext fun p => by rw [hcomm]]
      exact integral_prod (fun p : ℝ × RN n => f (e.symm (c * p.1, c • p.2))) hfc_p
    have h2 : (∫ y : RN (n + 1), f y) = ∫ t : ℝ, ∫ z : RN n, f (e.symm (t, z)) := by
      have h := hmp.integral_comp e.symm.measurableEmbedding f
      rw [← h]
      exact integral_prod (fun p : ℝ × RN n => f (e.symm p)) hf_p
    rw [h1, h2]
    have hslice : ∀ s : ℝ, ∫ z : RN n, f (e.symm (s, c • z)) = c ^ (-(n : ℝ)) * ∫ z : RN n, f (e.symm (s, z)) := by
      intro s
      have hs_cont : Continuous (fun z : RN n => f (e.symm (s, z))) := hf_cont.comp (continuous_pi fun k => Fin.cases contC (fun j => continuous_apply j) k)
      have hs_cs : HasCompactSupport (fun z : RN n => f (e.symm (s, z))) := by
        obtain ⟨R0, hR0⟩ := hf_cs.isBounded.subset_closedBall (0 : RN (n + 1))
        refine hcsSub
          (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -(max R0 0)) (b := max R0 0)) fun z hz j _ => ?_
        rw [Function.mem_support] at hz
        have hmem := hR0 (subTs f hz)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hj : |z j| ≤ ‖e.symm (s, z)‖ := by
          have := norm_le_pi_norm (e.symm (s, z)) j.succ
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, rnabs] using this
        exact abs_le.mp (hj.trans (hmem.trans (le_max_left _ _)))
      exact ih hc hs_cont hs_cs
    simp_rw [hslice]
    rw [intCMul, Measure.integral_comp_mul_left (fun t => ∫ z : RN n, f (e.symm (t, z))) c, smul_eq_mul, abs_inv, abs_of_pos hc, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one, ← rpAdd hc]
    congr 1; push_cast; ring

private lemma mollifyKernel_exists (n : ℕ) :
    ∃ ρ : RN n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ unitBall n ∧ (∀ x : RN n, 0 ≤ ρ x) ∧ (∫ x : RN n, ρ x = 1) := by
  obtain ⟨ρ0, hcd, hcs, hts, hbd, hone, _⟩ := bCut (n := n) (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  rw [b1Eq] at hts
  have hρ0_int : Integrable ρ0 volume := hcd.continuous.integrable_of_hasCompactSupport hcs
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
  let Q : Set (RN n) := Set.univ.pi fun _ : Fin n => Set.Ioo (-δ) δ
  have hQ_sub : Q ⊆ ball n (1 / 2) := by
    intro x hx
    change eucNormSq x < (1 / 2 : ℝ) ^ 2
    have hle : eucNormSq x ≤ (n : ℝ) * δ ^ 2 := by
      calc
        eucNormSq x
          = ∑ i : Fin n, (x i) ^ 2 := rfl
        _ ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ => by
            have h1 := hx i trivial
            have habs : |x i| < δ := abs_lt.mpr h1
            have : |x i| ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [abnn (x i)]) habs.le
            rwa [sq_abs] at this
        _ = (n : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
    have hlt : (n : ℝ) * δ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      dsimp [δ]
      have hpos4 : (0 : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have heq : (n : ℝ) * (1 / (2 * ((n : ℝ) + 1))) ^ 2 = (n : ℝ) / (4 * ((n : ℝ) + 1) ^ 2) := by
        field_simp; ring
      rw [heq, div_lt_iff₀ hpos4]
      nlinarith
    exact lt_of_le_of_lt hle hlt
  have hpos : 0 < ∫ x : RN n, ρ0 x := by
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hQ_vol_pos : 0 < (volume Q).toReal := by
      have hvol : volume Q = ∏ _j : Fin n, ENNReal.ofReal (2 * δ) := by
        dsimp [Q]; rw [volume_box_pi]; congr 1; ext j; ring_nf
      rw [hvol, ENNReal.toReal_prod]
      refine Finset.prod_pos fun _ _ => ?_
      rw [ENNReal.toReal_ofReal (by dsimp [δ]; positivity)]
      dsimp [δ]; positivity
    have h1 : (volume Q).toReal ≤ ∫ x in Q, ρ0 x := by
      have hconst : (volume Q).toReal = ∫ _x in Q, (1 : ℝ) := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (by
        have hlt := volume_box_pi_lt_top (fun _ : Fin n => -δ) (fun _ : Fin n => δ)
        exact hlt.ne)) hρ0_int.integrableOn hQ_meas fun x hx => ?_
      rw [hone x (hQ_sub hx)]
    have h2 : (∫ x in Q, ρ0 x) ≤ ∫ x : RN n, ρ0 x := setIntegral_le_integral hρ0_int (aeAll _ fun x => (hbd x).1)
    linarith
  let c := (∫ x : RN n, ρ0 x)⁻¹
  refine ⟨fun x => c * ρ0 x, contDiff_const.mul hcd, hcs.mul_left, ?_, fun x => mnn (inv_nonneg.mpr hpos.le) (hbd x).1, by
      rw [intCMul]; exact inv_mul_cancel₀ hpos.ne'⟩
  exact (closure_minimal (fun x hx => subTs ρ0 fun h0 => Function.mem_support.mp hx (by simp [h0])) isClosed_closure).trans hts

private noncomputable def mollifyKernel (n : ℕ) : RN n → ℝ := (mollifyKernel_exists n).choose

private lemma mollifyKernel_spec (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel n) ∧ HasCompactSupport (mollifyKernel n) ∧
    tsupport (mollifyKernel n) ⊆ unitBall n ∧
    (∀ x : RN n, 0 ≤ mollifyKernel n x) ∧ (∫ x : RN n, mollifyKernel n x = 1) :=
  (mollifyKernel_exists n).choose_spec

private noncomputable def mollifyScaled {n : ℕ} (ε : ℝ) (y : RN n) : ℝ := ε ^ (-(n : ℝ)) * mollifyKernel n (ε⁻¹ • y)

private lemma mollifyScaled_props {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyScaled (n := n) ε) ∧
    HasCompactSupport (mollifyScaled (n := n) ε) ∧
    tsupport (mollifyScaled (n := n) ε) ⊆ ball n ε ∧
    (∀ y : RN n, 0 ≤ mollifyScaled (n := n) ε y) ∧
    (∫ y : RN n, mollifyScaled (n := n) ε y = 1) := by
  obtain ⟨hcd, hcs, hts, hnn, hint1⟩ := mollifyKernel_spec n
  have hcd_s : ContDiff ℝ (⊤ : ℕ∞) (mollifyScaled (n := n) ε) := contDiff_const.mul (hcd.comp (contDiff_id.const_smul ε⁻¹))
  have hts_s : tsupport (mollifyScaled (n := n) ε) ⊆ ball n ε := by
    have hpre : Function.support (mollifyScaled (n := n) ε) ⊆ (fun y : RN n => ε⁻¹ • y) ⁻¹' tsupport (mollifyKernel n) := by
      intro y hy
      rw [Function.mem_support] at hy
      exact subTs (mollifyKernel n) fun h0 => hy (by simp [mollifyScaled, h0])
    have hcl : IsClosed ((fun y : RN n => ε⁻¹ • y) ⁻¹' tsupport (mollifyKernel n)) := isClosed_closure.preimage (contId.const_smul ε⁻¹)
    refine (closure_minimal hpre hcl).trans fun y hy => ?_
    have hmem : ε⁻¹ • y ∈ unitBall n := hts hy
    rw [← b1Eq, memB zero_le_one, eN_smul, abs_of_pos (inv_pos.mpr hε)] at hmem
    rw [memB hε.le]
    have hmul := mul_lt_mul_of_pos_left hmem hε
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at hmul
  have hcs_s : HasCompactSupport (mollifyScaled (n := n) ε) := by
    have hcomp_b : IsCompact { y : RN n | eucNormSq y ≤ ε ^ 2 } := by
      have hcl : IsClosed { y : RN n | eucNormSq y ≤ ε ^ 2 } := isClosed_le eSqCd.continuous contC
      refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -ε) (b := ε)).of_isClosed_subset hcl fun y hy i _ => ?_
      have h1 : |y i| ≤ eucNorm y := abs_le_eN y i
      have h2 : eucNorm y ≤ ε := by
        have := Real.sqrt_le_sqrt hy; rwa [Real.sqrt_sq hε.le] at this
      exact abs_le.mp (h1.trans h2)
    exact hcsSub hcomp_b
      ((subTs _).trans (hts_s.trans fun y hy => le_of_lt (show eucNormSq y < ε ^ 2 from hy)))
  have hnn_s : ∀ y, 0 ≤ mollifyScaled (n := n) ε y := fun y =>
    mnn (rpn hε.le _) (hnn _)
  have hint_s : ∫ y : RN n, mollifyScaled (n := n) ε y = 1 := by
    dsimp [mollifyScaled]
    rw [intCMul, intCompSmul n (inv_pos.mpr hε) hcd.continuous hcs, hint1, mul_one, Real.inv_rpow hε.le, Real.rpow_neg hε.le, inv_inv, inv_mul_cancel₀ (Real.rpow_pos_of_pos hε (n : ℝ)).ne']
  exact ⟨hcd_s, hcs_s, hts_s, hnn_s, hint_s⟩

private noncomputable def mol {n : ℕ} (ε : ℝ) (f : RN n → ℝ) (x : RN n) : ℝ := ∫ z : RN n, f z * mollifyScaled ε (x - z)

private lemma conv_contDiff_nat {n : ℕ} {f : RN n → ℝ} (hf : Integrable f volume) :
    ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ψ : RN n → E), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ContDiff ℝ k (fun x : RN n => ∫ z : RN n, f z • ψ (x - z))
  | 0, E, _, _, _, ψ, hψ_cd, hψ_cs => by
    rw [Nat.cast_zero, contDiff_zero]
    obtain ⟨M0, hM0⟩ := hψ_cs.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    let M : ℝ := max M0 0
    have hM_bd : ∀ y : RN n, ‖ψ y‖ ≤ M := fun y => by
      by_cases hy : y ∈ tsupport ψ
      · exact (hM0 y hy).trans (le_max_left _ _)
      · have h0 : ψ y = 0 := by by_contra hne; exact hy (subTs ψ hne)
        rw [h0, norm_zero]; exact le_max_right _ _
    refine continuous_of_dominated (bound := fun z => ‖f z‖ * M)
      (fun x => hf.aestronglyMeasurable.smul (hψ_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
      (fun x => aeAll _ fun z => by
        rw [norm_smul]; exact mlml (hM_bd (x - z)) (nrmNn _))
      (hf.norm.mul_const M)
      (aeAll _ fun z => contC.smul (hψ_cd.continuous.comp (contId.sub contC)))
  | k + 1, E, _, _, _, ψ, hψ_cd, hψ_cs => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    have hψ'_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := by
      rw [contDiff_infty]; intro r
      exact (contDiff_infty.mp hψ_cd (r + 1)).fderiv_right le_rfl
    have hψ'_cs : HasCompactSupport (fderiv ℝ ψ) := by
      refine hcsSub hψ_cs fun y hy => ?_
      rw [Function.mem_support] at hy
      by_contra hnot
      have h0 : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ ψ y = 0 := by rw [h0.fderiv_eq]; exact fderiv_const_apply (0 : E)
      exact hy hfd
    obtain ⟨M0, hM0⟩ := hψ_cs.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    obtain ⟨M1, hM1⟩ := hψ'_cs.exists_bound_of_continuousOn hψ'_cd.continuous.continuousOn
    let M : ℝ := max M0 0
    let M' : ℝ := max M1 0
    have hM_bd : ∀ y : RN n, ‖ψ y‖ ≤ M := fun y => by
      by_cases hy : y ∈ tsupport ψ
      · exact (hM0 y hy).trans (le_max_left _ _)
      · have h0 : ψ y = 0 := by by_contra hne; exact hy (subTs ψ hne)
        rw [h0, norm_zero]; exact le_max_right _ _
    have hM'_bd : ∀ y : RN n, ‖fderiv ℝ ψ y‖ ≤ M' := fun y => by
      by_cases hy : y ∈ tsupport (fderiv ℝ ψ)
      · exact (hM1 y hy).trans (le_max_left _ _)
      · have h0 : fderiv ℝ ψ y = 0 := by by_contra hne; exact hy (subTs _ hne)
        rw [h0, norm_zero]; exact le_max_right _ _
    have hfd_at : ∀ x₀ : RN n, HasFDerivAt (fun x => ∫ z : RN n, f z • ψ (x - z))
        (∫ z : RN n, f z • fderiv ℝ ψ (x₀ - z)) x₀ := by
      intro x₀
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (F := fun x z => f z • ψ (x - z))
        (F' := fun x z => f z • fderiv ℝ ψ (x - z))
        (s := Set.univ)
        (bound := fun z => ‖f z‖ * M') Filter.univ_mem
        (Eventually.of_forall fun x => hf.aestronglyMeasurable.smul
          (hψ_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
        ((hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.smul
          (hψ_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
          (aeAll _ fun z => by
            change ‖f z • ψ (x₀ - z)‖ ≤ ‖f z‖ * M
            rw [norm_smul]; exact mlml (hM_bd _) (nrmNn _)))
        (hf.aestronglyMeasurable.smul
          (hψ'_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
        (aeAll _ fun z x _ => by
          change ‖f z • fderiv ℝ ψ (x - z)‖ ≤ ‖f z‖ * M'
          rw [norm_smul]; exact mlml (hM'_bd _) (nrmNn _))
        (hf.norm.mul_const M')
        (aeAll _ fun z x _ => by
          have hsub : HasFDerivAt (fun y : RN n => y - z) (ContinuousLinearMap.id ℝ (RN n)) x := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
          have hcomp : HasFDerivAt (fun y : RN n => ψ (y - z)) (fderiv ℝ ψ (x - z)) x := by
            have h1 := (hψ_cd.differentiable (by simp) (x - z)).hasFDerivAt.comp x hsub
            simpa [Function.comp_def, ContinuousLinearMap.comp_id] using h1
          exact hcomp.const_smul (f z))
    refine ⟨fun x => (hfd_at x).differentiableAt, by simp, ?_⟩
    have hfd_eq : fderiv ℝ (fun x : RN n => ∫ z : RN n, f z • ψ (x - z)) =
        fun x => ∫ z : RN n, f z • fderiv ℝ ψ (x - z) := funext fun x => (hfd_at x).fderiv
    rw [hfd_eq]
    exact conv_contDiff_nat hf k (fderiv ℝ ψ) hψ'_cd hψ'_cs

private lemma molCd {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : RN n → ℝ} (hf : Integrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mol ε f) := by
  obtain ⟨hcd, hcs, _, _, _⟩ := mollifyScaled_props (n := n) hε
  rw [contDiff_infty]
  intro k
  exact conv_contDiff_nat hf k (mollifyScaled ε) hcd hcs

private lemma molTs {n : ℕ} {r R ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hsum : r + ε ≤ R) {f : RN n → ℝ} (hf_out : ∀ x, x ∉ ball n r → f x = 0) :
    tsupport (mol ε f) ⊆ ball n R ∧ HasCompactSupport (mol ε f) := by
  obtain ⟨_, _, hts, _, _⟩ := mollifyScaled_props (n := n) hε
  let R' : ℝ := r + ε
  have hsupp_sub : Function.support (mol ε f) ⊆ { x : RN n | eucNormSq x ≤ R' ^ 2 } := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    change ¬ eucNormSq x ≤ R' ^ 2 at hnot
    push Not at hnot
    apply hx
    dsimp [mol]
    refine integral_eq_zero_of_ae (aeAll _ fun z => ?_)
    by_cases hz : z ∈ ball n r
    · have hxz : x - z ∉ ball n ε := by
        intro hmem
        have h1 : eucNorm z < r := (memB hr.le).mp hz
        have h2 : eucNorm (x - z) < ε := (memB hε.le).mp hmem
        have h3 : eucNorm x < r + ε := by
          have : x = (x - z) + z := by abel
          calc
            eucNorm x
              = eucNorm ((x - z) + z) := by rw [← this]
            _ ≤ eucNorm (x - z) + eucNorm z := eN_add _ _
            _ < ε + r := add_lt_add h2 h1
            _ = r + ε := add_comm _ _
        have hsq : eucNormSq x < R' ^ 2 := (memB (by positivity : 0 ≤ R')).mpr h3
        linarith
      have h0 : mollifyScaled ε (x - z) = 0 := by
        by_contra hne; exact hxz (hts (subTs _ hne))
      simp [h0]
    · simp [hf_out z hz]
  have hcl : IsClosed { x : RN n | eucNormSq x ≤ R' ^ 2 } := isClosed_le eSqCd.continuous contC
  have hcomp : IsCompact { x : RN n | eucNormSq x ≤ R' ^ 2 } := by
    refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -R') (b := R')).of_isClosed_subset hcl fun x hx i _ => ?_
    have h1 : |x i| ≤ eucNorm x := abs_le_eN x i
    have h2 : eucNorm x ≤ R' := by have := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_sq (by positivity)] at this
    exact abs_le.mp (h1.trans h2)
  refine ⟨?_, hcsSub hcomp hsupp_sub⟩
  obtain ⟨ε', hε'_pos, hε'_lt, hts'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ tsupport (mollifyScaled (n := n) ε) ⊆ ball n ε' := by
    obtain ⟨_, hcs_k, hts_k, _, _⟩ := mollifyKernel_spec n
    obtain ⟨t, ht0, ht1, hbt⟩ := compact_subset_ball hcs_k hts_k
    refine ⟨t * ε, mul_pos ht0 hε, by nlinarith, ?_⟩
    have hpre : Function.support (mollifyScaled (n := n) ε) ⊆ (fun y : RN n => ε⁻¹ • y) ⁻¹' tsupport (mollifyKernel n) :=
      fun y hy => subTs (mollifyKernel n) fun h0 => Function.mem_support.mp hy (by simp [mollifyScaled, h0])
    have hcl_pre : IsClosed ((fun y : RN n => ε⁻¹ • y) ⁻¹' tsupport (mollifyKernel n)) := isClosed_closure.preimage (contId.const_smul ε⁻¹)
    refine (closure_minimal hpre hcl_pre).trans fun y hy => ?_
    have hmem : ε⁻¹ • y ∈ ball n t := hbt hy
    rw [memB ht0.le, eN_smul, abs_of_pos (inv_pos.mpr hε)] at hmem
    rw [memB (mul_pos ht0 hε).le]
    have hmul := mul_lt_mul_of_pos_left hmem hε
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul
    linarith
  let R'' : ℝ := r + ε'
  have hsupp_sub' : Function.support (mol ε f) ⊆ { x : RN n | eucNormSq x ≤ R'' ^ 2 } := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    change ¬ eucNormSq x ≤ R'' ^ 2 at hnot
    push Not at hnot; apply hx
    dsimp [mol]
    refine integral_eq_zero_of_ae (aeAll _ fun z => ?_)
    by_cases hz : z ∈ ball n r
    · have hxz : x - z ∉ ball n ε' := by
        intro hmem
        have h1 : eucNorm z < r := (memB hr.le).mp hz
        have h2 : eucNorm (x - z) < ε' := (memB hε'_pos.le).mp hmem
        have h3 : eucNorm x < R'' := by
          have : x = (x - z) + z := by abel
          calc
            eucNorm x = eucNorm ((x - z) + z) := by rw [← this]
            _ ≤ eucNorm (x - z) + eucNorm z := eN_add _ _
            _ < ε' + r := add_lt_add h2 h1
            _ = R'' := add_comm _ _
        have hsq : eucNormSq x < R'' ^ 2 := (memB (by positivity : 0 ≤ R'')).mpr h3
        linarith
      have h0 : mollifyScaled ε (x - z) = 0 := by
        by_contra hne; exact hxz (hts' (subTs _ hne))
      simp [h0]
    · simp [hf_out z hz]
  have hcl' : IsClosed { x : RN n | eucNormSq x ≤ R'' ^ 2 } := isClosed_le eSqCd.continuous contC
  refine (closure_minimal hsupp_sub' hcl').trans fun x hx => ?_
  have hlt : R'' ^ 2 < R ^ 2 := sq_lt_sq' (by dsimp [R'']; linarith) (by dsimp [R'']; linarith)
  exact lt_of_le_of_lt hx hlt

private lemma mollify_fderiv_single_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : RN n → ℝ}
    (hf : Integrable f volume) (x : RN n) (i : Fin n) :
    fderiv ℝ (mol ε f) x (Pi.single i 1) =
    ∫ z : RN n, f z * fderiv ℝ (mollifyScaled ε) (x - z) (Pi.single i 1) := by
  obtain ⟨hcd, hcs, _, _, _⟩ := mollifyScaled_props (n := n) hε
  let ψ := mollifyScaled (n := n) ε
  have hψ'_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := by
    rw [contDiff_infty]; intro r
    exact (contDiff_infty.mp hcd (r + 1)).fderiv_right le_rfl
  have hψ'_cs : HasCompactSupport (fderiv ℝ ψ) := by
    refine hcsSub hcs fun y hy => ?_
    rw [Function.mem_support] at hy; by_contra hnot
    have h0 : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hy (by rw [h0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ))
  obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuousOn hcd.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hψ'_cs.exists_bound_of_continuousOn hψ'_cd.continuous.continuousOn
  let M := max M0 0
  let M' := max M1 0
  have hM_bd : ∀ y, ‖ψ y‖ ≤ M := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · exact (hM0 y hy).trans (le_max_left _ _)
    · have h0 : ψ y = 0 := by by_contra hne; exact hy (subTs ψ hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  have hM'_bd : ∀ y, ‖fderiv ℝ ψ y‖ ≤ M' := fun y => by
    by_cases hy : y ∈ tsupport (fderiv ℝ ψ)
    · exact (hM1 y hy).trans (le_max_left _ _)
    · have h0 : fderiv ℝ ψ y = 0 := by by_contra hne; exact hy (subTs _ hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  have hfd_at : HasFDerivAt (mol ε f) (∫ z : RN n, f z • fderiv ℝ ψ (x - z)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun y z => f z * ψ (y - z))
      (F' := fun y z => f z • fderiv ℝ ψ (y - z))
      (s := Set.univ)
      (bound := fun z => ‖f z‖ * M') Filter.univ_mem
      (Eventually.of_forall fun y => hf.aestronglyMeasurable.mul
        (hcd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
      ((hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul
        (hcd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
        (aeAll _ fun z => by
          change ‖f z * ψ (x - z)‖ ≤ ‖f z‖ * M
          rw [norm_mul]; exact mlml (hM_bd _) (nrmNn _)))
      (hf.aestronglyMeasurable.smul
        (hψ'_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
      (aeAll _ fun z y _ => by
        change ‖f z • fderiv ℝ ψ (y - z)‖ ≤ ‖f z‖ * M'
        rw [norm_smul]; exact mlml (hM'_bd _) (nrmNn _))
      (hf.norm.mul_const M')
      (aeAll _ fun z y _ => by
        have hsub : HasFDerivAt (fun w : RN n => w - z) (ContinuousLinearMap.id ℝ (RN n)) y := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const z
        have hcomp : HasFDerivAt (fun w : RN n => ψ (w - z)) (fderiv ℝ ψ (y - z)) y := by
          have h1 := (hcd.differentiable (by simp) (y - z)).hasFDerivAt.comp y hsub
          simpa [Function.comp_def, ContinuousLinearMap.comp_id] using h1
        exact hcomp.const_mul (f z))
  rw [hfd_at.fderiv]
  let ev : (RN n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hint_fd : Integrable (fun z : RN n => f z • fderiv ℝ ψ (x - z)) volume := (hf.norm.mul_const M').mono'
      (hf.aestronglyMeasurable.smul
        (hψ'_cd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
      (aeAll _ fun z => by rw [norm_smul]; exact mlml (hM'_bd _) (nrmNn _))
  simpa [ev, smul_eq_mul, ψ] using (ev.integral_comp_comm hint_fd).symm

private lemma mollify_fderiv_eq_on_ball {n : ℕ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hsum : r + ε ≤ 1)
    {u v : RN n → ℝ} {i : Fin n}
    (hu_int : IntegrableOn u (unitBall n) volume)
    (hwd : HasWeakPartialBall u v i) {x : RN n} (hx : x ∈ ball n r) :
    fderiv ℝ (mol ε ((unitBall n).indicator u)) x (Pi.single i 1) =
    mol ε ((unitBall n).indicator v) x := by
  have hu0_int : Integrable ((unitBall n).indicator u) volume := (integrable_indicator_iff (uBMeas n)).mpr hu_int
  rw [mollify_fderiv_single_eq hε hu0_int x i]
  obtain ⟨hcd, hcs, hts, _, _⟩ := mollifyScaled_props (n := n) hε
  let φ : RN n → ℝ := fun z => mollifyScaled ε (x - z)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_ts : tsupport φ ⊆ unitBall n := by
    have hpre : Function.support φ ⊆ (fun z : RN n => x - z) ⁻¹' tsupport (mollifyScaled ε) :=
      fun z hz => subTs _ hz
    have hcl : IsClosed ((fun z : RN n => x - z) ⁻¹' tsupport (mollifyScaled ε)) := isClosed_closure.preimage (contC.sub contId)
    refine (closure_minimal hpre hcl).trans fun z hz => ?_
    have h1 : eucNorm (x - z) < ε := (memB hε.le).mp (hts hz)
    have h2 : eucNorm x < r := (memB hr.le).mp hx
    rw [← b1Eq, memB zero_le_one]
    have hzeq : z = x - (x - z) := by abel
    calc
      eucNorm z = eucNorm (x - (x - z)) := by rw [← hzeq]
      _ ≤ eucNorm x + eucNorm (x - z) := eN_sub _ _
      _ < r + ε := add_lt_add h2 h1
      _ ≤ 1 := hsum
  have hφ_cs : HasCompactSupport φ := by
    have hcomp_b : IsCompact { z : RN n | eucNormSq z ≤ 1 } := by
      have hcl : IsClosed { z : RN n | eucNormSq z ≤ 1 } := isClosed_le eSqCd.continuous contC
      refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hcl fun z hz j _ => ?_
      have h1 : |z j| ≤ eucNorm z := abs_le_eN z j
      have h2 : eucNorm z ≤ 1 := by
        have h := Real.sqrt_le_sqrt (show eucNormSq z ≤ 1 from hz)
        simpa [eucNorm] using h
      exact abs_le.mp (h1.trans h2)
    exact hcsSub hcomp_b
      ((subTs _).trans (hφ_ts.trans fun z hz => le_of_lt (show eucNormSq z < 1 from hz)))
  have hfd_φ : ∀ z : RN n, fderiv ℝ φ z (Pi.single i 1) = - fderiv ℝ (mollifyScaled ε) (x - z) (Pi.single i 1) := by
    intro z
    have hsub : HasFDerivAt (fun w : RN n => x - w) (-ContinuousLinearMap.id ℝ (RN n)) z := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hc := (hcd.differentiable (by simp) (x - z)).hasFDerivAt.comp z hsub
    have hval := congrArg (fun L : RN n →L[ℝ] ℝ => L (Pi.single i 1)) hc.fderiv
    have hcomp : (mollifyScaled ε ∘ fun w : RN n => x - w) = φ := rfl
    rw [hcomp] at hval
    simpa [φ] using hval
  have hL : (∫ z : RN n, (unitBall n).indicator u z * fderiv ℝ (mollifyScaled ε) (x - z) (Pi.single i 1)) =
      - ∫ z in unitBall n, u z * fderiv ℝ φ z (Pi.single i 1) := by
    rw [← integral_neg, ← intInd (uBMeas n)]
    congr 1; ext z
    by_cases hz : z ∈ unitBall n
    · rw [indM hz, indM hz, hfd_φ z]; ring
    · simp [indNM hz]
  have hR : mol ε ((unitBall n).indicator v) x = ∫ z in unitBall n, v z * φ z := by
    dsimp [mol, φ]
    rw [← intInd (uBMeas n)]
    congr 1; ext z
    by_cases hz : z ∈ unitBall n <;> simp [hz]
  rw [hL, hR, ← hwd φ ⟨hφ_cd, hφ_cs, hφ_ts⟩]

private lemma mollify_fderiv_eq_of_support_ball {n : ℕ} {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε)
    {u v : RN n → ℝ} {i : Fin n}
    (hu_int : Integrable u volume)
    (hu_out : ∀ x, x ∉ ball n r → u x = 0)
    (hv_out : ∀ x, x ∉ ball n r → v x = 0)
    (hwd : HasWeakPartialBall u v i) (x : RN n) :
    fderiv ℝ (mol ε u) x (Pi.single i 1) = mol ε v x := by
  rw [mollify_fderiv_single_eq hε hu_int x i]
  obtain ⟨hcd, hcs, _, _, _⟩ := mollifyScaled_props (n := n) hε
  obtain ⟨η, hη_cd, hη_cs, hη_ts, _, hη_one, _⟩ := bCut (n := n) (r := (r + 1) / 2) (R := 1)
    (by linarith) (by linarith)
  rw [b1Eq] at hη_ts
  let ψ : RN n → ℝ := fun z => mollifyScaled ε (x - z)
  let φ : RN n → ℝ := fun z => η z * ψ z
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hη_cd.mul hψ_cd
  have hφ_cs : HasCompactSupport φ := hη_cs.mul_right
  have hφ_ts : tsupport φ ⊆ unitBall n := (closure_minimal (fun z hz => subTs η fun h0 => Function.mem_support.mp hz (by simp [φ, h0])) isClosed_closure).trans hη_ts
  have hfd_on_r : ∀ z ∈ ball n r, fderiv ℝ φ z (Pi.single i 1) = - fderiv ℝ (mollifyScaled ε) (x - z) (Pi.single i 1) := by
    intro z hz
    have hmem_mid : z ∈ ball n ((r + 1) / 2) := bMono hr.le (by linarith) hz
    have hev : φ =ᶠ[𝓝 z] ψ := by
      filter_upwards [(ball_isOpen ((r + 1) / 2)).mem_nhds hmem_mid] with w hw
      dsimp [φ]; rw [hη_one w hw, one_mul]
    rw [hev.fderiv_eq]
    have hsub : HasFDerivAt (fun w : RN n => x - w) (-ContinuousLinearMap.id ℝ (RN n)) z := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hc := (hcd.differentiable (by simp) (x - z)).hasFDerivAt.comp z hsub
    have hval := congrArg (fun L : RN n →L[ℝ] ℝ => L (Pi.single i 1)) hc.fderiv
    have hcomp : (mollifyScaled ε ∘ fun w : RN n => x - w) = ψ := rfl
    rw [hcomp] at hval
    simpa [ψ] using hval
  have hL : (∫ z : RN n, u z * fderiv ℝ (mollifyScaled ε) (x - z) (Pi.single i 1)) =
      - ∫ z in unitBall n, u z * fderiv ℝ φ z (Pi.single i 1) := by
    rw [← integral_neg, ← intInd (uBMeas n)]
    congr 1; ext z
    by_cases hz : z ∈ ball n r
    · have hz1 : z ∈ unitBall n := by rw [← b1Eq]; exact bMono hr.le hr1.le hz
      rw [indM hz1, hfd_on_r z hz]; ring
    · rw [hu_out z hz, zero_mul]
      by_cases hz1 : z ∈ unitBall n <;> simp [hz1, hu_out z hz]
  have hR : mol ε v x = ∫ z in unitBall n, v z * φ z := by
    dsimp [mol]
    rw [← intInd (uBMeas n)]
    congr 1; ext z
    by_cases hz : z ∈ ball n r
    · have hz1 : z ∈ unitBall n := by rw [← b1Eq]; exact bMono hr.le hr1.le hz
      have hmid : z ∈ ball n ((r + 1) / 2) := bMono hr.le (by linarith) hz
      rw [indM hz1]; dsimp [φ, ψ]; rw [hη_one z hmid, one_mul]
    · rw [hv_out z hz, zero_mul]
      by_cases hz1 : z ∈ unitBall n <;> simp [hz1, hv_out z hz]
  rw [hL, hR, ← hwd φ ⟨hφ_cd, hφ_cs, hφ_ts⟩]

private lemma exCcLp {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : RN n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : RN n → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ x : RN n, |f x - g x| ^ p) < ε ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_one⟩
  let fLp : Lp ℝ (ENNReal.ofReal p) volume := hf.toLp f
  have hdense := Lp.simpleFunc.dense (E := ℝ) (μ := (volume : Measure (RN n))) hp_ne_top
  obtain ⟨s, hs_mem, hs_dist⟩ := Metric.mem_closure_iff.mp (hdense fLp) (ε / 2) (by linarith)
  obtain ⟨S, hS_eq⟩ := hs_mem
  have hsf_coe : (s : RN n → ℝ) =ᵐ[volume] S := by
    have h1 : (s : RN n → ℝ) =ᵐ[volume] (AEEqFun.mk S S.aestronglyMeasurable : RN n →ₘ[volume] ℝ) := by
      change ((s : RN n →ₘ[volume] ℝ) : RN n → ℝ) =ᵐ[volume] _
      rw [← hS_eq]
    exact h1.trans (AEEqFun.coeFn_mk S S.aestronglyMeasurable)
  let idx : Finset ℝ := S.range.erase 0
  let M : ℕ := idx.card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have happrox_set : ∀ c ∈ idx, ∃ gc : RN n → ℝ, Continuous gc ∧ HasCompactSupport gc ∧ (∫ x : RN n, |c * (S ⁻¹' {c}).indicator (1 : RN n → ℝ) x - gc x| ^ p) < (ε / (2 * (M : ℝ))) ^ p := by
    intro c hc
    have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    let E : Set (RN n) := S ⁻¹' {c}
    have hE_meas : MeasurableSet E := S.measurableSet_preimage {c}
    have hE_fin : volume E < ⊤ := by
      have hsf_mem : MemLp (S : RN n → ℝ) (ENNReal.ofReal p) volume := (Lp.memLp s).ae_eq hsf_coe
      have hint := ((mlpIff hp_pos).mp hsf_mem).2
      have hle : volume E * ENNReal.ofReal (|c| ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|S x| ^ p) := by
        calc
          volume E * ENNReal.ofReal (|c| ^ p)
            = ∫⁻ _x in E, ENNReal.ofReal (|c| ^ p) := by rw [setLIntegral_const, mul_comm]
          _ = ∫⁻ x in E, ENNReal.ofReal (|S x| ^ p) := by
              refine setLIntegral_congr_fun hE_meas fun x hx => ?_
              have : S x = c := hx; rw [this]
          _ ≤ ∫⁻ x, ENNReal.ofReal (|S x| ^ p) := setLIntegral_le_lintegral _ _
      have hlt_tot : (∫⁻ x, ENNReal.ofReal (|S x| ^ p)) < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (aeAll _ fun _ => rpn (abnn _) _)]
        exact ENNReal.ofReal_lt_top
      have hcp_pos : 0 < ENNReal.ofReal (|c| ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) p)
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hcp_pos.ne'] at hle
      exact lt_irrefl ⊤ (lt_of_le_of_lt hle hlt_tot)
    let δ_vol : ℝ := (ε / (2 * (M : ℝ) * |c|)) ^ p / 2
    have hδ_pos : 0 < δ_vol := by
      have : 0 < |c| := abs_pos.mpr hc_ne
      dsimp [δ_vol]; positivity
    obtain ⟨K, hKE, hK_comp, hEK_lt⟩ := hE_meas.exists_isCompact_sdiff_lt hE_fin.ne (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    obtain ⟨U0, hEU0, hU0_open, hU0_fin, hU0E_lt⟩ := hE_meas.exists_isOpen_sdiff_lt hE_fin.ne (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    obtain ⟨R0, hR0⟩ := hK_comp.isBounded.subset_closedBall (0 : RN n)
    let R : ℝ := Real.sqrt n * max R0 1 + 1
    have hR_pos : 0 < R := by positivity
    let U : Set (RN n) := U0 ∩ ball n R
    have hU_open : IsOpen U := hU0_open.inter (ball_isOpen R)
    have hKU : K ⊆ U := fun x hx => by
      refine ⟨hEU0 (hKE hx), (memB hR_pos.le).mpr ?_⟩
      have h1 : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hx
      have h2 : eucNorm x ≤ Real.sqrt n * ‖x‖ := by
        have hsq : eucNormSq x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
          calc
            eucNormSq x = ∑ i : Fin n, (x i) ^ 2 := rfl
            _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                have hi := norm_le_pi_norm x i; rw [rnabs] at hi
                nlinarith [abnn (x i), sq_abs (x i)]
            _ = (n : ℝ) * ‖x‖ ^ 2 := by simp [nsmul_eq_mul]
        calc
          eucNorm x = Real.sqrt (eucNormSq x) := rfl
          _ ≤ Real.sqrt ((n : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt n * ‖x‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (nrmNn x)]
      have h3 : ‖x‖ ≤ max R0 1 := h1.trans (le_max_left _ _)
      have h4 : Real.sqrt n * ‖x‖ ≤ Real.sqrt n * max R0 1 := mlml h3 (Real.sqrt_nonneg n)
      dsimp [R]; linarith
    obtain ⟨u_cont, hu0, hu1, hu_bd⟩ := exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl
      hK_comp.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKU)
    let gc : RN n → ℝ := fun x => c * u_cont x
    have hgc_cont : Continuous gc := contC.mul u_cont.continuous
    have hgc_cs : HasCompactSupport gc := by
      have hsub : Function.support gc ⊆ { x : RN n | eucNormSq x ≤ R ^ 2 } := fun x hx => by
        rw [Function.mem_support] at hx
        have hxU : x ∈ U := by
          by_contra hnot
          have h0 : u_cont x = 0 := hu0 hnot
          exact hx (by simp [gc, h0])
        exact le_of_lt (show eucNormSq x < R ^ 2 from hxU.2)
      have hcl : IsClosed { x : RN n | eucNormSq x ≤ R ^ 2 } := isClosed_le eSqCd.continuous contC
      have hcomp : IsCompact { x : RN n | eucNormSq x ≤ R ^ 2 } := by
        refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset hcl fun x hx i _ => ?_
        have h1 : |x i| ≤ eucNorm x := abs_le_eN x i
        have h2 : eucNorm x ≤ R := by have := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_sq hR_pos.le] at this
        exact abs_le.mp (h1.trans h2)
      exact hcsSub hcomp hsub
    refine ⟨gc, hgc_cont, hgc_cs, ?_⟩
    let D : Set (RN n) := (U0 \ E) ∪ (E \ K)
    have hD_meas : MeasurableSet D := (hU0_open.measurableSet.diff hE_meas).union (hE_meas.diff hK_comp.measurableSet)
    have hD_lt : volume D < ENNReal.ofReal (2 * δ_vol) := by
      have hle : volume D ≤ volume (U0 \ E) + volume (E \ K) := measure_union_le _ _
      have hsum_lt : volume (U0 \ E) + volume (E \ K) < ENNReal.ofReal δ_vol + ENNReal.ofReal δ_vol := ENNReal.add_lt_add hU0E_lt hEK_lt
      rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, ← two_mul] at hsum_lt
      exact lt_of_le_of_lt hle hsum_lt
    have hpt : ∀ x : RN n, |c * E.indicator (1 : RN n → ℝ) x - gc x| ^ p ≤ D.indicator (fun _ => |c| ^ p) x := by
      intro x
      by_cases hxK : x ∈ K
      · have hxE : x ∈ E := hKE hxK
        have h1 : u_cont x = 1 := hu1 hxK
        simp [gc, indM hxE, h1, rp0 hp_pos.ne']
        exact Set.indicator_nonneg (fun _ _ => rpn (abnn _) _) x
      · by_cases hxU0 : x ∈ U0
        · have hxD : x ∈ D := by
            by_cases hxE : x ∈ E
            · exact Or.inr ⟨hxE, hxK⟩
            · exact Or.inl ⟨hxU0, hxE⟩
          rw [indM hxD]
          have hfac : c * E.indicator (1 : RN n → ℝ) x - gc x =
              c * (E.indicator (1 : RN n → ℝ) x - u_cont x) := by dsimp [gc]; ring
          rw [hfac, abs_mul, mulRp (abnn _) (abnn _)]
          have hdiff1 : |E.indicator (1 : RN n → ℝ) x - u_cont x| ≤ 1 := by
            have hb := hu_bd x
            by_cases hxE : x ∈ E
            · rw [indM hxE, Pi.one_apply, abs_le]; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
            · rw [indNM hxE, zero_sub, abs_neg, abOfNn hb.1]; exact hb.2
          have hpow1 : |E.indicator (1 : RN n → ℝ) x - u_cont x| ^ p ≤ 1 := by
            simpa using rple (abnn _) hdiff1 hp_pos.le
          exact mul_le_of_le_one_right (rpn (abnn _) _) hpow1
        · have hxU : x ∉ U := fun h => hxU0 h.1
          have hxE : x ∉ E := fun h => hxU0 (hEU0 h)
          have h0 : u_cont x = 0 := hu0 hxU
          simp [gc, indNM hxE, h0, rp0 hp_pos.ne']
          exact Set.indicator_nonneg (fun _ _ => rpn (abnn _) _) x
    have hD_fin : volume D < ⊤ := lt_trans hD_lt ENNReal.ofReal_lt_top
    have hint_D : Integrable (D.indicator fun _ : RN n => |c| ^ p) volume := integrable_indicator_iff hD_meas |>.mpr (integrableOn_const hD_fin.ne)
    have hint_lhs : Integrable (fun x => |c * E.indicator (1 : RN n → ℝ) x - gc x| ^ p) volume := by
      have hm_lhs : AEStronglyMeasurable (fun x => |c * E.indicator (1 : RN n → ℝ) x - gc x| ^ p) volume := (((measurable_const.mul (measurable_const.indicator hE_meas)).aestronglyMeasurable.sub
          hgc_cont.aestronglyMeasurable).abs).pow_const p
      refine hint_D.mono' hm_lhs (aeAll _ fun x => ?_)
      rw [rnn (rpn (abnn _) _)]
      exact hpt x
    have hle_int := intMono hint_lhs hint_D hpt
    rw [intInd hD_meas, setIntegral_const, Measure.real, smul_eq_mul] at hle_int
    have hvol_lt : (volume D).toReal < 2 * δ_vol := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hD_lt
      rwa [ENNReal.toReal_ofReal (by linarith)] at h
    have hcp_pos : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) p
    have hmul_lt : (volume D).toReal * |c| ^ p < (2 * δ_vol) * |c| ^ p := mul_lt_mul_of_pos_right hvol_lt hcp_pos
    have hrhs_eq : (2 * δ_vol) * |c| ^ p = (ε / (2 * (M : ℝ))) ^ p := by
      dsimp [δ_vol]
      have h2 : (2 * ((ε / (2 * (M : ℝ) * |c|)) ^ p / 2)) * |c| ^ p =
          (ε / (2 * (M : ℝ) * |c|)) ^ p * |c| ^ p := by ring
      rw [h2, ← mulRp (by positivity) (abnn c)]
      congr 1; field_simp [abs_ne_zero.mpr hc_ne]
    linarith
  choose gc hgc_cont hgc_cs hgc_err using fun c : {c // c ∈ idx} => happrox_set c.1 c.2
  let g : RN n → ℝ := fun x => ∑ c ∈ idx.attach, gc c x
  have hg_cont : Continuous g := contFsum _ fun c _ => hgc_cont c
  have hg_cs : HasCompactSupport g := by
    have h1 : g = ∑ c ∈ idx.attach, gc c := by ext x; simp [g]
    rw [h1]; exact HasCompactSupport.finset_sum fun c _ => hgc_cs c
  refine ⟨g, hg_cont, hg_cs, ?_⟩
  have hg_memLp : MemLp g (ENNReal.ofReal p) volume := hg_cont.memLp_of_hasCompactSupport hg_cs
  have hs_eq : ∀ x : RN n, S x = ∑ c ∈ idx.attach, c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x := by
    intro x
    by_cases hx0 : S x = 0
    · rw [hx0]; symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : x ∉ S ⁻¹' {c.1} := fun hmem => (Finset.mem_erase.mp c.2).1 (hx0 ▸ hmem.symm)
      simp [indNM hnot]
    · have hmem : S x ∈ idx := Finset.mem_erase.mpr ⟨hx0, S.mem_range_self x⟩
      symm
      rw [Finset.sum_eq_single ⟨S x, hmem⟩]
      · simp
      · intro c _ hne
        have hnot : x ∉ S ⁻¹' {c.1} := fun h => hne (Subtype.ext h.symm)
        simp [indNM hnot]
      · intro h; exact absurd (Finset.mem_attach idx ⟨S x, hmem⟩) h
  have hnorm_fg : eLpNorm (f - g) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
    have h1 : eLpNorm (f - (S : RN n → ℝ)) (ENNReal.ofReal p) volume < ENNReal.ofReal (ε / 2) := by
      have hdist : ‖fLp - s‖ < ε / 2 := by
        simpa [dist_eq_norm] using hs_dist
      have hcoe : (⇑(fLp - s) : RN n → ℝ) =ᵐ[volume] f - (S : RN n → ℝ) := by
        filter_upwards [Lp.coeFn_sub fLp s, hf.coeFn_toLp, hsf_coe] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; rfl
      rw [← eLpNorm_congr_ae hcoe]
      have hdef := Lp.norm_def (fLp - s)
      have hlt_top := (Lp.memLp (fLp - s)).eLpNorm_lt_top
      rw [← ENNReal.ofReal_toReal hlt_top.ne]
      exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (hdef ▸ hdist)
    have h2 : eLpNorm ((S : RN n → ℝ) - g) (ENNReal.ofReal p) volume ≤ ∑ c ∈ idx.attach, eLpNorm (fun x => c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x)
          (ENNReal.ofReal p) volume := by
      have heq : (S : RN n → ℝ) - g =
          ∑ c ∈ idx.attach, fun x => c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x := by
        ext x; simp only [Pi.sub_apply, Finset.sum_apply, g]; rw [hs_eq x, Finset.sum_sub_distrib]
      rw [heq]
      refine eLpNorm_sum_le (fun c _ => ?_) hp_one
      exact (measurable_const.mul (measurable_const.indicator (S.measurableSet_preimage {c.1}))).aestronglyMeasurable.sub
        (hgc_cont c).aestronglyMeasurable
    have h2_each : ∀ c ∈ idx.attach, eLpNorm (fun x => c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x)
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (ε / (2 * (M : ℝ))) := fun c _ => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, ENNReal.toReal_ofReal hp_pos.le]
      have hle_in : (∫⁻ x, ‖c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x‖ₑ ^ p) ≤ ENNReal.ofReal ((ε / (2 * (M : ℝ))) ^ p) := by
        have hm_c : AEStronglyMeasurable (fun x => c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x) volume := (measurable_const.mul (measurable_const.indicator (S.measurableSet_preimage {c.1}))).aestronglyMeasurable.sub
            (hgc_cont c).aestronglyMeasurable
        have hgc_m : MemLp (gc c) (ENNReal.ofReal p) volume := (hgc_cont c).memLp_of_hasCompactSupport (hgc_cs c)
        have hE_fin : volume (S ⁻¹' {c.1}) < ⊤ := by
          have hc_ne : c.1 ≠ 0 := (Finset.mem_erase.mp c.2).1
          have hsf_mem : MemLp (S : RN n → ℝ) (ENNReal.ofReal p) volume := (Lp.memLp s).ae_eq hsf_coe
          have hint := ((mlpIff hp_pos).mp hsf_mem).2
          have hle : volume (S ⁻¹' {c.1}) * ENNReal.ofReal (|c.1| ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|S x| ^ p) := by
            calc
              volume (S ⁻¹' {c.1}) * ENNReal.ofReal (|c.1| ^ p)
                = ∫⁻ _x in S ⁻¹' {c.1}, ENNReal.ofReal (|c.1| ^ p) := by rw [setLIntegral_const, mul_comm]
              _ = ∫⁻ x in S ⁻¹' {c.1}, ENNReal.ofReal (|S x| ^ p) := setLIntegral_congr_fun (S.measurableSet_preimage _) fun x hx => by
                    have : S x = c.1 := hx; rw [this]
              _ ≤ ∫⁻ x, ENNReal.ofReal (|S x| ^ p) := setLIntegral_le_lintegral _ _
          have hlt_tot : (∫⁻ x, ENNReal.ofReal (|S x| ^ p)) < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint (aeAll _ fun _ => rpn (abnn _) _)]
            exact ENNReal.ofReal_lt_top
          have hcp_pos : 0 < ENNReal.ofReal (|c.1| ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) p)
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_mul hcp_pos.ne'] at hle
          exact lt_irrefl ⊤ (lt_of_le_of_lt hle hlt_tot)
        have hind_m : MemLp (fun x => c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x) (ENNReal.ofReal p) volume := by
          have := memLp_indicator_const (ENNReal.ofReal p) (S.measurableSet_preimage {c.1}) c.1 (Or.inr hE_fin.ne)
          refine this.ae_eq (aeAll _ fun x => ?_)
          by_cases hx : x ∈ S ⁻¹' {c.1} <;> simp [hx]
        have hint_diff : Integrable (fun x => |c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x| ^ p) volume := ((mlpIff hp_pos).mp (hind_m.sub hgc_m)).2
        have heq_e : (fun x => ‖c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x‖ₑ ^ p) =
            fun x => ENNReal.ofReal (|c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x| ^ p) := by
          ext x
          rw [← ofReal_norm, rnabs, ENNReal.ofReal_rpow_of_nonneg (abnn _) hp_pos.le]
        rw [heq_e, ← ofReal_integral_eq_lintegral_ofReal hint_diff (aeAll _ fun _ => rpn (abnn _) _)]
        exact ofRLe (hgc_err c).le
      calc
        (∫⁻ x, ‖c.1 * (S ⁻¹' {c.1}).indicator (1 : RN n → ℝ) x - gc c x‖ₑ ^ p) ^ (1 / p)
          ≤ (ENNReal.ofReal ((ε / (2 * (M : ℝ))) ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hle_in (by positivity)
        _ = ENNReal.ofReal (ε / (2 * (M : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← rpMul (by positivity), mul_one_div_cancel hp_pos.ne', rp1]
    have h2_sum : eLpNorm ((S : RN n → ℝ) - g) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (ε / 2) := by
      calc
        eLpNorm ((S : RN n → ℝ) - g) (ENNReal.ofReal p) volume
          ≤ ∑ _c ∈ idx.attach, ENNReal.ofReal (ε / (2 * (M : ℝ))) := h2.trans (Finset.sum_le_sum h2_each)
        _ = ENNReal.ofReal ((idx.card : ℝ) * (ε / (2 * (M : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (ε / 2) := by
            refine ofRLe ?_
            have hleM : (idx.card : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
            have hmul : (idx.card : ℝ) * (ε / (2 * (M : ℝ))) ≤ (M : ℝ) * (ε / (2 * (M : ℝ))) := mlmr hleM (by positivity)
            have heq : (M : ℝ) * (ε / (2 * (M : ℝ))) = ε / 2 := by field_simp [hM_pos.ne']
            linarith
    have htri : eLpNorm (f - g) (ENNReal.ofReal p) volume ≤ eLpNorm (f - (S : RN n → ℝ)) (ENNReal.ofReal p) volume + eLpNorm ((S : RN n → ℝ) - g) (ENNReal.ofReal p) volume := by
      have heq : f - g = (f - (S : RN n → ℝ)) + ((S : RN n → ℝ) - g) := by ext x; simp
      rw [heq]
      exact eLpNorm_add_le (hf.aestronglyMeasurable.sub S.measurable.aestronglyMeasurable)
        (S.measurable.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable) hp_one
    have hsum_lt : eLpNorm (f - (S : RN n → ℝ)) (ENNReal.ofReal p) volume + eLpNorm ((S : RN n → ℝ) - g) (ENNReal.ofReal p) volume < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add_of_lt_of_le (lt_of_le_of_lt h2_sum ENNReal.ofReal_lt_top).ne h1 h2_sum
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum_lt
    exact lt_of_le_of_lt htri hsum_lt
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, ENNReal.toReal_ofReal hp_pos.le] at hnorm_fg
  have hint_fg : Integrable (fun x : RN n => |f x - g x| ^ p) volume := ((mlpIff hp_pos).mp (hf.sub hg_memLp)).2
  have heq_fg : (∫⁻ x, ‖(f - g) x‖ₑ ^ p) = ENNReal.ofReal (∫ x, |f x - g x| ^ p) := by
    have h1 : (fun x => ‖(f - g) x‖ₑ ^ p) = fun x => ENNReal.ofReal (|f x - g x| ^ p) := by
      ext x; rw [Pi.sub_apply, ← ofReal_norm, rnabs, ENNReal.ofReal_rpow_of_nonneg (abnn _) hp_pos.le]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_fg (aeAll _ fun _ => rpn (abnn _) _)]
  rw [heq_fg, ENNReal.ofReal_rpow_of_nonneg (intnn fun _ => rpn (abnn _) _) (by positivity)] at hnorm_fg
  have hlt_r := (ENNReal.ofReal_lt_ofReal_iff hε).mp hnorm_fg
  have hpow := Real.rpow_lt_rpow (rpn (intnn fun _ => rpn (abnn _) _) _) hlt_r hp_pos
  rwa [← rpMul (intnn fun _ => rpn (abnn _) _), one_div_mul_cancel hp_pos.ne', rp1] at hpow

private lemma lpTrLim {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : RN n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun y : RN n => ∫ x : RN n, |f (x - y) - f x| ^ p) (𝓝 0) (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let η : ℝ := (ε / (3 ^ p * 3)) ^ (1 / p)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨g, hg_cont, hg_cs, hg_err⟩ := exCcLp hp hf hη_pos
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨R0, hR0⟩ := hg_cs.isBounded.subset_closedBall (0 : RN n)
  let R : ℝ := max R0 1 + 2
  let B : Set (RN n) := Set.univ.pi fun _ : Fin n => Set.Ioo (-R) R
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_fin : volume B < ⊤ := volume_box_pi_lt_top _ _
  let volB : ℝ := (volume B).toReal + 1
  have hvolB_pos : 0 < volB := by dsimp [volB]; linarith [ENNReal.toReal_nonneg (a := volume B)]
  let δg : ℝ := (ε / (3 ^ p * 3 * volB)) ^ (1 / p)
  have hδg_pos : 0 < δg := by dsimp [δg]; positivity
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.uniformContinuous_iff.mp hg_uc δg hδg_pos
  refine ⟨min δ0 1, lt_min hδ0_pos zero_lt_one, fun y hy => ?_⟩
  rw [dist_zero_right] at hy
  have hy_δ0 : ‖y‖ < δ0 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abOfNn (intnn fun _ => rpn (abnn _) _)]
  have hpt : ∀ x : RN n, |f (x - y) - f x| ^ p ≤ 3 ^ p * |f (x - y) - g (x - y)| ^ p + 3 ^ p * |g (x - y) - g x| ^ p + 3 ^ p * |f x - g x| ^ p := by
    intro x
    have htri : |f (x - y) - f x| ≤ |f (x - y) - g (x - y)| + |g (x - y) - g x| + |f x - g x| := by
      have : f (x - y) - f x = (f (x - y) - g (x - y)) + (g (x - y) - g x) - (f x - g x) := by ring
      rw [this]
      have h1 := abs_sub ((f (x - y) - g (x - y)) + (g (x - y) - g x)) (f x - g x)
      have h2 := abs_add_le (f (x - y) - g (x - y)) (g (x - y) - g x)
      linarith
    have hmax : |f (x - y) - f x| ≤ 3 * max (max |f (x - y) - g (x - y)| |g (x - y) - g x|) |f x - g x| := by
      have h1 := le_max_left |f (x - y) - g (x - y)| |g (x - y) - g x|
      have h2 := le_max_right |f (x - y) - g (x - y)| |g (x - y) - g x|
      have h3 := le_max_left (max |f (x - y) - g (x - y)| |g (x - y) - g x|) |f x - g x|
      have h4 := le_max_right (max |f (x - y) - g (x - y)| |g (x - y) - g x|) |f x - g x|
      linarith
    have hpow := rple (abnn _) hmax hp_pos.le
    rw [mulRp (by norm_num) (le_trans (abnn _) (le_max_right _ _))] at hpow
    have hmax_p : (max (max |f (x - y) - g (x - y)| |g (x - y) - g x|) |f x - g x|) ^ p ≤
        |f (x - y) - g (x - y)| ^ p + |g (x - y) - g x| ^ p + |f x - g x| ^ p := by
      have hnn1 : 0 ≤ |f (x - y) - g (x - y)| ^ p := rpn (abnn _) _
      have hnn2 : 0 ≤ |g (x - y) - g x| ^ p := rpn (abnn _) _
      have hnn3 : 0 ≤ |f x - g x| ^ p := rpn (abnn _) _
      rcases max_choice (max |f (x - y) - g (x - y)| |g (x - y) - g x|) |f x - g x| with hA | hA
      · rw [hA]
        rcases max_choice |f (x - y) - g (x - y)| |g (x - y) - g x| with hB | hB
        · rw [hB]; linarith
        · rw [hB]; linarith
      · rw [hA]; linarith
    have := mlml hmax_p (rpn (by norm_num : (0 : ℝ) ≤ 3) p)
    linarith
  have hg_memLp : MemLp g (ENNReal.ofReal p) volume := hg_cont.memLp_of_hasCompactSupport hg_cs
  have hi_fg : Integrable (fun x => |f x - g x| ^ p) volume := ((mlpIff hp_pos).mp (hf.sub hg_memLp)).2
  have hi_fg_y : Integrable (fun x => |f (x - y) - g (x - y)| ^ p) volume := hi_fg.comp_sub_right y
  have hi_fy : MemLp (fun x => f (x - y)) (ENNReal.ofReal p) volume := (mlpIff hp_pos).mpr ⟨hf.aestronglyMeasurable.comp_sub_right y, (((mlpIff hp_pos).mp hf).2).comp_sub_right y⟩
  have hi_lhs : Integrable (fun x => |f (x - y) - f x| ^ p) volume := ((mlpIff hp_pos).mp (hi_fy.sub hf)).2
  have hi_gy : MemLp (fun x => g (x - y)) (ENNReal.ofReal p) volume := (mlpIff hp_pos).mpr ⟨(hg_cont.comp (contId.sub contC)).aestronglyMeasurable, (((mlpIff hp_pos).mp hg_memLp).2).comp_sub_right y⟩
  have hi_gdiff : Integrable (fun x => |g (x - y) - g x| ^ p) volume := ((mlpIff hp_pos).mp (hi_gy.sub hg_memLp)).2
  have hi_sum : Integrable (fun x => 3 ^ p * |f (x - y) - g (x - y)| ^ p + 3 ^ p * |g (x - y) - g x| ^ p + 3 ^ p * |f x - g x| ^ p) volume := ((hi_fg_y.const_mul (3 ^ p)).add (hi_gdiff.const_mul (3 ^ p))).add (hi_fg.const_mul (3 ^ p))
  have hle_int := intMono hi_lhs hi_sum hpt
  have hsplit_r : (∫ x : RN n, 3 ^ p * |f (x - y) - g (x - y)| ^ p + 3 ^ p * |g (x - y) - g x| ^ p + 3 ^ p * |f x - g x| ^ p) =
      3 ^ p * (∫ x : RN n, |f x - g x| ^ p) + 3 ^ p * (∫ x : RN n, |g (x - y) - g x| ^ p) + 3 ^ p * (∫ x : RN n, |f x - g x| ^ p) := by
    have hi12 : Integrable (fun x : RN n => 3 ^ p * |f (x - y) - g (x - y)| ^ p + 3 ^ p * |g (x - y) - g x| ^ p) volume := (hi_fg_y.const_mul (3 ^ p)).add (hi_gdiff.const_mul (3 ^ p))
    rw [intAdd hi12 (hi_fg.const_mul (3 ^ p)), intAdd (hi_fg_y.const_mul (3 ^ p)) (hi_gdiff.const_mul (3 ^ p)), intCMul, intCMul, intCMul, integral_sub_right_eq_self (fun x => |f x - g x| ^ p) y]
  rw [hsplit_r] at hle_int
  have hg_diff_lt : ∫ x : RN n, |g (x - y) - g x| ^ p ≤ (volume B).toReal * δg ^ p := by
    have hpt_g : ∀ x : RN n, |g (x - y) - g x| ^ p ≤ B.indicator (fun _ => δg ^ p) x := by
      intro x
      by_cases hxB : x ∈ B
      · rw [indM hxB]
        have hd : dist (x - y) x < δ0 := by simpa [dist_eq_norm] using hy_δ0
        have hg_lt : |g (x - y) - g x| < δg := by simpa [Real.dist_eq] using hδ0 hd
        exact rple (abnn _) hg_lt.le hp_pos.le
      · rw [indNM hxB]
        have hgt : R ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          apply hxB; intro j _
          have hj : |x j| ≤ ‖x‖ := rnabs (x j) ▸ norm_le_pi_norm x j
          exact abs_lt.mp (lt_of_le_of_lt hj hlt)
        have hx_not : x ∉ tsupport g := fun hm => by
          have := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right] at this
          have : R0 ≤ max R0 1 := le_max_left _ _; dsimp [R] at hgt; linarith
        have hxy_not : x - y ∉ tsupport g := fun hm => by
          have := hR0 hm; rw [Metric.mem_closedBall, dist_zero_right] at this
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            have : x = (x - y) + y := by abel
            calc ‖x‖ = ‖(x - y) + y‖ := by rw [← this]
              _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          have : R0 ≤ max R0 1 := le_max_left _ _; dsimp [R] at hgt; linarith
        have h1 : g x = 0 := by by_contra hne; exact hx_not (subTs g hne)
        have h2 : g (x - y) = 0 := by by_contra hne; exact hxy_not (subTs g hne)
        rw [h1, h2, sub_self, abs_zero, rp0 hp_pos.ne']
    have hint_B : Integrable (B.indicator fun _ : RN n => δg ^ p) volume := (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin.ne)
    have := intMono hi_gdiff hint_B hpt_g
    rwa [intInd hB_meas, setIntegral_const, Measure.real, smul_eq_mul] at this
  have hηp : η ^ p = ε / (3 ^ p * 3) := by
    dsimp [η]; rw [← rpMul (by positivity), one_div_mul_cancel hp_pos.ne', rp1]
  have hδgp : δg ^ p = ε / (3 ^ p * 3 * volB) := by
    dsimp [δg]; rw [← rpMul (by positivity), one_div_mul_cancel hp_pos.ne', rp1]
  have h3p_pos : (0 : ℝ) < 3 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hterm1 : 3 ^ p * ∫ x : RN n, |f x - g x| ^ p < ε / 3 := by
    have := mul_lt_mul_of_pos_left hg_err h3p_pos
    rw [hηp] at this
    have heq : 3 ^ p * (ε / (3 ^ p * 3)) = ε / 3 := by field_simp [h3p_pos.ne']
    linarith
  have hterm2 : 3 ^ p * ∫ x : RN n, |g (x - y) - g x| ^ p < ε / 3 := by
    have hlt_vol : (volume B).toReal < volB := by dsimp [volB]; linarith
    have h1 : (volume B).toReal * δg ^ p < volB * δg ^ p := mul_lt_mul_of_pos_right hlt_vol (Real.rpow_pos_of_pos hδg_pos p)
    have h2 : 3 ^ p * ((volume B).toReal * δg ^ p) < 3 ^ p * (volB * δg ^ p) := mul_lt_mul_of_pos_left h1 h3p_pos
    rw [hδgp] at h2
    have heq : 3 ^ p * (volB * (ε / (3 ^ p * 3 * volB))) = ε / 3 := by
      field_simp [h3p_pos.ne', hvolB_pos.ne']
    have h3 := mlml hg_diff_lt h3p_pos.le
    rw [hδgp] at h3
    linarith
  linarith

private lemma molLim {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : RN n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun ε : ℝ => ∫ x : RN n, |mol ε f x - f x| ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have htr := Metric.tendsto_nhds_nhds.mp (lpTrLim hp hf)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := htr (η / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  obtain ⟨hcd, hcs, hts, hnn, hint1⟩ := mollifyScaled_props (n := n) hε_pos
  have hw_int : Integrable (mollifyScaled (n := n) ε) volume := hcd.continuous.integrable_of_hasCompactSupport hcs
  have hprod_int : Integrable (fun z : RN n × RN n => |f (z.1 - z.2) - f z.1| ^ p * mollifyScaled ε z.2)
      (volume.prod volume) := by
    have hm_f : AEStronglyMeasurable (fun z : RN n × RN n => |f (z.1 - z.2) - f z.1| ^ p * mollifyScaled ε z.2)
        (volume.prod volume) := by
      have hsub_mp : MeasurePreserving (fun z : RN n × RN n => (z.1 - z.2, z.2))
          (volume.prod volume) (volume.prod volume) :=
        MeasureTheory.measurePreserving_sub_prod volume volume
      have hm1 : AEStronglyMeasurable (fun z : RN n × RN n => f (z.1 - z.2)) (volume.prod volume) := (hf.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving hsub_mp.quasiMeasurePreserving
      have hm2 : AEStronglyMeasurable (fun z : RN n × RN n => f z.1) (volume.prod volume) := hf.aestronglyMeasurable.comp_fst
      exact ((hm1.sub hm2).abs.pow_const p).mul (hcd.continuous.comp continuous_snd).aestronglyMeasurable
    rw [integrable_prod_iff' hm_f]
    refine ⟨aeAll _ fun y => ?_, ?_⟩
    · have hi_fy : MemLp (fun x => f (x - y)) (ENNReal.ofReal p) volume := (mlpIff hp_pos).mpr ⟨hf.aestronglyMeasurable.comp_sub_right y, (((mlpIff hp_pos).mp hf).2).comp_sub_right y⟩
      have hsub := ((mlpIff hp_pos).mp (hi_fy.sub hf)).2
      exact hsub.mul_const (mollifyScaled ε y)
    · have hbd : ∀ y : RN n, ‖∫ x : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y‖ ≤ (2 ^ p * 2 * ∫ x : RN n, |f x| ^ p) * mollifyScaled ε y := fun y => by
        rw [integral_mul_const, rnn (mnn (intnn fun _ => rpn (abnn _) _) (hnn y))]
        refine mlmr ?_ (hnn y)
        have hf_int := ((mlpIff hp_pos).mp hf).2
        have hpt : ∀ x, |f (x - y) - f x| ^ p ≤ 2 ^ p * |f (x - y)| ^ p + 2 ^ p * |f x| ^ p := fun x => by
          have h1 : |f (x - y) - f x| ≤ 2 * max |f (x - y)| |f x| := by
            have := abs_sub (f (x - y)) (f x)
            linarith [le_max_left |f (x - y)| |f x|, le_max_right |f (x - y)| |f x|]
          have h2 := rple (abnn _) h1 hp_pos.le
          rw [mulRp (by norm_num) (le_trans (abnn _) (le_max_right _ _))] at h2
          rcases max_choice |f (x - y)| |f x| with hA | hA
          · rw [hA] at h2; nlinarith [rpn (abnn (f x)) p, rpn (by norm_num : (0 : ℝ) ≤ 2) p]
          · rw [hA] at h2; nlinarith [rpn (abnn (f (x - y))) p, rpn (by norm_num : (0 : ℝ) ≤ 2) p]
        have hi_fy : MemLp (fun x => f (x - y)) (ENNReal.ofReal p) volume := (mlpIff hp_pos).mpr ⟨hf.aestronglyMeasurable.comp_sub_right y, hf_int.comp_sub_right y⟩
        have hsub : Integrable (fun x => |f (x - y) - f x| ^ p) volume := ((mlpIff hp_pos).mp (hi_fy.sub hf)).2
        have hsum_i : Integrable (fun x => 2 ^ p * |f (x - y)| ^ p + 2 ^ p * |f x| ^ p) volume := (hf_int.comp_sub_right y |>.const_mul (2 ^ p)).add (hf_int.const_mul (2 ^ p))
        have hle := intMono hsub hsum_i hpt
        have hsplit_r : (∫ x : RN n, 2 ^ p * |f (x - y)| ^ p + 2 ^ p * |f x| ^ p) =
            2 ^ p * (∫ x : RN n, |f x| ^ p) + 2 ^ p * (∫ x : RN n, |f x| ^ p) := by
          rw [intAdd (hf_int.comp_sub_right y |>.const_mul (2 ^ p)) (hf_int.const_mul (2 ^ p)), intCMul, intCMul, integral_sub_right_eq_self (fun x => |f x| ^ p) y]
        rw [hsplit_r] at hle
        linarith
      refine (hw_int.const_mul (2 ^ p * 2 * ∫ x : RN n, |f x| ^ p)).mono' ?_ (aeAll _ fun y => ?_)
      · exact hm_f.norm.prod_swap.integral_prod_right'
      · have h1 : ∫ x : RN n, ‖|f (x - y) - f x| ^ p * mollifyScaled ε y‖ =
            ∫ x : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y := by
          congr 1; ext x; exact rnn (mnn (rpn (abnn _) _) (hnn y))
        change ‖∫ x : RN n, ‖|f (x - y) - f x| ^ p * mollifyScaled ε y‖‖ ≤ _
        rw [h1]
        exact hbd y
  have hpt_ae : ∀ᵐ x ∂volume, |mol ε f x - f x| ^ p ≤ ∫ y : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y := by
    filter_upwards [hprod_int.prod_right_ae] with x hx_int
    have hdiff_eq : mol ε f x - f x = ∫ y : RN n, (f (x - y) - f x) * mollifyScaled ε y := by
      dsimp [mol]
      rw [← integral_sub_left_eq_self (fun y => f y * mollifyScaled ε (x - y)) volume x]
      have hsub_eq : (fun y : RN n => f (x - y) * mollifyScaled ε (x - (x - y))) =
          fun y => f (x - y) * mollifyScaled ε y := by ext y; simp
      rw [hsub_eq]
      have hfx : f x = ∫ y : RN n, f x * mollifyScaled ε y := by
        rw [intCMul, hint1, mul_one]
      have hi1 : Integrable (fun y => f (x - y) * mollifyScaled ε y) volume := by
        have hm1 : AEStronglyMeasurable (fun y => (f (x - y) - f x) * mollifyScaled ε y) volume := by
          have : AEStronglyMeasurable (fun y => f (x - y)) volume := hf.aestronglyMeasurable.comp_sub_left x
          exact (this.sub aesmC).mul hcd.continuous.aestronglyMeasurable
        have hi_diff : Integrable (fun y => (f (x - y) - f x) * mollifyScaled ε y) volume := by
          refine (hw_int.add hx_int).mono' hm1 (aeAll _ fun y => ?_)
          rw [rnabs, abs_mul, abOfNn (hnn y)]
          have h1 : |f (x - y) - f x| ≤ 1 + |f (x - y) - f x| ^ p := by
            by_cases hle1 : |f (x - y) - f x| ≤ 1
            · linarith [rpn (abnn (f (x - y) - f x)) p]
            · push Not at hle1
              have : |f (x - y) - f x| ^ (1 : ℝ) ≤ |f (x - y) - f x| ^ p := Real.rpow_le_rpow_of_exponent_le hle1.le hp
              rw [rp1] at this; linarith
          change |f (x - y) - f x| * mollifyScaled ε y ≤ mollifyScaled ε y + |f (x - y) - f x| ^ p * mollifyScaled ε y
          nlinarith [hnn y]
        have heq : (fun y => f (x - y) * mollifyScaled ε y) =
            fun y => (f (x - y) - f x) * mollifyScaled ε y + f x * mollifyScaled ε y := by
          ext y; ring
        rw [heq]; exact hi_diff.add (hw_int.const_mul (f x))
      conv_lhs => rw [hfx]
      rw [← intSub hi1 (hw_int.const_mul (f x))]
      congr 1; ext y; ring
    rw [hdiff_eq]
    exact rpowWtIntLe hp
      ((hf.aestronglyMeasurable.comp_sub_left x).sub aesmC)
      hcd.continuous.aestronglyMeasurable hnn hw_int hint1 hx_int
  have hle_tot : (∫ x : RN n, |mol ε f x - f x| ^ p) ≤ ∫ y : RN n, (∫ x : RN n, |f (x - y) - f x| ^ p) * mollifyScaled ε y := by
    have hint_rhs : Integrable (fun x => ∫ y : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y) volume := hprod_int.integral_prod_left
    have hm_lhs : AEStronglyMeasurable (fun x => |mol ε f x - f x| ^ p) volume := by
      have hm_mol : AEStronglyMeasurable (mol ε f) volume := by
        have heq : mol ε f = fun x => ∫ y : RN n, f (x - y) * mollifyScaled ε y := by
          ext x; dsimp [mol]
          rw [← integral_sub_left_eq_self (fun y => f y * mollifyScaled ε (x - y)) volume x]
          congr 1; ext y; simp
        rw [heq]
        have hm_p : AEStronglyMeasurable (fun z : RN n × RN n => f (z.1 - z.2) * mollifyScaled ε z.2)
            (volume.prod volume) := by
          have hsub_mp := MeasureTheory.measurePreserving_sub_prod (μ := (volume : Measure (RN n))) (ν := volume)
          exact ((hf.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving hsub_mp.quasiMeasurePreserving).mul
            (hcd.continuous.comp continuous_snd).aestronglyMeasurable
        exact hm_p.integral_prod_right'
      exact ((hm_mol.sub hf.aestronglyMeasurable).abs).pow_const p
    have hint_lhs : Integrable (fun x => |mol ε f x - f x| ^ p) volume := hint_rhs.mono' hm_lhs (hpt_ae.mono fun x hx => by
        rw [rnn (rpn (abnn _) _)]; exact hx)
    calc
      ∫ x : RN n, |mol ε f x - f x| ^ p
        ≤ ∫ x : RN n, ∫ y : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y := integral_mono_ae hint_lhs hint_rhs hpt_ae
      _ = ∫ y : RN n, ∫ x : RN n, |f (x - y) - f x| ^ p * mollifyScaled ε y := integral_integral_swap hprod_int
      _ = ∫ y : RN n, (∫ x : RN n, |f (x - y) - f x| ^ p) * mollifyScaled ε y := by
          congr 1; ext y; exact integral_mul_const _ _
  have hle_half : (∫ y : RN n, (∫ x : RN n, |f (x - y) - f x| ^ p) * mollifyScaled ε y) ≤ η / 2 := by
    have hpt_y : ∀ y : RN n, (∫ x : RN n, |f (x - y) - f x| ^ p) * mollifyScaled ε y ≤ (η / 2) * mollifyScaled ε y := fun y => by
      by_cases hy : y ∈ ball n ε
      · have hnorm : ‖y‖ < δ := lt_trans ((norm_le_eucNorm y).trans_lt ((memB hε_pos.le).mp hy)) hε_lt
        have hlt := hδ (by simpa [dist_zero_right] using hnorm)
        rw [Real.dist_eq, sub_zero, abOfNn (intnn fun _ => rpn (abnn _) _)] at hlt
        exact mlmr hlt.le (hnn y)
      · have h0 : mollifyScaled ε y = 0 := by by_contra hne; exact hy (hts (subTs _ hne))
        simp [h0]
    have hint_y : Integrable (fun y : RN n => (∫ x : RN n, |f (x - y) - f x| ^ p) * mollifyScaled ε y) volume := by
      have h1 := hprod_int.integral_prod_right
      refine h1.congr (aeAll _ fun y => integral_mul_const (mollifyScaled ε y) _)
    have hle := intMono hint_y (hw_int.const_mul (η / 2)) hpt_y
    rwa [intCMul, hint1, mul_one] at hle
  rw [Real.dist_eq, sub_zero, abOfNn (intnn fun _ => rpn (abnn _) _)]
  linarith

private lemma exSubAeLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f_seq : ℕ → α → ℝ} {f : α → ℝ}
    (hm_seq : ∀ k, AEStronglyMeasurable (f_seq k) μ) (hm_f : AEStronglyMeasurable f μ)
    (hint : ∀ k, Integrable (fun x => |f_seq k x - f x| ^ p) μ)
    (hlim : Tendsto (fun k => ∫ x, |f_seq k x - f x| ^ p ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f_seq (φ k) x) atTop (𝓝 (f x)) := by
  have hp_pos : 0 < p := by linarith
  have hex : ∀ k : ℕ, ∃ M : ℕ, ∀ j ≥ M, ∫ x, |f_seq j x - f x| ^ p ∂μ < (2⁻¹ : ℝ) ^ k := fun k => by
    have h := (Metric.tendsto_atTop.mp hlim) ((2⁻¹ : ℝ) ^ k) (by positivity)
    obtain ⟨M, hM⟩ := h
    refine ⟨M, fun j hj => ?_⟩
    have hj' := hM j hj
    rwa [Real.dist_eq, sub_zero, abOfNn (intnn fun _ => rpn (abnn _) _)] at hj'
  choose M hM using hex
  let φ : ℕ → ℕ := Nat.rec (M 0) (fun k prev => max (prev + 1) (M (k + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change φ k < max (φ k + 1) (M (k + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_bd : ∀ k : ℕ, ∫ x, |f_seq (φ k) x - f x| ^ p ∂μ < (2⁻¹ : ℝ) ^ k := fun k => by
    cases k with
    | zero => exact hM 0 (M 0) le_rfl
    | succ j => exact hM (j + 1) _ (le_max_right _ _)
  refine ⟨φ, hφ_mono, ?_⟩
  let g : ℕ → α → ENNReal := fun k x => ENNReal.ofReal (|f_seq (φ k) x - f x| ^ p)
  have hg_meas : ∀ k, AEMeasurable (g k) μ := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((hm_seq (φ k)).sub hm_f).abs.pow_const p).aemeasurable
  have hg_int : ∀ k, ∫⁻ x, g k x ∂μ = ENNReal.ofReal (∫ x, |f_seq (φ k) x - f x| ^ p ∂μ) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hint (φ k)) (aeAll _ fun _ => rpn (abnn _) _)).symm
  have hsum_lt : (∫⁻ x, ∑' k, g k x ∂μ) < ⊤ := by
    rw [lintegral_tsum hg_meas]
    simp_rw [hg_int]
    have hle : (∑' k : ℕ, ENNReal.ofReal (∫ x, |f_seq (φ k) x - f x| ^ p ∂μ)) ≤ ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := ENNReal.tsum_le_tsum fun k => ofRLe (hφ_bd k).le
    refine lt_of_le_of_lt hle ?_
    have hgeom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, (∑' k, g k x) < ⊤ := ae_lt_top' (AEMeasurable.tsum hg_meas) hsum_lt.ne
  filter_upwards [hae_fin] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_r : Summable (fun k : ℕ => |f_seq (φ k) x - f x| ^ p) := by
    refine summable_of_sum_le (c := (∑' k, g k x).toReal)
      (fun _ => rpn (abnn _) _) fun s => ?_
    have hle_e : ENNReal.ofReal (∑ k ∈ s, |f_seq (φ k) x - f x| ^ p) ≤ ∑' k, g k x := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => rpn (abnn _) _]
      exact ENNReal.sum_le_tsum s
    have htr := ENNReal.toReal_mono hx.ne hle_e
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => rpn (abnn _) _)] at htr
  have h0 : Tendsto (fun k => |f_seq (φ k) x - f x| ^ p) atTop (𝓝 0) := hsum_r.tendsto_atTop_zero
  have hrp : Tendsto (fun k => (|f_seq (φ k) x - f x| ^ p) ^ (1 / p)) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp h0
  rw [rp0 (by positivity)] at hrp
  refine hrp.congr fun k => ?_
  rw [rnabs, ← rpMul (abnn _), mul_one_div_cancel hp_pos.ne', rp1]

private noncomputable def fF {n : ℕ} (m : ℝ) (p : RN n) (i : Fin n) : ℝ := (1 + eucNormSq p) ^ (m / 2 - 1) * p i

private lemma fFAbsLe {n : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (p : RN n) (i : Fin n) :
    |fF m p i| ≤ (1 + eucNormSq p) ^ ((m - 1) / 2) := by
  dsimp [fF]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [eSq_nn p]) _)]
  have habs : |p i| ≤ (1 + eucNormSq p) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (abs_le_eN p i).trans (Real.sqrt_le_sqrt (by linarith))
  calc
    (1 + eucNormSq p) ^ (m / 2 - 1) * |p i|
      ≤ (1 + eucNormSq p) ^ (m / 2 - 1) * (1 + eucNormSq p) ^ ((1 : ℝ) / 2) := mlml habs (rpn (by linarith [eSq_nn p]) _)
    _ = (1 + eucNormSq p) ^ ((m - 1) / 2) := by
        rw [← rpAdd (by linarith [eSq_nn p] : 0 < 1 + eucNormSq p)]; congr 1; ring

private lemma eSqRpowLe {n : ℕ} {m : ℝ} (hm : 0 < m) (v : RN n) :
    (1 + eucNormSq v) ^ (m / 2) ≤ ((n : ℝ) + 1) ^ (m / 2) * (1 + ∑ i : Fin n, |v i| ^ m) := by
  have h1 : 1 + eucNormSq v ≤ ((n : ℝ) + 1) * max 1 (‖v‖ ^ 2) := by
    have hsum : eucNormSq v ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      calc
        eucNormSq v = ∑ i : Fin n, (v i) ^ 2 := rfl
        _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi := norm_le_pi_norm v i; rw [rnabs] at hi
            nlinarith [abnn (v i), sq_abs (v i)]
        _ = (n : ℝ) * ‖v‖ ^ 2 := by simp [nsmul_eq_mul]
    have hmax1 : (1 : ℝ) ≤ max 1 (‖v‖ ^ 2) := le_max_left _ _
    have hmax2 : ‖v‖ ^ 2 ≤ max 1 (‖v‖ ^ 2) := le_max_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (1 + eucNormSq v) ^ (m / 2) ≤ ((n : ℝ) + 1) ^ (m / 2) * (max 1 (‖v‖ ^ 2)) ^ (m / 2) := by
    calc
      (1 + eucNormSq v) ^ (m / 2)
        ≤ (((n : ℝ) + 1) * max 1 (‖v‖ ^ 2)) ^ (m / 2) := rple (by linarith [eSq_nn v]) h1 (by positivity)
      _ = ((n : ℝ) + 1) ^ (m / 2) * (max 1 (‖v‖ ^ 2)) ^ (m / 2) := mulRp (by positivity) (le_trans zero_le_one (le_max_left _ _))
  have h3 : (max 1 (‖v‖ ^ 2)) ^ (m / 2) ≤ 1 + ∑ i : Fin n, |v i| ^ m := by
    rcases max_choice (1 : ℝ) (‖v‖ ^ 2) with hA | hA
    · rw [hA, Real.one_rpow]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => rpn (abnn (v i)) m]
    · rw [hA, ← rpNat ‖v‖ 2, ← rpMul (nrmNn v)]
      have hexp : ((2 : ℕ) : ℝ) * (m / 2) = m := by push_cast; ring
      rw [hexp]
      by_cases hn : n = 0
      · subst hn
        have hv0 : v = 0 := funext fun i => Fin.elim0 i
        rw [hv0, norm_zero, rp0 hm.ne']; simp
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ‖v‖ = |v i₀| := by
          have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n)) (fun i => ‖v i‖₊)
          refine ⟨i₀, ?_⟩
          rw [Pi.norm_def]
          have hsup : Finset.univ.sup (fun i => ‖v i‖₊) = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖₊) := (Finset.sup'_eq_sup Finset.univ_nonempty _).symm
          rw [hsup, hi₀, coe_nnnorm, rnabs]
        rw [hi₀]
        have hle_sum : |v i₀| ^ m ≤ ∑ i : Fin n, |v i| ^ m := Finset.single_le_sum (f := fun i => |v i| ^ m) (fun _ _ => rpn (abnn _) _) (Finset.mem_univ i₀)
        linarith
  exact h2.trans (mlml h3 (rpn (by positivity) _))

private lemma wSolTest {n : ℕ} {m r : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr : 0 < r) (hr1 : r < 1)
    {u : RN n → ℝ} {g : Fin n → RN n → ℝ} (hsol : IsWeakSol n m u g)
    {φ : RN n → ℝ} {dφ : Fin n → RN n → ℝ}
    (hφ_mem : MemLp φ (ENNReal.ofReal m) volume)
    (hdφ_mem : ∀ i : Fin n, MemLp (dφ i) (ENNReal.ofReal m) volume)
    (hφ_out : ∀ x, x ∉ ball n r → φ x = 0)
    (hdφ_out : ∀ i x, x ∉ ball n r → dφ i x = 0)
    (hφ_wd : ∀ i : Fin n, HasWeakPartialBall φ (dφ i) i) :
    ∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * dφ i x = 0 := by
  have hm_pos : 0 < m := by linarith
  have hq_conj : m.HolderConjugate (m / (m - 1)) := Real.holderConjugate_iff.mpr ⟨hm1, by
    field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩
  have hF_mem : ∀ i : Fin n, IntegrableOn (fun x => |fF m (fun j => g j x) i| ^ (m / (m - 1))) (unitBall n) volume := by
    intro i
    have hgm_int : ∀ j : Fin n, IntegrableOn (fun x => |g j x| ^ m) (unitBall n) volume := fun j =>
      ((mlpIff hm_pos).mp (hsol.1.2.1 j)).2
    have hsum_int : IntegrableOn (fun x => ((n : ℝ) + 1) ^ (m / 2) * (1 + ∑ j : Fin n, |g j x| ^ m)) (unitBall n) volume := by
      have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
      exact ((integrable_const (1 : ℝ)).add (intFsum _ fun j _ => hgm_int j)).const_mul _
    have hm_F : AEStronglyMeasurable (fun x => fF m (fun j => g j x) i) (volume.restrict (unitBall n)) := by
      have hm_sq : AEStronglyMeasurable (fun x => eucNormSq (fun j => g j x)) (volume.restrict (unitBall n)) := aesmFsum _ fun j _ => (hsol.1.2.1 j).aestronglyMeasurable.pow 2
      exact ((aesmC.add hm_sq).pow_const (m / 2 - 1)).mul (hsol.1.2.1 i).aestronglyMeasurable
    refine hsum_int.mono' (hm_F.abs.pow_const _) (aeAll _ fun x => ?_)
    rw [rnn (rpn (abnn _) _)]
    have h1 := fFAbsLe hm1 hm2 (fun j => g j x) i
    have h2 : |fF m (fun j => g j x) i| ^ (m / (m - 1)) ≤ (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
      calc
        |fF m (fun j => g j x) i| ^ (m / (m - 1))
          ≤ ((1 + eucNormSq (fun j => g j x)) ^ ((m - 1) / 2)) ^ (m / (m - 1)) := rple (abnn _) h1 (by positivity)
        _ = (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
            rw [← rpMul (by linarith [eSq_nn (fun j => g j x)])]
            congr 1; field_simp [show m - 1 ≠ 0 by linarith]
    exact h2.trans (eSqRpowLe hm_pos _)
  have hm_F : ∀ i : Fin n, AEStronglyMeasurable (fun x => fF m (fun j => g j x) i) (volume.restrict (unitBall n)) := fun i => by
    have hm_sq : AEStronglyMeasurable (fun x => eucNormSq (fun j => g j x)) (volume.restrict (unitBall n)) := aesmFsum _ fun j _ => (hsol.1.2.1 j).aestronglyMeasurable.pow 2
    exact ((aesmC.add hm_sq).pow_const (m / 2 - 1)).mul (hsol.1.2.1 i).aestronglyMeasurable
  have hφ_int : Integrable φ volume := by
    have hsub : φ = (ball n r).indicator φ := by
      ext x; by_cases hx : x ∈ ball n r
      · rw [indM hx]
      · rw [indNM hx, hφ_out x hx]
    rw [hsub, integrable_indicator_iff (bMeas r)]
    have : IsFiniteMeasure (volume.restrict (ball n r)) := bFin r
    exact (hφ_mem.restrict (ball n r)).integrable (by rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le)
  have hlim_zero : Tendsto (fun ε : ℝ =>
      ∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x))
      (𝓝[>] 0) (𝓝 0) := by
    let C_F : ℝ := ∑ i : Fin n, (∫ x in unitBall n, |fF m (fun j => g j x) i| ^ (m / (m - 1))) ^ ((m - 1) / m)
    have hC_nn : 0 ≤ C_F := Finset.sum_nonneg fun i _ =>
      rpn (intnn fun _ => rpn (abnn _) _) _
    have hdom_lim : Tendsto (fun ε : ℝ => ∑ i : Fin n, (∫ x in unitBall n, |fF m (fun j => g j x) i| ^ (m / (m - 1))) ^ ((m - 1) / m) * (∫ x : RN n, |mol ε (dφ i) x - dφ i x| ^ m) ^ (1 / m))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ i : Fin n, (∫ x in unitBall n, |fF m (fun j => g j x) i| ^ (m / (m - 1))) ^ ((m - 1) / m) * (0 : ℝ) ^ (1 / m) := by
        simp only [rp0 (by positivity : (1 : ℝ) / m ≠ 0), mul_zero, Finset.sum_const_zero]
      conv_rhs => rw [h0]
      refine tendFsum _ fun i _ => ?_
      refine Tendsto.const_mul _ ?_
      have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / m)).continuousAt (x := 0)).tendsto
      exact hrp.comp (molLim hm1.le (hdφ_mem i))
    refine squeeze_zero_norm' ?_ hdom_lim
    refine eventually_nhdsWithin_of_forall fun ε hε => ?_
    rw [Set.mem_Ioi] at hε
    have hdφ_int : ∀ i : Fin n, Integrable (dφ i) volume := fun i => by
      have hsub : dφ i = (ball n r).indicator (dφ i) := by
        ext x; by_cases hx : x ∈ ball n r
        · rw [indM hx]
        · rw [indNM hx, hdφ_out i x hx]
      rw [hsub, integrable_indicator_iff (bMeas r)]
      have : IsFiniteMeasure (volume.restrict (ball n r)) := bFin r
      exact ((hdφ_mem i).restrict (ball n r)).integrable
        (by rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le)
    have hmol_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mol ε (dφ i)) := fun i => molCd hε (hdφ_int i)
    have hmol_cs : ∀ i, HasCompactSupport (mol ε (dφ i)) := fun i =>
      (molTs hr hε (le_refl (r + ε)) (hdφ_out i)).2
    have hdiff_m : ∀ i, MemLp (fun x => dφ i x - mol ε (dφ i) x) (ENNReal.ofReal m) volume := fun i =>
      (hdφ_mem i).sub ((hmol_cd i).continuous.memLp_of_hasCompactSupport (hmol_cs i))
    have hprod_int : ∀ i, IntegrableOn (fun x => fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x))
        (unitBall n) volume := fun i =>
      (intHolder hq_conj.symm (hm_F i) ((hdiff_m i).aestronglyMeasurable.restrict)
        (hF_mem i) (((mlpIff hm_pos).mp (hdiff_m i)).2.integrableOn)).1
    rw [intgFsum _ fun i _ => hprod_int i]
    calc
      ‖∑ i : Fin n, ∫ x in unitBall n, fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x)‖
        ≤ ∑ i : Fin n, ‖∫ x in unitBall n, fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∫ x in unitBall n, |fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x)| := Finset.sum_le_sum fun i _ => by
            simpa [rnabs] using
              norm_integral_le_integral_norm (fun x => fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x))
      _ ≤ ∑ i : Fin n, (∫ x in unitBall n, |fF m (fun j => g j x) i| ^ (m / (m - 1))) ^ ((m - 1) / m) * (∫ x : RN n, |mol ε (dφ i) x - dφ i x| ^ m) ^ (1 / m) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hh := (intHolder hq_conj.symm (hm_F i) ((hdiff_m i).aestronglyMeasurable.restrict)
            (hF_mem i) (((mlpIff hm_pos).mp (hdiff_m i)).2.integrableOn)).2
          have hexp : 1 / (m / (m - 1)) = (m - 1) / m := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
          rw [hexp] at hh
          refine hh.trans (mlml ?_ (rpn
            (intnn fun _ => rpn (abnn _) _) _))
          refine rple (intnn fun _ => rpn (abnn _) _) ?_ (by positivity)
          have hsym : (fun x => |dφ i x - mol ε (dφ i) x| ^ m) = fun x => |mol ε (dφ i) x - dφ i x| ^ m := by
            ext x; rw [abs_sub_comm]
          rw [hsym]
          exact setIntegral_le_integral (((mlpIff hm_pos).mp (hdiff_m i)).2.congr
            (aeAll _ fun x => by dsimp only; rw [abs_sub_comm]))
            (aeAll _ fun _ => rpn (abnn _) _)
  have hev_const : (fun ε : ℝ =>
      ∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x)) =ᶠ[𝓝[>] 0]
      fun _ => ∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * dφ i x := by
    have hmem : Set.Ioo (0 : ℝ) (1 - r) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with ε hε
    have hφ_ts := molTs hr hε.1 (by linarith [hε.2] : r + ε ≤ 1) hφ_out
    rw [b1Eq] at hφ_ts
    have hφ_test : IsBallTestFun n (mol ε φ) := ⟨molCd hε.1 hφ_int, hφ_ts.2, hφ_ts.1⟩
    have hpde0 := hsol.2 (mol ε φ) hφ_test
    have hfd_eq : ∀ i x, fderiv ℝ (mol ε φ) x (Pi.single i 1) = mol ε (dφ i) x :=
      fun i x => mollify_fderiv_eq_of_support_ball hr hr1 hε.1 hφ_int hφ_out (hdφ_out i) (hφ_wd i) x
    have hpde0' : (∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * mol ε (dφ i) x) = 0 := by
      simpa [fF, hfd_eq] using hpde0
    have hi1 : IntegrableOn (fun x => ∑ i : Fin n, fF m (fun j => g j x) i * dφ i x) (unitBall n) volume := intFsum _ fun i _ =>
        (intHolder hq_conj.symm (hm_F i) ((hdφ_mem i).aestronglyMeasurable.restrict)
          (hF_mem i) (((mlpIff hm_pos).mp (hdφ_mem i)).2.integrableOn)).1
    have hi2 : IntegrableOn (fun x => ∑ i : Fin n, fF m (fun j => g j x) i * mol ε (dφ i) x) (unitBall n) volume := by
      refine intFsum _ fun i _ => ?_
      have hdφ_int : Integrable (dφ i) volume := by
        have hsub : dφ i = (ball n r).indicator (dφ i) := by
          ext x; by_cases hx : x ∈ ball n r
          · rw [indM hx]
          · rw [indNM hx, hdφ_out i x hx]
        rw [hsub, integrable_indicator_iff (bMeas r)]
        have : IsFiniteMeasure (volume.restrict (ball n r)) := bFin r
        exact ((hdφ_mem i).restrict (ball n r)).integrable
          (by rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le)
      have hm_mol : MemLp (mol ε (dφ i)) (ENNReal.ofReal m) volume := (molCd hε.1 hdφ_int).continuous.memLp_of_hasCompactSupport
          (molTs hr hε.1 (le_refl (r + ε)) (hdφ_out i)).2
      exact (intHolder hq_conj.symm (hm_F i) hm_mol.aestronglyMeasurable.restrict
        (hF_mem i) (((mlpIff hm_pos).mp hm_mol).2.integrableOn)).1
    have hsplit : (fun x => ∑ i : Fin n, fF m (fun j => g j x) i * (dφ i x - mol ε (dφ i) x)) =
        fun x => (∑ i : Fin n, fF m (fun j => g j x) i * dφ i x) -
          (∑ i : Fin n, fF m (fun j => g j x) i * mol ε (dφ i) x) := by
      ext x; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, intSub hi1 hi2, hpde0', sub_zero]
  have hlim_c : Tendsto (fun _ : ℝ => ∫ x in unitBall n, ∑ i : Fin n, fF m (fun j => g j x) i * dφ i x)
      (𝓝[>] 0) (𝓝 0) := hlim_zero.congr' hev_const
  exact tendsto_nhds_unique tConst hlim_c

private lemma wpMulSm {n : ℕ} {u v η : RN n → ℝ} {i : Fin n}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hu_int : IntegrableOn u (unitBall n) volume)
    (hv_int : IntegrableOn v (unitBall n) volume)
    (hwd : HasWeakPartialBall u v i) :
    HasWeakPartialBall (fun x => η x * u x)
      (fun x => fderiv ℝ η x (Pi.single i 1) * u x + η x * v x) i := by
  intro φ hφ
  have hηφ : IsBallTestFun n (fun x => η x * φ x) := ⟨hη.mul hφ.1, hφ.2.1.mul_left, (closure_minimal (fun x hx => subTs φ fun h0 => Function.mem_support.mp hx (by simp [h0])) isClosed_closure).trans hφ.2.2⟩
  have h1 := hwd (fun x => η x * φ x) hηφ
  have hfd : ∀ x : RN n, fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1) =
      fderiv ℝ η x (Pi.single i 1) * φ x + η x * fderiv ℝ φ x (Pi.single i 1) := by
    intro x
    have hd := ((hη.differentiable (by simp) x).hasFDerivAt).mul ((hφ.1.differentiable (by simp) x).hasFDerivAt)
    have hval := congrArg (fun L : RN n →L[ℝ] ℝ => L (Pi.single i 1)) hd.fderiv
    have hfun : η * φ = fun y => η y * φ y := rfl
    rw [hfun] at hval
    have hval' : fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1) =
        η x * fderiv ℝ φ x (Pi.single i 1) + φ x * fderiv ℝ η x (Pi.single i 1) := by
      simpa using hval
    linarith
  have hbdd_int : ∀ (w f : RN n → ℝ), IntegrableOn w (unitBall n) volume → Continuous f → HasCompactSupport f → IntegrableOn (fun x => w x * f x) (unitBall n) volume := by
    intro w f hw hf_c hf_cs
    obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_c.continuousOn
    refine (hw.norm.const_mul (max M0 0)).mono' (hw.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
      (aeAll _ fun x => ?_)
    rw [norm_mul, mul_comm]
    refine mlmr ?_ (nrmNn _)
    by_cases hx : x ∈ tsupport f
    · exact (hM0 x hx).trans (le_max_left _ _)
    · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  have hη'_cd := cdFd1 hη i
  have hφ'_cd := cdFd1 hφ.1 i
  have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
  have hi1 : IntegrableOn (fun x => fderiv ℝ η x (Pi.single i 1) * u x * φ x) (unitBall n) volume := by
    have heq : (fun x => fderiv ℝ η x (Pi.single i 1) * u x * φ x) =
        fun x => u x * (fderiv ℝ η x (Pi.single i 1) * φ x) := by ext x; ring
    rw [heq]; exact hbdd_int u _ hu_int (hη'_cd.continuous.mul hφ.1.continuous) hφ.2.1.mul_left
  have hi2 : IntegrableOn (fun x => η x * v x * φ x) (unitBall n) volume := by
    have heq : (fun x => η x * v x * φ x) = fun x => v x * (η x * φ x) := by ext x; ring
    rw [heq]; exact hbdd_int v _ hv_int (hη.continuous.mul hφ.1.continuous) hφ.2.1.mul_left
  have hi3 : IntegrableOn (fun x => u x * (η x * fderiv ℝ φ x (Pi.single i 1))) (unitBall n) volume := hbdd_int u _ hu_int (hη.continuous.mul hφ'_cd.continuous) hφ'_cs.mul_left
  have hL_eq : (fun x => (fderiv ℝ η x (Pi.single i 1) * u x + η x * v x) * φ x) =
      fun x => fderiv ℝ η x (Pi.single i 1) * u x * φ x + η x * v x * φ x := by ext x; ring
  have hR_eq : (fun x => u x * fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1)) =
      fun x => fderiv ℝ η x (Pi.single i 1) * u x * φ x + u x * (η x * fderiv ℝ φ x (Pi.single i 1)) := by
    ext x; rw [hfd x]; ring
  have hmid : (∫ x in unitBall n, η x * v x * φ x) = ∫ x in unitBall n, v x * (η x * φ x) := by
    congr 1; ext x; ring
  have hR2 : (∫ x in unitBall n, η x * u x * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in unitBall n, u x * (η x * fderiv ℝ φ x (Pi.single i 1)) := by
    congr 1; ext x; ring
  rw [hL_eq, intAdd hi1 hi2, hmid, h1, hR_eq, intAdd hi1 hi3, hR2]
  ring

private lemma wpCompC1 {n : ℕ} {m : ℝ} (hm1 : 1 < m)
    {u : RN n → ℝ} {g : Fin n → RN n → ℝ} (hw1m : IsW1m n m u g)
    {G G' : ℝ → ℝ} (hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t)
    (hG'_cont : Continuous G') {L : ℝ} (hL_nn : 0 ≤ L) (hG'_bd : ∀ t : ℝ, |G' t| ≤ L)
    (i : Fin n) :
    HasWeakPartialBall (fun x => G (u x)) (fun x => G' (u x) * g i x) i := by
  have hm_pos : 0 < m := by linarith
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  intro φ hφ
  obtain ⟨r, hr0, hr1, hr_sub⟩ := compact_subset_ball hφ.2.1 hφ.2.2
  have hG_lip : ∀ a b : ℝ, |G a - G b| ≤ L * |a - b| := by
    intro a b
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t _ => (hG_deriv t).differentiableAt)
      (fun t _ => by rw [(hG_deriv t).deriv, rnabs]; exact hG'_bd t)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [rnabs] using h1
  let u0 : RN n → ℝ := (unitBall n).indicator u
  let gi0 : RN n → ℝ := (unitBall n).indicator (g i)
  have hu0_mem : MemLp u0 (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas n)).mpr hw1m.1
  have hgi0_mem : MemLp gi0 (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas n)).mpr (hw1m.2.1 i)
  have hu_int : IntegrableOn u (unitBall n) volume := by
    have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
    exact hw1m.1.integrable hm_one
  have hgi_int : IntegrableOn (g i) (unitBall n) volume := by
    have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
    exact (hw1m.2.1 i).integrable hm_one
  have hu0_int : Integrable u0 volume := (integrable_indicator_iff (uBMeas n)).mpr hu_int
  have hgi0_int : Integrable gi0 volume := (integrable_indicator_iff (uBMeas n)).mpr hgi_int
  let ε : ℕ → ℝ := fun k => (1 - r) / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => div_pos (by linarith) (by positivity)
  have hε_sum : ∀ k, r + ε k ≤ 1 := fun k => by
    dsimp [ε]
    have hle : (1 - r) / ((k : ℝ) + 2) ≤ 1 - r := div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have h1 : Tendsto (fun k : ℕ => (1 - r) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun k => by
          dsimp [Function.comp]; push_cast; ring_nf
      simpa using h0.const_mul (1 - r)
    exact h1.congr fun k => by dsimp [ε]; ring
  have hu_mol_lim : Tendsto (fun k => ∫ x : RN n, |mol (ε k) u0 x - u0 x| ^ m) atTop (𝓝 0) := (molLim hm1.le hu0_mem).comp hε_lim
  have hgi_mol_lim : Tendsto (fun k => ∫ x : RN n, |mol (ε k) gi0 x - gi0 x| ^ m) atTop (𝓝 0) := (molLim hm1.le hgi0_mem).comp hε_lim
  have hm_umol : ∀ k, AEStronglyMeasurable (mol (ε k) u0) volume := fun k =>
    (molCd (hε_pos k) hu0_int).continuous.aestronglyMeasurable
  have hint_umol : ∀ k, Integrable (fun x => |mol (ε k) u0 x - u0 x| ^ m) volume := fun k => by
    have hcs := (molTs (r := 1) zero_lt_one (hε_pos k) (le_refl (1 + ε k))
      (fun x hx => indNM (by rwa [b1Eq] at hx) u)).2
    have hmem := (molCd (hε_pos k) hu0_int).continuous.memLp_of_hasCompactSupport
      (p := ENNReal.ofReal m) (μ := volume) hcs
    exact ((mlpIff hm_pos).mp (hmem.sub hu0_mem)).2
  obtain ⟨sub, hsub_mono, hsub_ae⟩ := exSubAeLp hm1.le hm_umol hu0_mem.aestronglyMeasurable
    hint_umol hu_mol_lim
  have hibp_k : ∀ k : ℕ, ∫ x in unitBall n, (G' (mol (ε (sub k)) u0 x) * mol (ε (sub k)) gi0 x) * φ x =
      - ∫ x in unitBall n, G (mol (ε (sub k)) u0 x) * fderiv ℝ φ x (Pi.single i 1) := by
    intro k
    let uk := mol (ε (sub k)) u0
    have huk_cd : ContDiff ℝ (⊤ : ℕ∞) uk := molCd (hε_pos (sub k)) hu0_int
    have hfd_uk : ∀ x ∈ ball n r, fderiv ℝ uk x (Pi.single i 1) = mol (ε (sub k)) gi0 x :=
      fun x hx => mollify_fderiv_eq_on_ball hr0 (hε_pos (sub k)) (hε_sum (sub k)) hu_int (hw1m.2.2 i) hx
    obtain ⟨m', hm'⟩ : ∃ m' : ℕ, n = m' + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    subst hm'
    let e : RN (m' + 1) ≃ᵐ ℝ × RN m' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i
    have hφ'_cd := cdFd1 hφ.1 i
    have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
    have hφ'_ts : tsupport (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊆ ball (m' + 1) r := (tsFd1Sub φ i).trans hr_sub
    have hgi_cd : ContDiff ℝ (⊤ : ℕ∞) (mol (ε (sub k)) gi0) := molCd (hε_pos (sub k)) hgi0_int
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
    have hL_full : (∫ x in unitBall (m' + 1), (G' (uk x) * mol (ε (sub k)) gi0 x) * φ x) =
        ∫ x : RN (m' + 1), (G' (uk x) * fderiv ℝ uk x (Pi.single i 1)) * φ x := by
      rw [← intInd (uBMeas _)]
      congr 1; ext x
      by_cases hx : x ∈ ball (m' + 1) r
      · have hx1 : x ∈ unitBall (m' + 1) := by rw [← b1Eq]; exact bMono hr0.le hr1.le hx
        rw [indM hx1, hfd_uk x hx]
      · have hφ0 : φ x = 0 := by by_contra hne; exact hx (hr_sub (subTs φ hne))
        by_cases hx1 : x ∈ unitBall (m' + 1) <;> simp [hx1, hφ0]
    have hR_full : (∫ x in unitBall (m' + 1), G (uk x) * fderiv ℝ φ x (Pi.single i 1)) =
        ∫ x : RN (m' + 1), G (uk x) * fderiv ℝ φ x (Pi.single i 1) := by
      rw [← intInd (uBMeas _)]
      congr 1; ext x
      by_cases hx : x ∈ unitBall (m' + 1)
      · rw [indM hx]
      · have hφ'0 : fderiv ℝ φ x (Pi.single i 1) = 0 := by
          by_contra hne; exact hx (hφ.2.2 (tsFd1Sub φ i (subTs _ hne)))
        simp [indNM hx, hφ'0]
    rw [hL_full, hR_full]
    have hi1 : Integrable (fun x => (G' (uk x) * fderiv ℝ uk x (Pi.single i 1)) * φ x) volume := (((hG'_cont.comp huk_cd.continuous).mul (cdFd1 huk_cd i).continuous).mul
        hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
    have hi2 : Integrable (fun x => G (uk x) * fderiv ℝ φ x (Pi.single i 1)) volume := ((hG_cont.comp huk_cd.continuous).mul hφ'_cd.continuous).integrable_of_hasCompactSupport hφ'_cs.mul_left
    have hg1 : Integrable (fun p : ℝ × RN m' => (G' (uk (e.symm p)) * fderiv ℝ uk (e.symm p) (Pi.single i 1)) * φ (e.symm p))
        (volume.prod volume) := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi1
    have hg2 : Integrable (fun p : ℝ × RN m' => G (uk (e.symm p)) * fderiv ℝ φ (e.symm p) (Pi.single i 1))
        (volume.prod volume) := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi2
    have hcomp1 := hmp.symm.integral_comp e.symm.measurableEmbedding
      (fun x => (G' (uk x) * fderiv ℝ uk x (Pi.single i 1)) * φ x)
    have hcomp2 := hmp.symm.integral_comp e.symm.measurableEmbedding
      (fun x => G (uk x) * fderiv ℝ φ x (Pi.single i 1))
    rw [← hcomp1, integral_prod_symm _ hg1, ← hcomp2, integral_prod_symm _ hg2, ← integral_neg]
    congr 1; ext y
    let γ : ℝ → RN (m' + 1) := fun t => e.symm (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • Pi.single i (1 : ℝ) := fun t => by
      ext j; dsimp [γ, e]
      by_cases hj : j = i
      · subst hj; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Pi.single i (1 : ℝ)) t := fun t => by
      have h1 := ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (γ 0)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
    have hd_Guk : ∀ t : ℝ, HasDerivAt (fun s => G (uk (γ s)))
        (G' (uk (γ t)) * fderiv ℝ uk (γ t) (Pi.single i 1)) t := fun t =>
      (hG_deriv (uk (γ t))).comp t ((huk_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
    have hd_φ : ∀ t : ℝ, HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (Pi.single i 1)) t := fun t =>
      (hφ.1.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hout : ∀ t : ℝ, 1 ≤ |t| → φ (γ t) = 0 ∧ fderiv ℝ φ (γ t) (Pi.single i 1) = 0 := fun t ht => by
      have hnot : γ t ∉ unitBall (m' + 1) := by
        intro hmem
        have hj : γ t i = t := by dsimp [γ, e]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        have h1 : |t| ≤ eucNorm (γ t) := by
          have := abs_le_eN (γ t) i
          rwa [hj] at this
        have h2 : eucNorm (γ t) < 1 := (memB zero_le_one).mp (b1Eq _ ▸ hmem)
        linarith
      exact ⟨by by_contra hne; exact hnot (hφ.2.2 (subTs φ hne)), by by_contra hne; exact hnot (hφ.2.2 (tsFd1Sub φ i (subTs _ hne)))⟩
    have h1_eq : (∫ t : ℝ, (G' (uk (γ t)) * fderiv ℝ uk (γ t) (Pi.single i 1)) * φ (γ t)) =
        ∫ t in (-2 : ℝ)..2, (G' (uk (γ t)) * fderiv ℝ uk (γ t) (Pi.single i 1)) * φ (γ t) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← intInd measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc (-2 : ℝ) 2
      · rw [indM ht]
      · rw [indNM ht]
        have hge : 1 ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [(hout t hge).1, mul_zero]
    have h2_eq : (∫ t : ℝ, G (uk (γ t)) * fderiv ℝ φ (γ t) (Pi.single i 1)) =
        ∫ t in (-2 : ℝ)..2, G (uk (γ t)) * fderiv ℝ φ (γ t) (Pi.single i 1) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← intInd measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc (-2 : ℝ) 2
      · rw [indM ht]
      · rw [indNM ht]
        have hge : 1 ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [(hout t hge).2, mul_zero]
    rw [h1_eq, h2_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => G (uk (γ t))) (v := fun t => φ (γ t))
      (u' := fun t => G' (uk (γ t)) * fderiv ℝ uk (γ t) (Pi.single i 1))
      (v' := fun t => fderiv ℝ φ (γ t) (Pi.single i 1))
      (a := -2) (b := 2)
      (fun t _ => hd_Guk t) (fun t _ => hd_φ t)
      (((hG'_cont.comp (huk_cd.continuous.comp hγ_cont)).mul
        ((cdFd1 huk_cd i).continuous.comp hγ_cont)).intervalIntegrable _ _)
      ((hφ'_cd.continuous.comp hγ_cont).intervalIntegrable _ _)
    rw [(hout 2 (by norm_num)).1, (hout (-2) (by norm_num)).1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    linarith
  have hlim_R : Tendsto (fun k => - ∫ x in unitBall n, G (mol (ε (sub k)) u0 x) * fderiv ℝ φ x (Pi.single i 1))
      atTop (𝓝 (- ∫ x in unitBall n, G (u x) * fderiv ℝ φ x (Pi.single i 1))) := by
    refine Tendsto.neg ?_
    have hφ'_cd := cdFd1 hφ.1 i
    have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
    obtain ⟨M0, hM0⟩ := hφ'_cs.exists_bound_of_continuousOn hφ'_cd.continuous.continuousOn
    let M : ℝ := max M0 0
    have hM_bd : ∀ x, |fderiv ℝ φ x (Pi.single i 1)| ≤ M := fun x => by
      by_cases hx : x ∈ tsupport (fun y => fderiv ℝ φ y (Pi.single i 1))
      · exact (rnabs _ ▸ hM0 x hx).trans (le_max_left _ _)
      · have h0 : fderiv ℝ φ x (Pi.single i 1) = 0 := by by_contra hne; exact hx (subTs _ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq_conj : m.HolderConjugate (m / (m - 1)) := Real.holderConjugate_iff.mpr ⟨hm1, by
      field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩
    have hvol_fin : volume (unitBall n) < ⊤ := (uBFin n).measure_univ_lt_top |> fun h => by
      rwa [Measure.restrict_apply_univ] at h
    let C0 : ℝ := M * L * (volume (unitBall n)).toReal ^ ((m - 1) / m)
    have hdom_lim : Tendsto (fun k => C0 * (∫ x : RN n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m))
        atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / m)).continuousAt.tendsto).comp
        (hu_mol_lim.comp hsub_mono.tendsto_atTop)
      rw [rp0 (by positivity)] at h1
      simpa using h1.const_mul C0
    refine squeeze_zero (fun _ => nrmNn _) (fun k => ?_) hdom_lim
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
    have hi_Gu : IntegrableOn (fun x => G (u x) * fderiv ℝ φ x (Pi.single i 1)) (unitBall n) volume := by
      have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
      refine ((integrable_const (M * |G 0|)).add (hu_int.norm.const_mul (M * L))).mono'
        ((hG_cont.comp_aestronglyMeasurable hw1m.1.aestronglyMeasurable).mul hφ'_cd.continuous.aestronglyMeasurable)
        (aeAll _ fun x => ?_)
      rw [rnabs, abs_mul]
      have h1 : |G (u x)| ≤ |G 0| + L * |u x| := by
        have := hG_lip (u x) 0; rw [sub_zero] at this
        have htri := abs_sub_abs_le_abs_sub (G (u x)) (G 0); linarith
      have h2 := mul_le_mul h1 (hM_bd x) (abnn _) (by positivity)
      change |G (u x)| * |fderiv ℝ φ x (Pi.single i 1)| ≤ M * |G 0| + M * L * ‖u x‖
      rw [rnabs]; linarith
    have hi_Guk : IntegrableOn (fun x => G (mol (ε (sub k)) u0 x) * fderiv ℝ φ x (Pi.single i 1)) (unitBall n) volume := by
      have hcd_k := molCd (hε_pos (sub k)) hu0_int
      exact ((hG_cont.comp hcd_k.continuous).mul hφ'_cd.continuous).integrable_of_hasCompactSupport hφ'_cs.mul_left |>.integrableOn
    rw [← intSub hi_Guk hi_Gu]
    have hsub_eq : (fun x => G (mol (ε (sub k)) u0 x) * fderiv ℝ φ x (Pi.single i 1) -
        G (u x) * fderiv ℝ φ x (Pi.single i 1)) =
        fun x => (G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1) := by ext x; ring
    rw [hsub_eq]
    have hdiff_int : IntegrableOn (fun x => |mol (ε (sub k)) u0 x - u0 x| ^ m) (unitBall n) volume := (hint_umol (sub k)).integrableOn
    have h1_int : IntegrableOn (fun _x : RN n => |(1 : ℝ)| ^ (m / (m - 1))) (unitBall n) volume := integrableOn_const hvol_fin.ne
    have hh := (intHolder hq_conj ((hm_umol (sub k)).restrict.sub hu0_mem.aestronglyMeasurable.restrict)
      aesmC hdiff_int h1_int).2
    have hexp : 1 / (m / (m - 1)) = (m - 1) / m := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
    rw [hexp, show (∫ _x in unitBall n, |(1 : ℝ)| ^ (m / (m - 1))) = (volume (unitBall n)).toReal by
      simp [Measure.real]] at hh
    calc
      ‖∫ x in unitBall n, (G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1)‖
        ≤ ∫ x in unitBall n, |(G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1)| := by
          simpa [rnabs] using
            norm_integral_le_integral_norm (fun x => (G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1))
      _ ≤ ∫ x in unitBall n, (M * L) * |mol (ε (sub k)) u0 x - u0 x| := by
          have hi_rhs : IntegrableOn (fun x => (M * L) * |mol (ε (sub k)) u0 x - u0 x|) (unitBall n) volume := by
            have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
            have hmem : MemLp (fun x => mol (ε (sub k)) u0 x - u0 x) (ENNReal.ofReal m) (volume.restrict (unitBall n)) := (mlpIff hm_pos).mpr ⟨((hm_umol (sub k)).sub hu0_mem.aestronglyMeasurable).restrict, hdiff_int⟩
            exact (hmem.integrable hm_one).abs.const_mul (M * L)
          have hi_diff : IntegrableOn (fun x => |(G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1)|) (unitBall n) volume := by
            have h1 := (hi_Guk.sub hi_Gu).abs
            refine h1.congr (aeAll _ fun x => by dsimp only [Pi.sub_apply]; congr 1; ring)
          refine integral_mono_ae hi_diff hi_rhs ?_
          refine (ae_restrict_iff' (uBMeas n)).mpr (aeAll _ fun x hx => ?_)
          change |(G (mol (ε (sub k)) u0 x) - G (u x)) * fderiv ℝ φ x (Pi.single i 1)| ≤ M * L * |mol (ε (sub k)) u0 x - u0 x|
          rw [abs_mul]
          have h1 := hG_lip (mol (ε (sub k)) u0 x) (u x)
          have h2 := hM_bd x
          have hu0x : u0 x = u x := indM hx u
          rw [hu0x]
          have hmul := mul_le_mul h1 h2 (abnn _) (mnn hL_nn (abnn _))
          linarith
      _ = (M * L) * ∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| := intCMul _ _
      _ ≤ (M * L) * ((∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) * (volume (unitBall n)).toReal ^ ((m - 1) / m)) := by
          refine mlml ?_ (mnn (le_max_right _ _) hL_nn)
          simpa [mul_one] using hh
      _ ≤ C0 * (∫ x : RN n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) := by
          have hset_le : ∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| ^ m ≤ ∫ x : RN n, |mol (ε (sub k)) u0 x - u0 x| ^ m := setIntegral_le_integral (hint_umol (sub k)) (aeAll _ fun _ => rpn (abnn _) _)
          have hrp : (∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) ≤ (∫ x : RN n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) := rple (intnn fun _ => rpn (abnn _) _) hset_le (by positivity)
          dsimp [C0]
          have hC0_nn : 0 ≤ M * L * (volume (unitBall n)).toReal ^ ((m - 1) / m) := mnn (mnn (le_max_right M0 0) hL_nn) (rpn ENNReal.toReal_nonneg _)
          have hmul := mlml hrp hC0_nn
          have hlhs : M * L * ((∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) * (volume (unitBall n)).toReal ^ ((m - 1) / m)) =
              M * L * (volume (unitBall n)).toReal ^ ((m - 1) / m) * (∫ x in unitBall n, |mol (ε (sub k)) u0 x - u0 x| ^ m) ^ (1 / m) := by ring
          rw [hlhs]
          exact hmul
  have hlim_L : Tendsto (fun k => ∫ x in unitBall n, (G' (mol (ε (sub k)) u0 x) * mol (ε (sub k)) gi0 x) * φ x)
      atTop (𝓝 (∫ x in unitBall n, (G' (u x) * g i x) * φ x)) := by
    obtain ⟨M0, hM0⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    let M : ℝ := max M0 0
    have hM_bd : ∀ x, |φ x| ≤ M := fun x => by
      by_cases hx : x ∈ tsupport φ
      · exact (rnabs _ ▸ hM0 x hx).trans (le_max_left _ _)
      · have h0 : φ x = 0 := by by_contra hne; exact hx (subTs φ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    have hpart1 : Tendsto (fun k => ∫ x in unitBall n, G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x) atTop (𝓝 0) := by
      have hq_conj : m.HolderConjugate (m / (m - 1)) := Real.holderConjugate_iff.mpr ⟨hm1, by
        field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩
      have hvol_fin : volume (unitBall n) < ⊤ := (uBFin n).measure_univ_lt_top |> fun h => by
        rwa [Measure.restrict_apply_univ] at h
      let C0 : ℝ := L * M * (volume (unitBall n)).toReal ^ ((m - 1) / m)
      have hdom_lim : Tendsto (fun k => C0 * (∫ x : RN n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m))
          atTop (𝓝 0) := by
        have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / m)).continuousAt.tendsto).comp
          (hgi_mol_lim.comp hsub_mono.tendsto_atTop)
        rw [rp0 (by positivity)] at h1
        simpa using h1.const_mul C0
      refine squeeze_zero_norm (fun k => ?_) hdom_lim
      have hcs_g := (molTs (r := 1) zero_lt_one (hε_pos (sub k)) (le_refl (1 + ε (sub k)))
        (fun x hx => indNM (by rwa [b1Eq] at hx) (g i))).2
      have hmem_g := (molCd (hε_pos (sub k)) hgi0_int).continuous.memLp_of_hasCompactSupport
        (μ := volume) (p := ENNReal.ofReal m) hcs_g
      have hint_gdiff : Integrable (fun x => |mol (ε (sub k)) gi0 x - gi0 x| ^ m) volume := ((mlpIff hm_pos).mp (hmem_g.sub hgi0_mem)).2
      have hi_rhs : IntegrableOn (fun x => (L * M) * |mol (ε (sub k)) gi0 x - gi0 x|) (unitBall n) volume := by
        have : IsFiniteMeasure (volume.restrict (unitBall n)) := uBFin n
        exact (((hmem_g.sub hgi0_mem).restrict (unitBall n)).integrable hm_one).abs.const_mul (L * M)
      have hi_lhs : IntegrableOn (fun x => |G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x|)
          (unitBall n) volume := by
        have hm_l : AEStronglyMeasurable (fun x => G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x)
            (volume.restrict (unitBall n)) :=
          (((hG'_cont.comp (molCd (hε_pos (sub k)) hu0_int).continuous).aestronglyMeasurable.mul
            ((molCd (hε_pos (sub k)) hgi0_int).continuous.aestronglyMeasurable.sub
              (hw1m.2.1 i).aestronglyMeasurable)).mul hφ.1.continuous.aestronglyMeasurable)
        refine hi_rhs.mono' hm_l.abs ((ae_restrict_iff' (uBMeas n)).mpr (aeAll _ fun x hx => ?_))
        rw [rnabs, abs_abs, abs_mul, abs_mul]
        have hgi0x : gi0 x = g i x := indM hx (g i)
        rw [hgi0x]
        have h1 := mul_le_mul (hG'_bd (mol (ε (sub k)) u0 x)) (hM_bd x) (abnn _) hL_nn
        have h2 := mlmr h1 (abnn (mol (ε (sub k)) gi0 x - g i x))
        linarith
      have h1_int : IntegrableOn (fun _x : RN n => |(1 : ℝ)| ^ (m / (m - 1))) (unitBall n) volume := integrableOn_const hvol_fin.ne
      have hh := (intHolder hq_conj ((hmem_g.sub hgi0_mem).aestronglyMeasurable.restrict)
        aesmC hint_gdiff.integrableOn h1_int).2
      have hexp : 1 / (m / (m - 1)) = (m - 1) / m := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
      rw [hexp, show (∫ _x in unitBall n, |(1 : ℝ)| ^ (m / (m - 1))) = (volume (unitBall n)).toReal by
        simp [Measure.real]] at hh
      calc
        ‖∫ x in unitBall n, G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x‖
          ≤ ∫ x in unitBall n, |G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x| := by
            simpa [rnabs] using
              norm_integral_le_integral_norm (fun x => G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x)
        _ ≤ ∫ x in unitBall n, (L * M) * |mol (ε (sub k)) gi0 x - gi0 x| := by
            refine integral_mono_ae hi_lhs hi_rhs ((ae_restrict_iff' (uBMeas n)).mpr (aeAll _ fun x hx => ?_))
            change |G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x| ≤ L * M * |mol (ε (sub k)) gi0 x - gi0 x|
            rw [abs_mul, abs_mul]
            have hgi0x : gi0 x = g i x := indM hx (g i)
            rw [hgi0x]
            have h1 := mul_le_mul (hG'_bd (mol (ε (sub k)) u0 x)) (hM_bd x) (abnn _) hL_nn
            have h2 := mlmr h1 (abnn (mol (ε (sub k)) gi0 x - g i x))
            linarith
        _ = (L * M) * ∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| := intCMul _ _
        _ ≤ (L * M) * ((∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) * (volume (unitBall n)).toReal ^ ((m - 1) / m)) := by
            refine mlml ?_ (mnn hL_nn (le_max_right _ _))
            simpa [mul_one] using hh
        _ ≤ C0 * (∫ x : RN n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) := by
            have hset_le : ∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m ≤ ∫ x : RN n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m := setIntegral_le_integral hint_gdiff (aeAll _ fun _ => rpn (abnn _) _)
            have hrp : (∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) ≤ (∫ x : RN n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) := rple (intnn fun _ => rpn (abnn _) _) hset_le (by positivity)
            dsimp [C0]
            have hC0_nn : 0 ≤ L * M * (volume (unitBall n)).toReal ^ ((m - 1) / m) := mnn (mnn hL_nn (le_max_right M0 0)) (rpn ENNReal.toReal_nonneg _)
            have hmul := mlml hrp hC0_nn
            have hlhs : L * M * ((∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) * (volume (unitBall n)).toReal ^ ((m - 1) / m)) =
                L * M * (volume (unitBall n)).toReal ^ ((m - 1) / m) * (∫ x in unitBall n, |mol (ε (sub k)) gi0 x - gi0 x| ^ m) ^ (1 / m) := by ring
            rw [hlhs]
            exact hmul
    have hpart2 : Tendsto (fun k => ∫ x in unitBall n, G' (mol (ε (sub k)) u0 x) * g i x * φ x)
        atTop (𝓝 (∫ x in unitBall n, (G' (u x) * g i x) * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (L * M) * ‖g i x‖)
        (fun k => ((hG'_cont.comp (molCd (hε_pos (sub k)) hu0_int).continuous).aestronglyMeasurable.mul
          (hw1m.2.1 i).aestronglyMeasurable).mul hφ.1.continuous.aestronglyMeasurable)
        (hgi_int.norm.const_mul (L * M))
        (fun k => aeAll _ fun x => by
          rw [rnabs, abs_mul, abs_mul, rnabs]
          have h1 := mul_le_mul (hG'_bd (mol (ε (sub k)) u0 x)) (hM_bd x) (abnn _) hL_nn
          have h2 := mlmr h1 (abnn (g i x))
          linarith) ?_
      refine (ae_restrict_iff' (uBMeas n)).mpr ?_
      filter_upwards [hsub_ae] with x hx hxB
      dsimp [u0] at hx
      rw [indM hxB u] at hx
      exact ((hG'_cont.continuousAt.tendsto.comp hx).mul_const (g i x)).mul_const (φ x)
    have hsum_lim := hpart1.add hpart2
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr fun k => ?_
    have hi1 : IntegrableOn (fun x => G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x)
        (unitBall n) volume := by
      have hiA : IntegrableOn (fun x => G' (mol (ε (sub k)) u0 x) * mol (ε (sub k)) gi0 x * φ x) (unitBall n) volume := (((hG'_cont.comp (molCd (hε_pos (sub k)) hu0_int).continuous).mul
          (molCd (hε_pos (sub k)) hgi0_int).continuous).mul hφ.1.continuous).integrable_of_hasCompactSupport
          hφ.2.1.mul_left |>.integrableOn
      have hiB : IntegrableOn (fun x => G' (mol (ε (sub k)) u0 x) * g i x * φ x) (unitBall n) volume := (hgi_int.norm.const_mul (L * M)).mono'
          (((hG'_cont.comp (molCd (hε_pos (sub k)) hu0_int).continuous).aestronglyMeasurable.mul
            (hw1m.2.1 i).aestronglyMeasurable).mul hφ.1.continuous.aestronglyMeasurable)
          (aeAll _ fun x => by
            rw [rnabs, abs_mul, abs_mul, rnabs]
            have h1 := mul_le_mul (hG'_bd (mol (ε (sub k)) u0 x)) (hM_bd x) (abnn _) hL_nn
            have h2 := mlmr h1 (abnn (g i x))
            linarith)
      have heq : (fun x => G' (mol (ε (sub k)) u0 x) * (mol (ε (sub k)) gi0 x - g i x) * φ x) =
          fun x => G' (mol (ε (sub k)) u0 x) * mol (ε (sub k)) gi0 x * φ x -
            G' (mol (ε (sub k)) u0 x) * g i x * φ x := by ext x; ring
      rw [heq]; exact hiA.sub hiB
    have hi2 : IntegrableOn (fun x => G' (mol (ε (sub k)) u0 x) * g i x * φ x) (unitBall n) volume := (hgi_int.norm.const_mul (L * M)).mono'
        (((hG'_cont.comp (molCd (hε_pos (sub k)) hu0_int).continuous).aestronglyMeasurable.mul
          (hw1m.2.1 i).aestronglyMeasurable).mul hφ.1.continuous.aestronglyMeasurable)
        (aeAll _ fun x => by
          rw [rnabs, abs_mul, abs_mul, rnabs]
          have h1 := mul_le_mul (hG'_bd (mol (ε (sub k)) u0 x)) (hM_bd x) (abnn _) hL_nn
          have h2 := mlmr h1 (abnn (g i x))
          linarith)
    rw [← intAdd hi1 hi2]
    congr 1; ext x; ring
  have hL_eq_R : (fun k => ∫ x in unitBall n, (G' (mol (ε (sub k)) u0 x) * mol (ε (sub k)) gi0 x) * φ x) =
      fun k => - ∫ x in unitBall n, G (mol (ε (sub k)) u0 x) * fderiv ℝ φ x (Pi.single i 1) :=
    funext hibp_k
  rw [hL_eq_R] at hlim_L
  exact tendsto_nhds_unique hlim_L hlim_R

private noncomputable def dQ {n : ℕ} (k : Fin n) (h : ℝ) (f : RN n → ℝ) (x : RN n) : ℝ := (f (x + h • Pi.single k 1) - f x) / h

private lemma dQLpSm {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (k : Fin n) {h : ℝ} (hh : h ≠ 0)
    {w : RN n → ℝ} (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) (hw_cs : HasCompactSupport w) :
    ∫ x : RN n, |dQ k h w x| ^ p ≤ ∫ x : RN n, |fderiv ℝ w x (Pi.single k 1)| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hw'_cd := cdFd1 hw_cd k
  have hw'_cs : HasCompactSupport (fun x => fderiv ℝ w x (Pi.single k 1)) := hcsSub hw_cs ((subTs _).trans (tsFd1Sub w k))
  have hpt : ∀ x : RN n, |dQ k h w x| ^ p ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |fderiv ℝ w (x + (s * h) • Pi.single k 1) (Pi.single k 1)| ^ p := by
    intro x
    let γ : ℝ → RN n := fun s => x + (s * h) • Pi.single k (1 : ℝ)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (h • Pi.single k (1 : ℝ)) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => t * h) h s := by
        simpa using (hasDerivAt_id s).mul_const h
      exact (h1.smul_const (Pi.single k (1 : ℝ))).const_add x
    have hd : ∀ s : ℝ, HasDerivAt (fun t => w (γ t)) (h * fderiv ℝ w (γ s) (Pi.single k 1)) s := fun s => by
      have h1 := (hw_cd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at h1
      exact h1
    have hcont_s : Continuous (fun s : ℝ => fderiv ℝ w (γ s) (Pi.single k 1)) := hw'_cd.continuous.comp (contC.add ((contId.mul contC).smul contC))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hd s) ((contC.mul hcont_s).intervalIntegrable 0 1)
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = x + h • Pi.single k 1 := by simp [γ]
    rw [hγ1, hγ0, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
    have hdq : dQ k h w x = ∫ s in Set.Ioo (0 : ℝ) 1, fderiv ℝ w (γ s) (Pi.single k 1) := by
      dsimp [dQ]
      rw [← hftc, mul_div_cancel_left₀ _ hh]
    rw [hdq]
    have h1_int : IntegrableOn (fun _s : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := integrableOn_const (by simp [Real.volume_Ioo])
    have h1_eq : ∫ _s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hfw_int : IntegrableOn (fun s => |fderiv ℝ w (γ s) (Pi.single k 1)| ^ p * 1) (Set.Ioo (0 : ℝ) 1) volume := by
      simp only [mul_one]
      exact ((hcont_s.abs.rpow_const (fun _ => Or.inr hp_pos.le)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hj := rpowWtIntLe (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hp
      hcont_s.aestronglyMeasurable aesmC (fun _ => zero_le_one) h1_int h1_eq hfw_int
    simpa [mul_one] using hj
  have hprod_int : Integrable (fun z : RN n × ℝ => |fderiv ℝ w (z.1 + (z.2 * h) • Pi.single k 1) (Pi.single k 1)| ^ p)
      (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hmap_c : Continuous (fun z : RN n × ℝ => z.1 + (z.2 * h) • Pi.single k (1 : ℝ)) := continuous_fst.add ((continuous_snd.mul contC).smul contC)
    have hcont : Continuous (fun z : RN n × ℝ => |fderiv ℝ w (z.1 + (z.2 * h) • Pi.single k 1) (Pi.single k 1)| ^ p) := (hw'_cd.continuous.comp hmap_c).abs.rpow_const (fun _ => Or.inr hp_pos.le)
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    have hi_w' : Integrable (fun x : RN n => |fderiv ℝ w x (Pi.single k 1)| ^ p) volume := (hw'_cd.continuous.abs.rpow_const (fun _ => Or.inr hp_pos.le)).integrable_of_hasCompactSupport
        (hcsSub hw'_cs fun x hx => by
          by_contra hnot
          have h0 : fderiv ℝ w x (Pi.single k 1) = 0 := by by_contra hne; exact hnot (subTs _ hne)
          exact hx (by simp [h0, rp0 hp_pos.ne']))
    refine ⟨aeAll _ fun s => hi_w'.comp_add_right ((s * h) • Pi.single k 1), ?_⟩
    have hconst : (fun s : ℝ => ∫ x : RN n, ‖|fderiv ℝ w (x + (s * h) • Pi.single k 1) (Pi.single k 1)| ^ p‖) =
        fun _ => ∫ x : RN n, |fderiv ℝ w x (Pi.single k 1)| ^ p := by
      ext s
      simp_rw [rnn (rpn (abnn _) _)]
      exact integral_add_right_eq_self (fun x => |fderiv ℝ w x (Pi.single k 1)| ^ p) _
    rw [hconst]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hi_dq : Integrable (fun x : RN n => |dQ k h w x| ^ p) volume := by
    have hcont : Continuous (fun x => |dQ k h w x| ^ p) := (((hw_cd.continuous.comp (contId.add contC)).sub hw_cd.continuous).div_const h |>.abs).rpow_const
        (fun _ => Or.inr hp_pos.le)
    let K : Set (RN n) := tsupport w ∪ (fun x : RN n => x - h • Pi.single k (1 : ℝ)) '' tsupport w
    have hK_cpt : IsCompact K := IsCompact.union hw_cs (IsCompact.image hw_cs (contId.sub contC))
    have hcs_pow : HasCompactSupport (fun x : RN n => |dQ k h w x| ^ p) := hcsSub hK_cpt fun x hx => by
        by_contra hnot
        have hnot1 : x ∉ tsupport w := fun h1 => hnot (Or.inl h1)
        have hnot2 : x + h • Pi.single k (1 : ℝ) ∉ tsupport w := fun h2 =>
          hnot (Or.inr ⟨x + h • Pi.single k 1, h2, add_sub_cancel_right x _⟩)
        have hw1 : w x = 0 := by by_contra hne; exact hnot1 (subTs w hne)
        have hw2 : w (x + h • Pi.single k 1) = 0 := by by_contra hne; exact hnot2 (subTs w hne)
        exact hx (by simp [dQ, hw1, hw2, rp0 hp_pos.ne'])
    exact hcont.integrable_of_hasCompactSupport hcs_pow
  calc
    ∫ x : RN n, |dQ k h w x| ^ p
      ≤ ∫ x : RN n, ∫ s in Set.Ioo (0 : ℝ) 1, |fderiv ℝ w (x + (s * h) • Pi.single k 1) (Pi.single k 1)| ^ p := intMono hi_dq hprod_int.integral_prod_left hpt
    _ = ∫ s in Set.Ioo (0 : ℝ) 1, ∫ x : RN n, |fderiv ℝ w (x + (s * h) • Pi.single k 1) (Pi.single k 1)| ^ p := integral_integral_swap hprod_int
    _ = ∫ _s in Set.Ioo (0 : ℝ) 1, ∫ x : RN n, |fderiv ℝ w x (Pi.single k 1)| ^ p := by
        congr 1; ext s; exact integral_add_right_eq_self (fun x => |fderiv ℝ w x (Pi.single k 1)| ^ p) _
    _ = ∫ x : RN n, |fderiv ℝ w x (Pi.single k 1)| ^ p := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma dQLpLe {n : ℕ} {p r h : ℝ} (hp : 1 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hh : h ≠ 0)
    (k : Fin n) {v w : RN n → ℝ}
    (hv_mem : MemLp v (ENNReal.ofReal p) volume) (hw_mem : MemLp w (ENNReal.ofReal p) volume)
    (hv_out : ∀ x, x ∉ ball n r → v x = 0) (hw_out : ∀ x, x ∉ ball n r → w x = 0)
    (hwd : HasWeakPartialBall v w k) :
    ∫ x : RN n, |dQ k h v x| ^ p ≤ ∫ x : RN n, |w x| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hp
  have hv_int : Integrable v volume := by
    have hsub : v = (ball n r).indicator v := by
      ext x; by_cases hx : x ∈ ball n r
      · rw [indM hx]
      · rw [indNM hx, hv_out x hx]
    rw [hsub, integrable_indicator_iff (bMeas r)]
    have : IsFiniteMeasure (volume.restrict (ball n r)) := bFin r
    exact (hv_mem.restrict (ball n r)).integrable hp_one
  have hw_int : Integrable w volume := by
    have hsub : w = (ball n r).indicator w := by
      ext x; by_cases hx : x ∈ ball n r
      · rw [indM hx]
      · rw [indNM hx, hw_out x hx]
    rw [hsub, integrable_indicator_iff (bMeas r)]
    have : IsFiniteMeasure (volume.restrict (ball n r)) := bFin r
    exact (hw_mem.restrict (ball n r)).integrable hp_one
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by
      dsimp [Function.comp, ε]; push_cast; ring_nf
  have hstep : ∀ j : ℕ, ∫ x : RN n, |dQ k h (mol (ε j) v) x| ^ p ≤ ∫ x : RN n, |mol (ε j) w x| ^ p := fun j => by
    have h1 := dQLpSm hp k hh (molCd (hε_pos j) hv_int)
      (molTs hr (hε_pos j) (le_refl _) hv_out).2
    have hfd : ∀ x, fderiv ℝ (mol (ε j) v) x (Pi.single k 1) = mol (ε j) w x := mollify_fderiv_eq_of_support_ball hr hr1 (hε_pos j) hv_int hv_out hw_out hwd
    simpa [hfd] using h1
  have hlim_R : Tendsto (fun j => ∫ x : RN n, |mol (ε j) w x| ^ p) atTop (𝓝 (∫ x : RN n, |w x| ^ p)) := (tendIntRpow hp
      (fun j => (molCd (hε_pos j) hw_int).continuous.memLp_of_hasCompactSupport
        (molTs hr (hε_pos j) (le_refl _) hw_out).2)
      hw_mem ((molLim hp hw_mem).comp hε_lim)).2
  have hlim_L : Tendsto (fun j => ∫ x : RN n, |dQ k h (mol (ε j) v) x| ^ p)
      atTop (𝓝 (∫ x : RN n, |dQ k h v x| ^ p)) := by
    have hdq_eq : ∀ j, dQ k h (mol (ε j) v) = mol (ε j) (dQ k h v) := fun j => by
      ext x; dsimp [dQ, mol]
      have hi1 : Integrable (fun z => v z * mollifyScaled (ε j) (x + h • Pi.single k 1 - z)) volume := by
        obtain ⟨hcd, hcs, _, _, _⟩ := mollifyScaled_props (n := n) (hε_pos j)
        obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuousOn hcd.continuous.continuousOn
        refine (hv_int.norm.const_mul (max M0 0)).mono'
          (hv_int.aestronglyMeasurable.mul (hcd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
          (aeAll _ fun z => ?_)
        rw [norm_mul, mul_comm]; refine mlmr ?_ (nrmNn _)
        by_cases hz : x + h • Pi.single k 1 - z ∈ tsupport (mollifyScaled (ε j))
        · exact (hM0 _ hz).trans (le_max_left _ _)
        · have h0 : mollifyScaled (ε j) (x + h • Pi.single k 1 - z) = 0 := by
            by_contra hne; exact hz (subTs _ hne)
          rw [h0, norm_zero]; exact le_max_right _ _
      have hi2 : Integrable (fun z => v z * mollifyScaled (ε j) (x - z)) volume := by
        obtain ⟨hcd, hcs, _, _, _⟩ := mollifyScaled_props (n := n) (hε_pos j)
        obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuousOn hcd.continuous.continuousOn
        refine (hv_int.norm.const_mul (max M0 0)).mono'
          (hv_int.aestronglyMeasurable.mul (hcd.continuous.comp (contC.sub contId)).aestronglyMeasurable)
          (aeAll _ fun z => ?_)
        rw [norm_mul, mul_comm]; refine mlmr ?_ (nrmNn _)
        by_cases hz : x - z ∈ tsupport (mollifyScaled (ε j))
        · exact (hM0 _ hz).trans (le_max_left _ _)
        · have h0 : mollifyScaled (ε j) (x - z) = 0 := by by_contra hne; exact hz (subTs _ hne)
          rw [h0, norm_zero]; exact le_max_right _ _
      have hshift : (∫ z : RN n, v z * mollifyScaled (ε j) (x + h • Pi.single k 1 - z)) =
          ∫ z : RN n, v (z + h • Pi.single k 1) * mollifyScaled (ε j) (x - z) := by
        have h1 := integral_add_right_eq_self (μ := volume)
          (fun z : RN n => v z * mollifyScaled (ε j) (x + h • Pi.single k 1 - z)) (h • Pi.single k 1)
        rw [← h1]; congr 1; ext z; congr 2; abel
      rw [hshift, ← intSub (by
        have := hi1.comp_add_right (h • Pi.single k 1)
        refine this.congr (aeAll _ fun z => by dsimp only; congr 2; abel)) hi2, ← integral_div]
      congr 1; ext z; ring
    simp_rw [hdq_eq]
    have hdqv_mem : MemLp (dQ k h v) (ENNReal.ofReal p) volume := by
      have h1 : MemLp (fun x => v (x + h • Pi.single k 1)) (ENNReal.ofReal p) volume := (mlpIff hp_pos).mpr ⟨hv_mem.aestronglyMeasurable.comp_add_right _, (((mlpIff hp_pos).mp hv_mem).2).comp_add_right _⟩
      exact (h1.sub hv_mem).div_const h
    have hdqv_int : Integrable (dQ k h v) volume := ((hv_int.comp_add_right _).sub hv_int).div_const h
    have hdqv_out : ∀ x, x ∉ ball n (r + |h| + 1) → dQ k h v x = 0 := fun x hx => by
      have h1 : x ∉ ball n r := fun hm => hx (bMono hr.le (by linarith [abnn h]) hm)
      have h2 : x + h • Pi.single k 1 ∉ ball n r := fun hm => by
        apply hx
        rw [memB (by positivity : 0 ≤ r + |h| + 1)]
        have hlt : eucNorm (x + h • Pi.single k 1) < r := (memB hr.le).mp hm
        have he1 : eucNorm (h • Pi.single k (1 : ℝ)) = |h| := by
          rw [eN_smul]; unfold eucNorm eucNormSq; simp [Pi.single_apply]
        have hxeq : x = (x + h • Pi.single k 1) - h • Pi.single k 1 := by abel
        calc
          eucNorm x = eucNorm ((x + h • Pi.single k 1) - h • Pi.single k 1) := by rw [← hxeq]
          _ ≤ eucNorm (x + h • Pi.single k 1) + eucNorm (h • Pi.single k 1) := eN_sub _ _
          _ < r + |h| + 1 := by rw [he1]; linarith
      simp [dQ, hv_out _ h1, hv_out _ h2]
    exact (tendIntRpow hp
      (fun j => (molCd (hε_pos j) hdqv_int).continuous.memLp_of_hasCompactSupport
        (molTs (by positivity : 0 < r + |h| + 1) (hε_pos j) (le_refl _) hdqv_out).2)
      hdqv_mem ((molLim hp hdqv_mem).comp hε_lim)).2
  exact le_of_tendsto_of_tendsto' hlim_L hlim_R hstep




/-! ### Section 3: Loomis–Whitney, Sobolev Embedding $W^{1, m} \hookrightarrow L^{m^*}$, and Moser Iteration -/

private lemma lintProdLe {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (g : Fin k → α → ℝ≥0∞), (∀ i, AEMeasurable (g i) μ) → (∫⁻ x, (∏ i : Fin k, g i x) ^ (1 / (k : ℝ)) ∂μ) ≤ (∏ i : Fin k, ∫⁻ x, g i x ∂μ) ^ (1 / (k : ℝ)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro g hg
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · let N : ℝ := (k : ℝ) + 1
      let M : ℝ := (k : ℝ)
      have hM_pos : 0 < M := Nat.cast_pos.mpr hk_pos
      have hN_gt1 : 1 < N := by dsimp [N]; exact_mod_cast (by omega : 1 < k + 1)
      have hN_pos : 0 < N := by linarith
      have hpq : N.HolderConjugate (N / M) := Real.holderConjugate_iff.mpr ⟨hN_gt1, by
        dsimp [N, M]; field_simp [hM_pos.ne', hN_pos.ne']; ring⟩
      have hprod_split : ∀ x, (∏ i : Fin (k + 1), g i x) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
          (g 0 x) ^ (1 / N) * (∏ j : Fin k, g j.succ x) ^ (1 / N) := fun x => by
        rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        have hNcast : ((k + 1 : ℕ) : ℝ) = N := by dsimp [N]; push_cast; rfl
        rw [hNcast]
      simp_rw [hprod_split]
      have hm1 : AEMeasurable (fun x => (g 0 x) ^ (1 / N)) μ := (hg 0).pow_const _
      have hm2 : AEMeasurable (fun x => (∏ j : Fin k, g j.succ x) ^ (1 / N)) μ := by
        have hmp : AEMeasurable (fun x => ∏ j : Fin k, g j.succ x) μ := Finset.aemeasurable_fun_prod Finset.univ fun (j : Fin k) _ => hg j.succ
        exact hmp.pow_const _
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hm1 hm2
      have h1 : (fun x => ((g 0 x) ^ (1 / N)) ^ N) = fun x => g 0 x := by
        ext x; rw [← ENNReal.rpow_mul, one_div_mul_cancel hN_pos.ne', ENNReal.rpow_one]
      have h2 : (fun x => ((∏ j : Fin k, g j.succ x) ^ (1 / N)) ^ (N / M)) =
          fun x => (∏ j : Fin k, g j.succ x) ^ (1 / (k : ℝ)) := by
        ext x
        rw [← ENNReal.rpow_mul]
        congr 1; dsimp [M]; field_simp [hN_pos.ne', hM_pos.ne']
      rw [h1, h2] at hhold
      have hih := ih hk_pos (fun j : Fin k => g j.succ) (fun j : Fin k => hg j.succ)
      have hq_inv : 1 / (N / M) = M / N := by field_simp [hN_pos.ne', hM_pos.ne']
      rw [hq_inv] at hhold
      have hNcast : ((k + 1 : ℕ) : ℝ) = N := by dsimp [N]; push_cast; rfl
      calc
        ∫⁻ x, (g 0 x) ^ (1 / N) * (∏ j : Fin k, g j.succ x) ^ (1 / N) ∂μ
          ≤ (∫⁻ x, g 0 x ∂μ) ^ (1 / N) * (∫⁻ x, (∏ j : Fin k, g j.succ x) ^ (1 / (k : ℝ)) ∂μ) ^ (M / N) := hhold
        _ ≤ (∫⁻ x, g 0 x ∂μ) ^ (1 / N) * ((∏ j : Fin k, ∫⁻ x, g j.succ x ∂μ) ^ (1 / (k : ℝ))) ^ (M / N) := by
            gcongr
        _ = (∫⁻ x, g 0 x ∂μ) ^ (1 / N) * (∏ j : Fin k, ∫⁻ x, g j.succ x ∂μ) ^ (1 / N) := by
            congr 1
            rw [← ENNReal.rpow_mul]
            congr 1; dsimp [M]; field_simp [hM_pos.ne', hN_pos.ne']
        _ = (∏ i : Fin (k + 1), ∫⁻ x, g i x ∂μ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hNcast]
            congr 1; exact (Fin.prod_univ_succ (f := fun i : Fin (k + 1) => ∫⁻ x, g i x ∂μ)).symm

private def insNth {d : ℕ} (i : Fin (d + 1)) (t : ℝ) (y : RN d) : RN (d + 1) := i.insertNth (α := fun _ => ℝ) t y

private def remNth {d : ℕ} (i : Fin (d + 1)) (x : RN (d + 1)) : RN d := i.removeNth (α := fun _ => ℝ) x

private lemma measurable_insNth {d : ℕ} (i : Fin (d + 1)) :
    Measurable (fun p : ℝ × RN d => insNth i p.1 p.2) := by
  have h : (fun p : ℝ × RN d => insNth i p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm := by
    ext ⟨t, y⟩ k; rfl
  rw [h]
  exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.measurable

private lemma measurable_remNth {d : ℕ} (i : Fin (d + 1)) :
    Measurable (remNth i : RN (d + 1) → RN d) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply (i.succAbove j)

private lemma removeNth_succ_insertNth_zero {d : ℕ} (j : Fin (d + 1)) (t : ℝ) (y : RN (d + 1)) :
    remNth j.succ (insNth (0 : Fin (d + 2)) t y) =
      insNth (0 : Fin (d + 1)) t (remNth j y) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · have h0 : j.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
    simp only [remNth, insNth, Fin.removeNth, h0, Fin.insertNth_apply_same]
  · intro m
    have hsa : j.succ.succAbove m.succ = (j.succAbove m).succ := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      split_ifs with h1 h2 h2 <;> simp [Fin.ext_iff] <;> omega
    have h1 : (insNth (0 : Fin (d + 2)) t y) (j.succAbove m).succ = y (j.succAbove m) := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (d + 2)) t y (j.succAbove m)
    have h2 : (insNth (0 : Fin (d + 1)) t (remNth j y)) m.succ = (remNth j y) m := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (d + 1)) t (remNth j y) m
    change (insNth (0 : Fin (d + 2)) t y) (j.succ.succAbove m.succ) =
      (insNth (0 : Fin (d + 1)) t (remNth j y)) m.succ
    rw [hsa, h1, h2]; rfl

private lemma loomW :
    ∀ (n : ℕ) (F : Fin (n + 2) → RN (n + 1) → ℝ≥0∞), (∀ i, Measurable (F i)) → ∫⁻ x : RN (n + 2), (∏ i : Fin (n + 2), F i (remNth i x)) ^ (1 / ((n : ℝ) + 1)) ≤ (∏ i : Fin (n + 2), ∫⁻ y : RN (n + 1), F i y) ^ (1 / ((n : ℝ) + 1)) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    simp only [Nat.cast_zero, zero_add, div_one, ENNReal.rpow_one]
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)
    have hmp_symm := hmp.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)
    have hL : (∫⁻ x : RN 2, ∏ i : Fin 2, F i (remNth i x)) =
        ∫⁻ z : ℝ × RN 1, ∏ i : Fin 2, F i (remNth i (e.symm z)) ∂(volume.prod volume) := by
      have hmeas : Measurable (fun x : RN 2 => ∏ i : Fin 2, F i (remNth i x)) := Finset.measurable_prod Finset.univ fun i _ => (hF i).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
      rw [← hmp_symm.lintegral_comp hmeas]; rfl
    rw [hL]
    have hsimp : (fun z : ℝ × RN 1 => ∏ i : Fin 2, F i (remNth i (e.symm z))) =
        fun z : ℝ × RN 1 => F 1 (fun _ : Fin 1 => z.1) * F 0 z.2 := by
      ext ⟨t, y⟩
      rw [Fin.prod_univ_two, mul_comm]
      have h0 : remNth (0 : Fin 2) (e.symm (t, y)) = y := by
        ext j; fin_cases j; simp [e, remNth, Fin.removeNth]
      have h1 : remNth (1 : Fin 2) (e.symm (t, y)) = fun _ : Fin 1 => t := by
        ext j; fin_cases j; simp [e, remNth, Fin.removeNth, Fin.succAbove]
      rw [h0, h1]
    rw [hsimp]
    have hF1m : Measurable (fun t : ℝ => F 1 (fun _ : Fin 1 => t)) := (hF 1).comp (measurable_pi_lambda _ fun _ => measurable_id)
    rw [MeasureTheory.lintegral_prod_mul hF1m.aemeasurable (hF 0).aemeasurable]
    rw [Fin.prod_univ_two, mul_comm]
    have hmp1 : MeasurePreserving (fun t : ℝ => (fun _ : Fin 1 => t)) volume (volume : Measure (RN 1)) := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    rw [← hmp1.lintegral_comp (hF 1)]
  | succ n ih =>
    intro F hF
    let N : ℝ := (n : ℝ) + 2
    let M : ℝ := (n : ℝ) + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hN_gt1 : 1 < N := by dsimp [N]; linarith
    have hN_pos : 0 < N := by linarith
    have hexp_eq : 1 / ((↑(n + 1) : ℝ) + 1) = 1 / N := by dsimp [N]; push_cast; ring
    rw [hexp_eq]
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 3) => ℝ) (0 : Fin (n + 3))).symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) => ℝ) (0 : Fin (n + 3))
    have hmeas_int : Measurable (fun x : RN (n + 3) => (∏ i : Fin (n + 3), F i (remNth i x)) ^ (1 / N)) := (Finset.measurable_prod Finset.univ fun i _ =>
        (hF i).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)).pow_const _
    rw [← hmp.lintegral_comp hmeas_int]
    have he_val : ∀ z : ℝ × RN (n + 2), (∏ i : Fin (n + 3), F i (remNth i (e.symm z))) ^ (1 / N) =
        (F 0 z.2) ^ (1 / N) * (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) z.1 (remNth j z.2))) ^ (1 / N) := by
      rintro ⟨t, y⟩
      rw [Fin.prod_univ_succ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have h0 : remNth (0 : Fin (n + 3)) (e.symm (t, y)) = y := by
        ext j
        change (insNth (0 : Fin (n + 3)) t y) ((0 : Fin (n + 3)).succAbove j) = y j
        simp [insNth]
      have hsucc : ∀ j : Fin (n + 2), remNth j.succ (e.symm (t, y)) = insNth (0 : Fin (n + 2)) t (remNth j y) := fun j =>
        removeNth_succ_insertNth_zero j t y
      rw [h0]
      simp_rw [hsucc]
    change ∫⁻ z : ℝ × RN (n + 2), (∏ i : Fin (n + 3), F i (remNth i (e.symm z))) ^ (1 / N) ∂(volume.prod volume) ≤ _
    simp_rw [he_val]
    have hmeas_prod : Measurable (fun z : ℝ × RN (n + 2) =>
        (F 0 z.2) ^ (1 / N) * (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) z.1 (remNth j z.2))) ^ (1 / N)) := by
      have hm1 : Measurable (fun z : ℝ × RN (n + 2) => (F 0 z.2) ^ (1 / N)) := ((hF 0).comp measurable_snd).pow_const _
      have hm2 : Measurable (fun z : ℝ × RN (n + 2) =>
          (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) z.1 (remNth j z.2))) ^ (1 / N)) := by
        refine (Finset.measurable_prod Finset.univ fun j _ => ?_).pow_const _
        have hins : Measurable (fun z : ℝ × RN (n + 2) => insNth (0 : Fin (n + 2)) z.1 (remNth j z.2)) := (measurable_insNth (0 : Fin (n + 2))).comp (measurable_fst.prodMk ((measurable_remNth j).comp measurable_snd))
        exact (hF j.succ).comp hins
      exact hm1.mul hm2
    rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
    have hpull : ∀ y : RN (n + 2), (∫⁻ t : ℝ, (F 0 y) ^ (1 / N) * (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y))) ^ (1 / N)) =
        (F 0 y) ^ (1 / N) * ∫⁻ t : ℝ, (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y))) ^ (1 / N) :=
      fun y => lintegral_const_mul _ (by
        refine (Finset.measurable_prod Finset.univ fun j _ => ?_).pow_const _
        have hins : Measurable (fun t : ℝ => insNth (0 : Fin (n + 2)) t (remNth j y)) := (measurable_insNth (0 : Fin (n + 2))).comp (measurable_id.prodMk measurable_const)
        exact (hF j.succ).comp hins)
    simp_rw [hpull]
    let H : Fin (n + 2) → RN (n + 1) → ℝ≥0∞ :=
      fun j z => ∫⁻ t : ℝ, F j.succ (insNth (0 : Fin (n + 2)) t z)
    have hH_meas : ∀ j : Fin (n + 2), Measurable (H j) := fun j => by
      have hm : Measurable (fun p : RN (n + 1) × ℝ => F j.succ (insNth (0 : Fin (n + 2)) p.2 p.1)) := (hF j.succ).comp ((measurable_insNth (0 : Fin (n + 2))).comp (measurable_snd.prodMk measurable_fst))
      exact hm.lintegral_prod_right'
    have hinner : ∀ y : RN (n + 2), (∫⁻ t : ℝ, (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y))) ^ (1 / N)) ≤ (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / N) := fun y => by
      have hNcast : ((n + 2 : ℕ) : ℝ) = N := by push_cast; rfl
      rw [← hNcast]
      exact lintProdLe volume (n + 2) (by omega)
        (fun j t => F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y)))
        (fun j => ((hF j.succ).comp ((measurable_insNth (0 : Fin (n + 2))).comp
          (measurable_id.prodMk measurable_const))).aemeasurable)
    have hstep1 : (∫⁻ y : RN (n + 2), (F 0 y) ^ (1 / N) * ∫⁻ t : ℝ, (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y))) ^ (1 / N)) ≤ ∫⁻ y : RN (n + 2), (F 0 y) ^ (1 / N) * (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / N) :=
      lintegral_mono fun y => by gcongr; exact hinner y
    have hpq : N.HolderConjugate (N / M) := Real.holderConjugate_iff.mpr ⟨hN_gt1, by
      dsimp [N, M]; field_simp [hM_pos.ne', hN_pos.ne']; ring⟩
    have hH_prod_m : AEMeasurable (fun y : RN (n + 2) => (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / N)) volume := ((Finset.measurable_prod Finset.univ fun j _ =>
        (hH_meas j).comp (measurable_pi_lambda _ fun m => measurable_pi_apply _)).pow_const _).aemeasurable
    have hstep2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq ((hF 0).pow_const (1 / N)).aemeasurable hH_prod_m
    have hpow1 : (fun y : RN (n + 2) => ((F 0 y) ^ (1 / N)) ^ N) = fun y => F 0 y := by
      ext y; rw [← ENNReal.rpow_mul, one_div_mul_cancel hN_pos.ne', ENNReal.rpow_one]
    have hpow2 : (fun y : RN (n + 2) => ((∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / N)) ^ (N / M)) =
        fun y => (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / ((n : ℝ) + 1)) := by
      ext y; rw [← ENNReal.rpow_mul]; congr 1; dsimp [M]; field_simp [hN_pos.ne', hM_pos.ne']
    rw [hpow1, hpow2] at hstep2
    have hq_inv : 1 / (N / M) = M / N := by field_simp [hN_pos.ne', hM_pos.ne']
    rw [hq_inv] at hstep2
    have hih_H := ih H hH_meas
    have hH_int_eq : ∀ j : Fin (n + 2), (∫⁻ z : RN (n + 1), H j z) = ∫⁻ w : RN (n + 2), F j.succ w := by
      intro j
      dsimp [H]
      have hmp' := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (0 : Fin (n + 2))).symm
      rw [← hmp'.lintegral_comp (hF j.succ)]
      have hm : Measurable (fun p : ℝ × RN (n + 1) => F j.succ (insNth (0 : Fin (n + 2)) p.1 p.2)) := (hF j.succ).comp (measurable_insNth (0 : Fin (n + 2)))
      exact (lintegral_prod_symm (fun p : ℝ × RN (n + 1) => F j.succ (insNth (0 : Fin (n + 2)) p.1 p.2)) hm.aemeasurable).symm
    calc
      ∫⁻ y : RN (n + 2), (F 0 y) ^ (1 / N) * ∫⁻ t : ℝ, (∏ j : Fin (n + 2), F j.succ (insNth (0 : Fin (n + 2)) t (remNth j y))) ^ (1 / N)
        ≤ ∫⁻ y : RN (n + 2), (F 0 y) ^ (1 / N) * (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / N) := hstep1
      _ ≤ (∫⁻ y : RN (n + 2), F 0 y) ^ (1 / N) * (∫⁻ y : RN (n + 2), (∏ j : Fin (n + 2), H j (remNth j y)) ^ (1 / ((n : ℝ) + 1))) ^ (M / N) := hstep2
      _ ≤ (∫⁻ y : RN (n + 2), F 0 y) ^ (1 / N) * ((∏ j : Fin (n + 2), ∫⁻ z : RN (n + 1), H j z) ^ (1 / ((n : ℝ) + 1))) ^ (M / N) := by
          gcongr
      _ = (∫⁻ y : RN (n + 2), F 0 y) ^ (1 / N) * (∏ j : Fin (n + 2), ∫⁻ w : RN (n + 2), F j.succ w) ^ (1 / N) := by
          congr 1
          simp_rw [hH_int_eq]
          rw [← ENNReal.rpow_mul]; congr 1; dsimp [M]; field_simp [hM_pos.ne', hN_pos.ne']
      _ = (∏ i : Fin (n + 3), ∫⁻ w : RN (n + 2), F i w) ^ (1 / N) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          congr 1; exact (Fin.prod_univ_succ (f := fun i : Fin (n + 3) => ∫⁻ w : RN (n + 2), F i w)).symm

private lemma sobolev_W11_pt_bound {n : ℕ} {f : RN (n + 2) → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f)
    (x : RN (n + 2)) (i : Fin (n + 2)) :
    ENNReal.ofReal |f x| ≤ ∫⁻ s : ℝ, ENNReal.ofReal |fderiv ℝ f (insNth i s (remNth i x)) (Pi.single i 1)| := by
  have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ f z (Pi.single i 1)) := cdFd1 hf_cd i
  obtain ⟨R0, hR0⟩ := hf_cs.isBounded.subset_closedBall (0 : RN (n + 2))
  let R : ℝ := max R0 0 + 1
  have hf_zero_far : ∀ z : RN (n + 2), R ≤ |z i| → f z = 0 := by
    intro z hi
    by_contra hne
    have hz : z ∈ Metric.closedBall (0 : RN (n + 2)) R0 := hR0 (subTs f hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hnorm : |z i| ≤ ‖z‖ := by simpa [rnabs] using norm_le_pi_norm z i
    dsimp [R] at hi
    linarith [le_max_left R0 0]
  let y : RN (n + 1) := remNth i x
  let a : ℝ := -(R + |x i| + 1)
  have ha_le : a ≤ x i := by dsimp [a, R]; linarith [neg_abs_le (x i), le_max_right R0 0]
  have ha_zero : f (insNth i a y) = 0 := by
    refine hf_zero_far _ ?_
    simp only [insNth, Fin.insertNth_apply_same]
    rw [abs_of_neg (by dsimp [a, R]; linarith [abnn (x i), le_max_right R0 0])]
    dsimp [a, R]; linarith [abnn (x i), le_max_right R0 0]
  have hγ_eq : ∀ t : ℝ, insNth i t y = insNth i 0 y + t • Pi.single i (1 : ℝ) := fun t => by
    ext k
    by_cases hk : k = i
    · subst hk; simp [insNth]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [insNth, Fin.insertNth_apply_succAbove]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => insNth i t y) (Pi.single i (1 : ℝ)) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => insNth i 0 y + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) s := by
      simpa using ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ))).const_add (insNth i 0 y)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
  have hd_f : ∀ s : ℝ, HasDerivAt (fun t => f (insNth i t y))
      (fderiv ℝ f (insNth i s y) (Pi.single i 1)) s := fun s =>
    (hf_cd.differentiable (by simp) (insNth i s y)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hcont_d : Continuous (fun s : ℝ => fderiv ℝ f (insNth i s y) (Pi.single i 1)) := by
    have hγ_c : Continuous (fun s : ℝ => insNth i s y) := continuous_iff_continuousAt.mpr fun s => (hγ_deriv s).continuousAt
    exact hfd_cd.continuous.comp hγ_c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x i)
    (fun s _ => hd_f s) (hcont_d.intervalIntegrable a (x i))
  have hxeq : insNth i (x i) y = x := Fin.insertNth_self_removeNth (α := fun _ => ℝ) i x
  rw [hxeq, ha_zero, sub_zero, intervalIntegral.integral_of_le ha_le] at hftc
  have habs : |f x| ≤ ∫ s in Set.Ioc a (x i), |fderiv ℝ f (insNth i s y) (Pi.single i 1)| := by
    rw [← hftc]
    simpa [rnabs] using norm_integral_le_integral_norm (fun s => fderiv ℝ f (insNth i s y) (Pi.single i 1))
  have hi_loc : IntegrableOn (fun s => |fderiv ℝ f (insNth i s y) (Pi.single i 1)|) (Set.Ioc a (x i)) volume := (hcont_d.abs.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc
    ENNReal.ofReal |f x|
      ≤ ENNReal.ofReal (∫ s in Set.Ioc a (x i), |fderiv ℝ f (insNth i s y) (Pi.single i 1)|) := ofRLe habs
    _ = ∫⁻ s in Set.Ioc a (x i), ENNReal.ofReal |fderiv ℝ f (insNth i s y) (Pi.single i 1)| := ofReal_integral_eq_lintegral_ofReal hi_loc (aeAll _ fun _ => abnn _)
    _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal |fderiv ℝ f (insNth i s y) (Pi.single i 1)| := setLIntegral_le_lintegral _ _

private lemma sobW11Sm {n : ℕ} {f : RN (n + 2) → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ x : RN (n + 2), |f x| ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ (∑ i : Fin (n + 2), ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)|) ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  let d : ℝ := (n : ℝ) + 2
  let dm1 : ℝ := (n : ℝ) + 1
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hdm1_pos : 0 < dm1 := by dsimp [dm1]; positivity
  have hfd_cd : ∀ i : Fin (n + 2), ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x (Pi.single i 1)) :=
    fun i => cdFd1 hf_cd i
  have hfd_cs : ∀ i : Fin (n + 2), HasCompactSupport (fun x => fderiv ℝ f x (Pi.single i 1)) := fun i =>
    hcsSub hf_cs ((subTs _).trans (tsFd1Sub f i))
  let F : Fin (n + 2) → RN (n + 1) → ℝ≥0∞ := fun i y =>
    ∫⁻ s : ℝ, ENNReal.ofReal |fderiv ℝ f (insNth i s y) (Pi.single i 1)|
  have hF_meas : ∀ i : Fin (n + 2), Measurable (F i) := fun i => by
    have hm : Measurable (fun p : RN (n + 1) × ℝ =>
        ENNReal.ofReal |fderiv ℝ f (insNth i p.2 p.1) (Pi.single i 1)|) :=
      ENNReal.measurable_ofReal.comp (((hfd_cd i).continuous.abs.measurable).comp
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm.measurable.comp
          (measurable_snd.prodMk measurable_fst)))
    exact hm.lintegral_prod_right'
  have hpt_prod : ∀ x : RN (n + 2), ENNReal.ofReal (|f x| ^ (d / dm1)) ≤ (∏ i : Fin (n + 2), F i (remNth i x)) ^ (1 / dm1) := fun x => by
    have h1 : ENNReal.ofReal |f x| ^ (n + 2) ≤ ∏ i : Fin (n + 2), F i (remNth i x) := by
      calc
        ENNReal.ofReal |f x| ^ (n + 2)
          = ∏ _i : Fin (n + 2), ENNReal.ofReal |f x| := by simp
        _ ≤ ∏ i : Fin (n + 2), F i (remNth i x) := Finset.prod_le_prod' fun i _ => sobolev_W11_pt_bound hf_cd hf_cs x i
    calc
      ENNReal.ofReal (|f x| ^ (d / dm1))
        = (ENNReal.ofReal |f x|) ^ (d / dm1) := (ENNReal.ofReal_rpow_of_nonneg (abnn _) (by positivity)).symm
      _ = (ENNReal.ofReal |f x| ^ (n + 2)) ^ (1 / dm1) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1
          dsimp [d]; push_cast; ring
      _ ≤ (∏ i : Fin (n + 2), F i (remNth i x)) ^ (1 / dm1) := ENNReal.rpow_le_rpow h1 (by positivity)
  have hlw := loomW n F hF_meas
  have hF_int : ∀ i : Fin (n + 2), (∫⁻ y : RN (n + 1), F i y) = ENNReal.ofReal (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)|) := by
    intro i
    dsimp [F]
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
    have hmeas_fd : Measurable (fun x : RN (n + 2) => ENNReal.ofReal |fderiv ℝ f x (Pi.single i 1)|) := ENNReal.measurable_ofReal.comp (hfd_cd i).continuous.abs.measurable
    have hm_prod : Measurable (fun p : ℝ × RN (n + 1) =>
        ENNReal.ofReal |fderiv ℝ f (insNth i p.1 p.2) (Pi.single i 1)|) :=
      hmeas_fd.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm.measurable
    have h1 : (∫⁻ y : RN (n + 1), ∫⁻ s : ℝ, ENNReal.ofReal |fderiv ℝ f (insNth i s y) (Pi.single i 1)|) =
        ∫⁻ x : RN (n + 2), ENNReal.ofReal |fderiv ℝ f x (Pi.single i 1)| := by
      rw [← lintegral_prod_symm _ hm_prod.aemeasurable]
      exact hmp.lintegral_comp hmeas_fd
    rw [h1]
    have hi : Integrable (fun x : RN (n + 2) => |fderiv ℝ f x (Pi.single i 1)|) volume := (hfd_cd i).continuous.abs.integrable_of_hasCompactSupport
        ((hfd_cs i).comp_left (g := abs) abs_zero)
    exact (ofReal_integral_eq_lintegral_ofReal hi (aeAll _ fun _ => abnn _)).symm
  have hL_int : Integrable (fun x : RN (n + 2) => |f x| ^ (d / dm1)) volume := (hf_cd.continuous.abs.rpow_const (fun _ => Or.inr (by positivity))).integrable_of_hasCompactSupport
      (hf_cs.comp_left (g := fun t : ℝ => |t| ^ (d / dm1)) (by simp [rp0 (by positivity : d / dm1 ≠ 0)]))
  have hS_nn : 0 ≤ ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)| := Finset.sum_nonneg fun _ _ => intnn fun _ => abnn _
  have hle_e : ENNReal.ofReal (∫ x : RN (n + 2), |f x| ^ (d / dm1)) ≤ ENNReal.ofReal ((∑ i : Fin (n + 2), ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)|) ^ (d / dm1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hL_int (aeAll _ fun _ => rpn (abnn _) _)]
    calc
      ∫⁻ x : RN (n + 2), ENNReal.ofReal (|f x| ^ (d / dm1))
        ≤ ∫⁻ x : RN (n + 2), (∏ i : Fin (n + 2), F i (remNth i x)) ^ (1 / dm1) := lintegral_mono hpt_prod
      _ ≤ (∏ i : Fin (n + 2), ∫⁻ y : RN (n + 1), F i y) ^ (1 / dm1) := hlw
      _ = (∏ i : Fin (n + 2), ENNReal.ofReal (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)|)) ^ (1 / dm1) := by
          simp_rw [hF_int]
      _ ≤ (∏ _i : Fin (n + 2), ENNReal.ofReal (∑ j : Fin (n + 2), ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single j 1)|)) ^ (1 / dm1) := by
          refine ENNReal.rpow_le_rpow (Finset.prod_le_prod' fun i _ => ofRLe ?_) (by positivity)
          exact Finset.single_le_sum (f := fun j : Fin (n + 2) => ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single j 1)|)
            (fun _ _ => intnn fun _ => abnn _) (Finset.mem_univ i)
      _ = ENNReal.ofReal ((∑ j : Fin (n + 2), ∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single j 1)|) ^ (d / dm1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hS_nn (by positivity)]
          congr 2; dsimp [d]; push_cast; ring
  exact (ENNReal.ofReal_le_ofReal_iff (rpn hS_nn _)).mp hle_e

private lemma sobW1mPow {n : ℕ} {s : ℝ} (hs_gt1 : 1 < s)
    {f : RN (n + 2) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ x : RN (n + 2), |f x| ^ (s * (((n : ℝ) + 2) / ((n : ℝ) + 1))) ≤ (s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)|) ^
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  let d : ℝ := (n : ℝ) + 2
  let dm1 : ℝ := (n : ℝ) + 1
  have hs_pos : 0 < s := by linarith
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hdm1_pos : 0 < dm1 := by dsimp [dm1]; positivity
  let Fδ : ℝ → RN (n + 2) → ℝ := fun δ x => ((f x) ^ 2 + δ ^ 2) ^ (s / 2) - δ ^ s
  have hFδ_cd : ∀ δ : ℝ, 0 < δ → ContDiff ℝ (⊤ : ℕ∞) (Fδ δ) := fun δ hδ => by
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x) ^ 2 + δ ^ 2) := (hf_cd.pow 2).add contDiff_const
    have hne : ∀ x, (f x) ^ 2 + δ ^ 2 ≠ 0 := fun x => by positivity
    exact (hbase.rpow_const_of_ne hne).sub contDiff_const
  have hFδ_cs : ∀ δ : ℝ, 0 < δ → HasCompactSupport (Fδ δ) := fun δ hδ => by
    refine hcsSub hf_cs fun x hx => ?_
    rw [Function.mem_support] at hx
    refine subTs f fun h0 => hx ?_
    dsimp [Fδ]; rw [h0, zero_pow two_ne_zero, zero_add, ← rpNat, ← rpMul hδ.le]
    have : ((2 : ℕ) : ℝ) * (s / 2) = s := by push_cast; ring
    rw [this, sub_self]
  have hFδ_fderiv : ∀ (δ : ℝ) (_ : 0 < δ) (x : RN (n + 2)) (i : Fin (n + 2)), fderiv ℝ (Fδ δ) x (Pi.single i 1) =
        s * ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1) * f x * fderiv ℝ f x (Pi.single i 1) := by
    intro δ hδ x i
    have hpos : 0 < (f x) ^ 2 + δ ^ 2 := by positivity
    have h1 : HasFDerivAt (fun y => (f y) ^ 2 + δ ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
      have hsq : HasFDerivAt (fun y => (f y) ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
        have hf' := (hf_cd.differentiable (by simp) x).hasFDerivAt
        have hmul := hf'.mul hf'
        have hpow : (fun y => (f y) ^ 2) = f * f := by ext y; simp [sq]
        rw [hpow, two_mul, add_smul]
        exact hmul
      simpa using hsq.add_const (δ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ (s / 2)) ((s / 2) * ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1)) ((f x) ^ 2 + δ ^ 2) := Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have h3 : HasFDerivAt (Fδ δ) (((s / 2) * ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1)) • ((2 * f x) • fderiv ℝ f x)) x := by
      simpa [Fδ] using (h2.comp_hasFDerivAt x h1).sub_const (δ ^ s)
    rw [h3.fderiv]; simp; ring
  have hstep_δ : ∀ δ : ℝ, 0 < δ → ∫ x : RN (n + 2), |Fδ δ x| ^ (d / dm1) ≤ (s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), ((f x) ^ 2 + δ ^ 2) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|) ^ (d / dm1) := by
    intro δ hδ
    have h1 := sobW11Sm (hFδ_cd δ hδ) (hFδ_cs δ hδ)
    refine h1.trans (rple (Finset.sum_nonneg fun _ _ => intnn fun _ => abnn _) ?_ (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← intCMul]
    have hi_L : Integrable (fun x => |fderiv ℝ (Fδ δ) x (Pi.single i 1)|) volume := (cdFd1 (hFδ_cd δ hδ) i).continuous.abs.integrable_of_hasCompactSupport
        ((hcsSub (hFδ_cs δ hδ)
          ((subTs _).trans (tsFd1Sub _ i))).comp_left (g := abs) abs_zero)
    have hi_R : Integrable (fun x => s * (((f x) ^ 2 + δ ^ 2) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|)) volume := by
      have hfd_cs : HasCompactSupport (fun x => fderiv ℝ f x (Pi.single i 1)) := hcsSub hf_cs ((subTs _).trans (tsFd1Sub f i))
      have hcont : Continuous (fun x => s * (((f x) ^ 2 + δ ^ 2) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|)) := contC.mul ((((hf_cd.continuous.pow 2).add contC).rpow_const
          (fun _ => Or.inr (by linarith))).mul (cdFd1 hf_cd i).continuous.abs)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine hcsSub hfd_cs fun x hx => ?_
      rw [Function.mem_support] at hx; refine subTs _ fun h0 => hx ?_; simp [h0]
    refine intMono hi_L hi_R fun x => ?_
    rw [hFδ_fderiv δ hδ x i, abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (f x) ^ 2 + δ ^ 2) _)]
    have hfx_le : |f x| ≤ ((f x) ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc
        |f x| = Real.sqrt ((f x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((f x) ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sqnn δ])
    have hpow_mul : ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1) * ((f x) ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) =
        ((f x) ^ 2 + δ ^ 2) ^ ((s - 1) / 2) := by
      rw [← rpAdd (by positivity : 0 < (f x) ^ 2 + δ ^ 2)]; congr 1; ring
    calc
      s * ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1) * |f x| * |fderiv ℝ f x (Pi.single i 1)|
        ≤ s * ((f x) ^ 2 + δ ^ 2) ^ (s / 2 - 1) * ((f x) ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) * |fderiv ℝ f x (Pi.single i 1)| := by
          gcongr
      _ = s * (((f x) ^ 2 + δ ^ 2) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|) := by
          rw [mul_assoc s, hpow_mul, mul_assoc]
  let δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδs_pos : ∀ k, 0 < δs k := fun k => by dsimp [δs]; positivity
  have hδs_le1 : ∀ k, δs k ≤ 1 := fun k => by
    dsimp [δs]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδs_lim : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  let Mf : ℝ := max M0 0
  have hf_bd : ∀ x, |f x| ≤ Mf := fun x => by
    by_cases hx : x ∈ tsupport f
    · exact (rnabs (f x) ▸ hM0 x hx).trans (le_max_left _ _)
    · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
      rw [h0, abs_zero]; exact le_max_right _ _
  have hlim_L : Tendsto (fun k => ∫ x : RN (n + 2), |Fδ (δs k) x| ^ (d / dm1)) atTop
      (𝓝 (∫ x : RN (n + 2), |f x| ^ (s * (d / dm1)))) := by
    let B : ℝ := ((Mf ^ 2 + 1) ^ (s / 2) + 1) ^ (d / dm1)
    let bound : RN (n + 2) → ℝ := (tsupport f).indicator (fun _ => B)
    have hbound_int : Integrable bound volume := (integrableOn_const hf_cs.measure_lt_top.ne).integrable_indicator hf_cs.isClosed.measurableSet
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => ((hFδ_cd (δs k) (hδs_pos k)).continuous.abs.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable)
      hbound_int (fun k => aeAll _ fun x => ?_) (aeAll _ fun x => ?_)
    · rw [rnn (rpn (abnn _) _)]
      dsimp only [bound]
      by_cases hx : x ∈ tsupport f
      · rw [indM hx]
        refine rple (abnn _) ?_ (by positivity)
        dsimp [Fδ]
        have h1 : |((f x) ^ 2 + (δs k) ^ 2) ^ (s / 2) - (δs k) ^ s| ≤ ((f x) ^ 2 + (δs k) ^ 2) ^ (s / 2) + (δs k) ^ s := by
          have := abs_sub (((f x) ^ 2 + (δs k) ^ 2) ^ (s / 2)) ((δs k) ^ s)
          rwa [abOfNn (rpn (by positivity) _), abOfNn (rpn (hδs_pos k).le _)] at this
        have h2 : ((f x) ^ 2 + (δs k) ^ 2) ^ (s / 2) ≤ (Mf ^ 2 + 1) ^ (s / 2) := by
          refine rple (by positivity) ?_ (by positivity)
          have hfx2 : (f x) ^ 2 ≤ Mf ^ 2 := by nlinarith [hf_bd x, abnn (f x), sq_abs (f x)]
          have hδ2 : (δs k) ^ 2 ≤ 1 := by nlinarith [hδs_pos k, hδs_le1 k]
          linarith
        have h3 : (δs k) ^ s ≤ 1 := Real.rpow_le_one (hδs_pos k).le (hδs_le1 k) hs_pos.le
        linarith
      · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
        rw [indNM hx]
        have hF0 : Fδ (δs k) x = 0 := by
          dsimp [Fδ]; rw [h0, zero_pow two_ne_zero, zero_add, ← rpNat, ← rpMul (hδs_pos k).le]
          have : ((2 : ℕ) : ℝ) * (s / 2) = s := by push_cast; ring
          rw [this, sub_self]
        rw [hF0, abs_zero, rp0 (by positivity)]
    · have hbase_lim : Tendsto (fun k => (f x) ^ 2 + (δs k) ^ 2) atTop (𝓝 ((f x) ^ 2 + 0 ^ 2)) := tConst.add (hδs_lim.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at hbase_lim
      have hterm1 : Tendsto (fun k => ((f x) ^ 2 + (δs k) ^ 2) ^ (s / 2)) atTop (𝓝 (((f x) ^ 2) ^ (s / 2))) := ((Real.continuous_rpow_const (by positivity : 0 ≤ s / 2)).continuousAt.tendsto).comp hbase_lim
      have hterm2 : Tendsto (fun k => (δs k) ^ s) atTop (𝓝 ((0 : ℝ) ^ s)) := ((Real.continuous_rpow_const hs_pos.le).continuousAt.tendsto).comp hδs_lim
      rw [rp0 hs_pos.ne'] at hterm2
      have hFlim : Tendsto (fun k => Fδ (δs k) x) atTop (𝓝 (((f x) ^ 2) ^ (s / 2))) := by
        simpa [Fδ] using hterm1.sub hterm2
      have hsq_rpow : ((f x) ^ 2) ^ (s / 2) = |f x| ^ s := by
        rw [← sq_abs, ← rpNat, ← rpMul (abnn _)]
        congr 1; push_cast; ring
      rw [hsq_rpow] at hFlim
      have habs_lim : Tendsto (fun k => |Fδ (δs k) x| ^ (d / dm1)) atTop (𝓝 ((|(|f x| ^ s)|) ^ (d / dm1))) := (((Real.continuous_rpow_const (by positivity : 0 ≤ d / dm1)).comp continuous_abs).continuousAt.tendsto).comp hFlim
      have hms_eq : |(|f x| ^ s)| ^ (d / dm1) = |f x| ^ (s * (d / dm1)) := by
        rw [abOfNn (rpn (abnn _) _), ← rpMul (abnn _)]
      rwa [hms_eq] at habs_lim
  have hlim_R : Tendsto (fun k => (s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), ((f x) ^ 2 + (δs k) ^ 2) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|) ^ (d / dm1))
      atTop (𝓝 ((s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)|) ^ (d / dm1))) := by
    refine ((Real.continuous_rpow_const (by positivity : 0 ≤ d / dm1)).continuousAt.tendsto).comp ?_
    refine Tendsto.const_mul s (tendFsum _ fun i _ => ?_)
    have hfd_cs : HasCompactSupport (fun x => fderiv ℝ f x (Pi.single i 1)) := hcsSub hf_cs ((subTs _).trans (tsFd1Sub f i))
    let boundR : RN (n + 2) → ℝ := fun x => (Mf ^ 2 + 1) ^ ((s - 1) / 2) * |fderiv ℝ f x (Pi.single i 1)|
    have hbound_int : Integrable boundR volume := ((cdFd1 hf_cd i).continuous.abs.integrable_of_hasCompactSupport
        (hfd_cs.comp_left (g := abs) abs_zero)).const_mul _
    refine tendsto_integral_of_dominated_convergence boundR
      (fun k => ((((hf_cd.continuous.pow 2).add contC).rpow_const
        (fun _ => Or.inr (by linarith))).mul (cdFd1 hf_cd i).continuous.abs).aestronglyMeasurable)
      hbound_int (fun k => aeAll _ fun x => ?_) (aeAll _ fun x => ?_)
    · rw [rnn (mnn (rpn (by positivity) _) (abnn _))]
      refine mlmr (rple (by positivity) ?_ (by linarith)) (abnn _)
      have hfx2 : (f x) ^ 2 ≤ Mf ^ 2 := by nlinarith [hf_bd x, abnn (f x), sq_abs (f x)]
      have hδ2 : (δs k) ^ 2 ≤ 1 := by nlinarith [hδs_pos k, hδs_le1 k]
      linarith
    · have hbase_lim : Tendsto (fun k => (f x) ^ 2 + (δs k) ^ 2) atTop (𝓝 ((f x) ^ 2)) := by
        simpa using tConst.add (hδs_lim.pow 2)
      have hterm := ((Real.continuous_rpow_const (by linarith : 0 ≤ (s - 1) / 2)).continuousAt.tendsto).comp hbase_lim
      have hsq : ((f x) ^ 2) ^ ((s - 1) / 2) = |f x| ^ (s - 1) := by
        rw [← sq_abs, ← rpNat, ← rpMul (abnn _)]
        congr 1; push_cast; ring
      rw [hsq] at hterm
      exact hterm.mul tConst
  exact le_of_tendsto_of_tendsto' hlim_L hlim_R fun k => hstep_δ (δs k) (hδs_pos k)

private lemma sobW1mSm {n : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    {f : RN (n + 2) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f) :
    (∫ x : RN (n + 2), |f x| ^ ((((n : ℝ) + 2) * m) / (((n : ℝ) + 2) - m))) ^
        ((((n : ℝ) + 2) - m) / (((n : ℝ) + 2) * m)) ≤
      (m * ((n : ℝ) + 1) / (((n : ℝ) + 2) - m)) * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)| ^ m) ^ (1 / m) := by
  let d : ℝ := (n : ℝ) + 2
  let dm1 : ℝ := (n : ℝ) + 1
  let ms : ℝ := d * m / (d - m)
  let s : ℝ := m * dm1 / (d - m)
  have hd_ge2 : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < dm1 := by dsimp [dm1]; positivity
  have hdm_pos : 0 < d - m := by linarith
  have hm_pos : 0 < m := by linarith
  have hms_pos : 0 < ms := by dsimp [ms]; positivity
  have hs_gt1 : 1 < s := by
    dsimp [s, d, dm1]
    rw [one_lt_div hdm_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_pos : 0 < s := by linarith
  have hsob_pow : ∫ x : RN (n + 2), |f x| ^ ms ≤ (s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)|) ^ (d / dm1) := by
    have h := sobW1mPow hs_gt1 hf_cd hf_cs
    have hexp : s * (((n : ℝ) + 2) / ((n : ℝ) + 1)) = ms := by
      dsimp [s, ms, d, dm1]; field_simp [hdm1_pos.ne', hdm_pos.ne']
    rwa [hexp] at h
  have hsob1 : (∫ x : RN (n + 2), |f x| ^ ms) ^ (dm1 / d) ≤ s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)| := by
    have hR_nn : 0 ≤ s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)| := mnn hs_pos.le (Finset.sum_nonneg fun _ _ =>
        intnn fun _ => mnn (rpn (abnn _) _) (abnn _))
    have h1 := rple (intnn fun _ => rpn (abnn _) _) hsob_pow (by positivity : 0 ≤ dm1 / d)
    rwa [← rpMul hR_nn, div_mul_div_cancel₀ hdm1_pos.ne', div_self hd_pos.ne', rp1] at h1
  have hq_conj : (m / (m - 1)).HolderConjugate m := (Real.holderConjugate_iff.mpr ⟨hm1, by
    field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩).symm
  have hholder_i : ∀ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)| ≤ (∫ x : RN (n + 2), |f x| ^ ms) ^ ((m - 1) / m) * (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)| ^ m) ^ (1 / m) := by
    intro i
    have hfd_cs : HasCompactSupport (fun x => fderiv ℝ f x (Pi.single i 1)) := hcsSub hf_cs ((subTs _).trans (tsFd1Sub f i))
    have hu_pow : (fun x => |(|f x| ^ (s - 1))| ^ (m / (m - 1))) = fun x => |f x| ^ ms := by
      ext x
      rw [abOfNn (rpn (abnn _) _), ← rpMul (abnn _)]
      congr 1; dsimp [s, ms, d, dm1]
      field_simp [show m - 1 ≠ 0 by linarith, show (n : ℝ) + 2 - m ≠ 0 by linarith]
      ring
    have hv_pow : (fun x => |(|fderiv ℝ f x (Pi.single i 1)|)| ^ m) =
        fun x => |fderiv ℝ f x (Pi.single i 1)| ^ m := by ext x; rw [abs_abs]
    have hu_int : Integrable (fun x => |(|f x| ^ (s - 1))| ^ (m / (m - 1))) volume := by
      rw [hu_pow]
      exact (hf_cd.continuous.abs.rpow_const (fun _ => Or.inr hms_pos.le)).integrable_of_hasCompactSupport
        (hf_cs.comp_left (g := fun t : ℝ => |t| ^ ms) (by simp [rp0 hms_pos.ne']))
    have hv_int : Integrable (fun x => |(|fderiv ℝ f x (Pi.single i 1)|)| ^ m) volume := by
      rw [hv_pow]
      exact ((cdFd1 hf_cd i).continuous.abs.rpow_const (fun _ => Or.inr hm_pos.le)).integrable_of_hasCompactSupport
        (hfd_cs.comp_left (g := fun t : ℝ => |t| ^ m) (by simp [rp0 hm_pos.ne']))
    have hh := (intHolder hq_conj
      (hf_cd.continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
      (cdFd1 hf_cd i).continuous.abs.aestronglyMeasurable hu_int hv_int).2
    rw [hu_pow, hv_pow] at hh
    have hprod_abs : (fun x => abs ((|f x| ^ (s - 1)) * |fderiv ℝ f x (Pi.single i 1)|)) =
        fun x => |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)| := by
      ext x; rw [abOfNn (mnn (rpn (abnn _) _) (abnn _))]
    have hexp_inv : 1 / (m / (m - 1)) = (m - 1) / m := by
      field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
    rwa [hprod_abs, hexp_inv] at hh
  let A : ℝ := ∫ x : RN (n + 2), |f x| ^ ms
  have hA_nn : 0 ≤ A := intnn fun _ => rpn (abnn _) _
  let B : ℝ := s * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)| ^ m) ^ (1 / m)
  have hB_nn : 0 ≤ B := mnn hs_pos.le (Finset.sum_nonneg fun _ _ =>
    rpn (intnn fun _ => rpn (abnn _) _) _)
  have hAB : A ^ (dm1 / d) ≤ A ^ ((m - 1) / m) * B := by
    calc
      A ^ (dm1 / d)
        ≤ s * ∑ i : Fin (n + 2), ∫ x : RN (n + 2), |f x| ^ (s - 1) * |fderiv ℝ f x (Pi.single i 1)| := hsob1
      _ ≤ s * ∑ i : Fin (n + 2), (A ^ ((m - 1) / m) * (∫ x : RN (n + 2), |fderiv ℝ f x (Pi.single i 1)| ^ m) ^ (1 / m)) := mlml (Finset.sum_le_sum fun i _ => hholder_i i) hs_pos.le
      _ = A ^ ((m - 1) / m) * B := by
          dsimp [B]; rw [← Finset.mul_sum]; ring
  change A ^ ((d - m) / (d * m)) ≤ B
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, rp0 (by positivity)]; exact hB_nn
  · have hpos_fac : 0 < A ^ ((m - 1) / m) := Real.rpow_pos_of_pos hA_pos _
    have hsplit : A ^ (dm1 / d) = A ^ ((m - 1) / m) * A ^ ((d - m) / (d * m)) := by
      rw [← rpAdd hA_pos]
      congr 1; dsimp [d, dm1]
      field_simp [hd_pos.ne', hm_pos.ne']; ring
    rw [hsplit] at hAB
    exact le_of_mul_le_mul_left hAB hpos_fac

private lemma sobW1m {n : ℕ} {m r : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (hr : 0 < r) (hr1 : r < 1)
    {v : RN (n + 2) → ℝ} {dv : Fin (n + 2) → RN (n + 2) → ℝ}
    (hv_mem : MemLp v (ENNReal.ofReal m) volume)
    (hdv_mem : ∀ i : Fin (n + 2), MemLp (dv i) (ENNReal.ofReal m) volume)
    (hv_out : ∀ x, x ∉ ball (n + 2) r → v x = 0)
    (hdv_out : ∀ i x, x ∉ ball (n + 2) r → dv i x = 0)
    (hwd : ∀ i : Fin (n + 2), HasWeakPartialBall v (dv i) i) :
    MemLp v (ENNReal.ofReal ((((n : ℝ) + 2) * m) / (((n : ℝ) + 2) - m))) volume ∧
    (∫ x : RN (n + 2), |v x| ^ ((((n : ℝ) + 2) * m) / (((n : ℝ) + 2) - m))) ^
        ((((n : ℝ) + 2) - m) / (((n : ℝ) + 2) * m)) ≤
      (m * ((n : ℝ) + 1) / (((n : ℝ) + 2) - m)) * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |dv i x| ^ m) ^ (1 / m) := by
  let d : ℝ := (n : ℝ) + 2
  let dm1 : ℝ := (n : ℝ) + 1
  let ms : ℝ := d * m / (d - m)
  let s : ℝ := m * dm1 / (d - m)
  have hd_ge2 : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdm_pos : 0 < d - m := by linarith
  have hm_pos : 0 < m := by linarith
  have hms_pos : 0 < ms := by dsimp [ms]; positivity
  have hs_pos : 0 < s := by dsimp [s, dm1]; positivity
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  have hint_supp : ∀ (f : RN (n + 2) → ℝ), MemLp f (ENNReal.ofReal m) volume → (∀ x, x ∉ ball (n + 2) r → f x = 0) → Integrable f volume := by
    intro f hf hf_out
    have hsub : f = (ball (n + 2) r).indicator f := by
      ext x; by_cases hx : x ∈ ball (n + 2) r
      · rw [indM hx]
      · rw [indNM hx, hf_out x hx]
    rw [hsub, integrable_indicator_iff (bMeas r)]
    have : IsFiniteMeasure (volume.restrict (ball (n + 2) r)) := bFin r
    exact (hf.restrict (ball (n + 2) r)).integrable hm_one
  have hv_int : Integrable v volume := hint_supp v hv_mem hv_out
  have hdv_int : ∀ i, Integrable (dv i) volume := fun i => hint_supp (dv i) (hdv_mem i) (hdv_out i)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun k => by
      dsimp [Function.comp, ε]; push_cast; ring_nf
  have hv_diff_lim : Tendsto (fun k => ∫ x : RN (n + 2), |mol (ε k) v x - v x| ^ m) atTop (𝓝 0) := (molLim hm1.le hv_mem).comp hε_lim
  have hmol_mem : ∀ (f : RN (n + 2) → ℝ), Integrable f volume → (∀ x, x ∉ ball (n + 2) r → f x = 0) → ∀ k, MemLp (mol (ε k) f) (ENNReal.ofReal m) volume :=
    fun f hf hf_out k => (molCd (hε_pos k) hf).continuous.memLp_of_hasCompactSupport
      (molTs hr (hε_pos k) (le_refl _) hf_out).2
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exSubAeLp hm1.le
    (fun k => (hmol_mem v hv_int hv_out k).aestronglyMeasurable) hv_mem.aestronglyMeasurable
    (fun k => ((mlpIff hm_pos).mp ((hmol_mem v hv_int hv_out k).sub hv_mem)).2) hv_diff_lim
  have hstep : ∀ k : ℕ, (∫ x : RN (n + 2), |mol (ε (φ k)) v x| ^ ms) ≤ (s * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |mol (ε (φ k)) (dv i) x| ^ m) ^ (1 / m)) ^ ms := by
    intro k
    have h1 := sobW1mSm hm1 hm2 (molCd (hε_pos (φ k)) hv_int)
      (molTs hr (hε_pos (φ k)) (le_refl _) hv_out).2
    have hfd : ∀ i x, fderiv ℝ (mol (ε (φ k)) v) x (Pi.single i 1) = mol (ε (φ k)) (dv i) x :=
      fun i x => mollify_fderiv_eq_of_support_ball hr hr1 (hε_pos (φ k)) hv_int hv_out (hdv_out i) (hwd i) x
    simp_rw [hfd] at h1
    have h2 := rple (rpn (intnn fun _ => rpn (abnn _) _) _) h1 hms_pos.le
    have hinv : ((d - m) / (d * m)) * ms = 1 := by
      dsimp [ms]; field_simp [hdm_pos.ne', hm_pos.ne', (by linarith : d ≠ 0)]
    rwa [← rpMul (intnn fun _ => rpn (abnn _) _), hinv, rp1] at h2
  have hR_lim_i : ∀ i : Fin (n + 2), Tendsto (fun k => (∫ x : RN (n + 2), |mol (ε (φ k)) (dv i) x| ^ m) ^ (1 / m)) atTop
        (𝓝 ((∫ x : RN (n + 2), |dv i x| ^ m) ^ (1 / m))) := fun i =>
    (tendIntRpow hm1.le (fun k => hmol_mem (dv i) (hdv_int i) (hdv_out i) (φ k)) (hdv_mem i)
      (((molLim hm1.le (hdv_mem i)).comp hε_lim).comp hφ_mono.tendsto_atTop)).1
  let B : ℝ := s * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |dv i x| ^ m) ^ (1 / m)
  have hB_nn : 0 ≤ B := mnn hs_pos.le (Finset.sum_nonneg fun _ _ =>
    rpn (intnn fun _ => rpn (abnn _) _) _)
  have hR_lim : Tendsto (fun k => (s * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |mol (ε (φ k)) (dv i) x| ^ m) ^ (1 / m)) ^ ms) atTop (𝓝 (B ^ ms)) := ((Real.continuous_rpow_const hms_pos.le).continuousAt.tendsto).comp
      (Tendsto.const_mul s (tendFsum _ fun i _ => hR_lim_i i))
  have hfatou : (∫⁻ x : RN (n + 2), ENNReal.ofReal (|v x| ^ ms)) ≤ ENNReal.ofReal (B ^ ms) := by
    have hae_liminf : ∀ᵐ x ∂volume, ENNReal.ofReal (|v x| ^ ms) ≤ liminf (fun k => ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) atTop := by
      filter_upwards [hφ_ae] with x hx
      have ht : Tendsto (fun k => ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) atTop
          (𝓝 (ENNReal.ofReal (|v x| ^ ms))) :=
        ((ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hms_pos.le).comp continuous_abs)).continuousAt.tendsto).comp hx
      rw [ht.liminf_eq]
    have hmeas_k : ∀ k, AEMeasurable (fun x : RN (n + 2) => ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) volume := fun k =>
      (ENNReal.continuous_ofReal.comp (((molCd (hε_pos (φ k)) hv_int).continuous.abs).rpow_const (fun _ => Or.inr hms_pos.le))).measurable.aemeasurable
    have hlint_k : ∀ k, (∫⁻ x : RN (n + 2), ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) =
        ENNReal.ofReal (∫ x : RN (n + 2), |mol (ε (φ k)) v x| ^ ms) := fun k => by
      have hi : Integrable (fun x : RN (n + 2) => |mol (ε (φ k)) v x| ^ ms) volume := (((molCd (hε_pos (φ k)) hv_int).continuous.abs).rpow_const (fun _ => Or.inr hms_pos.le)).integrable_of_hasCompactSupport
          ((molTs hr (hε_pos (φ k)) (le_refl _) hv_out).2.comp_left
            (g := fun t : ℝ => |t| ^ ms) (by simp [rp0 hms_pos.ne']))
      exact (ofReal_integral_eq_lintegral_ofReal hi (aeAll _ fun _ => rpn (abnn _) _)).symm
    calc
      ∫⁻ x : RN (n + 2), ENNReal.ofReal (|v x| ^ ms)
        ≤ ∫⁻ x : RN (n + 2), liminf (fun k => ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) atTop := lintegral_mono_ae hae_liminf
      _ ≤ liminf (fun k => ∫⁻ x : RN (n + 2), ENNReal.ofReal (|mol (ε (φ k)) v x| ^ ms)) atTop := lintegral_liminf_le' hmeas_k
      _ ≤ liminf (fun k => ENNReal.ofReal ((s * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |mol (ε (φ k)) (dv i) x| ^ m) ^ (1 / m)) ^ ms)) atTop := by
          simp_rw [hlint_k]
          exact liminf_le_liminf (Eventually.of_forall fun k => ofRLe (hstep k))
      _ = ENNReal.ofReal (B ^ ms) := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim).liminf_eq
  have hv_ms_int : Integrable (fun x : RN (n + 2) => |v x| ^ ms) volume := by
    refine ⟨(hv_mem.aestronglyMeasurable.abs).pow_const ms, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun x => ‖|v x| ^ ms‖ₑ) = fun x => ENNReal.ofReal (|v x| ^ ms) := by
      ext x; rw [← ofReal_norm, rnn (rpn (abnn _) _)]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨(mlpIff hms_pos).mpr ⟨hv_mem.aestronglyMeasurable, hv_ms_int⟩, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hv_ms_int (aeAll _ fun _ => rpn (abnn _) _)] at hfatou
  have hle_real : ∫ x : RN (n + 2), |v x| ^ ms ≤ B ^ ms := (ENNReal.ofReal_le_ofReal_iff (rpn hB_nn _)).mp hfatou
  have h1 := rple (intnn fun _ => rpn (abnn _) _) hle_real
    (by positivity : 0 ≤ (d - m) / (d * m))
  have hinv : ms * ((d - m) / (d * m)) = 1 := by
    dsimp [ms]; field_simp [hdm_pos.ne', hm_pos.ne', (by linarith : d ≠ 0)]
  rwa [← rpMul hB_nn, hinv, rp1] at h1

private lemma mosTrunc {m β M : ℝ} (hm1 : 1 < m) (hβ : 0 ≤ β) (hM : 1 ≤ M) :
    let ρ : ℝ → ℝ := fun s => min (1 + s ^ 2) (1 + M ^ 2)
    let ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (ρ s) ^ (β / 2)
    let ψ' : ℝ → ℝ := fun t => (ρ t) ^ (β / 2)
    let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (ρ s) ^ (β / (2 * m))
    let W' : ℝ → ℝ := fun t => (ρ t) ^ (β / (2 * m))
    (∀ t, HasDerivAt ψ (ψ' t) t) ∧ Continuous ψ' ∧ (∀ t, 1 ≤ ψ' t ∧ ψ' t ≤ (1 + M ^ 2) ^ (β / 2)) ∧
    (∀ t, HasDerivAt W (W' t) t) ∧ Continuous W' ∧ (∀ t, 1 ≤ W' t ∧ W' t ≤ (1 + M ^ 2) ^ (β / (2 * m))) ∧
    (∀ t, (W' t) ^ m = ψ' t) ∧
    (∀ t, |ψ t| ≤ |t| * ψ' t) ∧
    (∀ t, |W t| ^ m ≤ (1 + |t|) ^ (m + β)) ∧
    (∀ t, (m / (m + β)) * (min |t| M) ^ ((m + β) / m) ≤ |W t|) := by
  intro ρ ψ ψ' W W'
  have hm_pos : 0 < m := by linarith
  have hρ_cont : Continuous ρ := (contC.add (continuous_pow 2)).min contC
  have hρ_ge1 : ∀ s, 1 ≤ ρ s := fun s => le_min (by linarith [sqnn s]) (by nlinarith)
  have hρ_pos : ∀ s, 0 < ρ s := fun s => lt_of_lt_of_le zero_lt_one (hρ_ge1 s)
  have hρ_le : ∀ s, ρ s ≤ 1 + M ^ 2 := fun s => min_le_right _ _
  have hψ'_cont : Continuous ψ' := hρ_cont.rpow_const fun _ => Or.inr (by positivity)
  have hW'_cont : Continuous W' := hρ_cont.rpow_const fun _ => Or.inr (by positivity)
  have hψ_deriv : ∀ t, HasDerivAt ψ (ψ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψ'_cont.intervalIntegrable 0 t)
      (hψ'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ'_cont.continuousAt
  have hW_deriv : ∀ t, HasDerivAt W (W' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hW'_cont.intervalIntegrable 0 t)
      (hW'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hW'_cont.continuousAt
  have hψ'_bd : ∀ t, 1 ≤ ψ' t ∧ ψ' t ≤ (1 + M ^ 2) ^ (β / 2) := fun t =>
    ⟨Real.one_le_rpow (hρ_ge1 t) (by positivity), rple (hρ_pos t).le (hρ_le t) (by positivity)⟩
  have hW'_bd : ∀ t, 1 ≤ W' t ∧ W' t ≤ (1 + M ^ 2) ^ (β / (2 * m)) := fun t =>
    ⟨Real.one_le_rpow (hρ_ge1 t) (by positivity), rple (hρ_pos t).le (hρ_le t) (by positivity)⟩
  have hW'_pow : ∀ t, (W' t) ^ m = ψ' t := fun t => by
    dsimp [W', ψ']; rw [← rpMul (hρ_pos t).le]; congr 1; field_simp [hm_pos.ne']
  have hψ_abs_le : ∀ t, |ψ t| ≤ |t| * ψ' t := fun t => by
    have hmono : ∀ s, s ∈ Set.uIcc (0 : ℝ) t → ψ' s ≤ ψ' t := fun s hs => by
      have hs2 : s ^ 2 ≤ t ^ 2 := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      exact rple (hρ_pos s).le (min_le_min_right _ (by linarith)) (by positivity)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := ψ') (C := ψ' t) fun s hs => by
        rw [rnn (le_trans zero_le_one (hψ'_bd s).1)]
        exact hmono s (Set.uIoc_subset_uIcc hs)
    simpa [ψ, rnabs, sub_zero, mul_comm] using hnorm
  have hW_abs_le : ∀ t, |W t| ^ m ≤ (1 + |t|) ^ (m + β) := fun t => by
    have hmono : ∀ s, s ∈ Set.uIcc (0 : ℝ) t → W' s ≤ W' t := fun s hs => by
      have hs2 : s ^ 2 ≤ t ^ 2 := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      exact rple (hρ_pos s).le (min_le_min_right _ (by linarith)) (by positivity)
    have hW1 : |W t| ≤ |t| * W' t := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (f := W') (C := W' t) fun s hs => by
          rw [rnn (le_trans zero_le_one (hW'_bd s).1)]
          exact hmono s (Set.uIoc_subset_uIcc hs)
      rw [rnabs, sub_zero, mul_comm] at hnorm
      exact hnorm
    have hW2 : W' t ≤ (1 + |t|) ^ (β / m) := by
      have hsq : ρ t ≤ (1 + |t|) ^ 2 := (min_le_left _ _).trans (by nlinarith [abnn t, sq_abs t])
      calc
        W' t ≤ ((1 + |t|) ^ 2) ^ (β / (2 * m)) := rple (hρ_pos t).le hsq (by positivity)
        _ = (1 + |t|) ^ (β / m) := by
            rw [← rpNat, ← rpMul (by positivity)]; congr 1; push_cast; field_simp [hm_pos.ne']
    have hW3 : |W t| ≤ (1 + |t|) ^ ((m + β) / m) := by
      calc
        |W t| ≤ |t| * W' t := hW1
        _ ≤ (1 + |t|) * (1 + |t|) ^ (β / m) := by
            gcongr; linarith
        _ = (1 + |t|) ^ ((1 : ℝ) + β / m) := by
            rw [rpAdd (by positivity : 0 < 1 + |t|), rp1]
        _ = (1 + |t|) ^ ((m + β) / m) := by congr 1; field_simp [hm_pos.ne']
    calc
      |W t| ^ m ≤ ((1 + |t|) ^ ((m + β) / m)) ^ m := rple (abnn _) hW3 hm_pos.le
      _ = (1 + |t|) ^ (m + β) := by
          rw [← rpMul (by positivity)]; congr 1; field_simp [hm_pos.ne']
  have hW_lower : ∀ t, (m / (m + β)) * (min |t| M) ^ ((m + β) / m) ≤ |W t| := fun t => by
    let a : ℝ := min |t| M
    have ha_nn : 0 ≤ a := le_min (abnn t) (by linarith)
    have ha_le_abs : a ≤ |t| := min_le_left _ _
    have ha_le_M : a ≤ M := min_le_right _ _
    have hW_even : |W t| = ∫ s in (0 : ℝ)..|t|, W' s := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abOfNn ht, abOfNn]
        exact intervalIntegral.integral_nonneg ht fun s _ => le_trans zero_le_one (hW'_bd s).1
      · rw [abs_of_neg ht]
        have hWneg : W t = - ∫ s in (0 : ℝ)..(-t), W' s := by
          change ∫ s in (0 : ℝ)..t, W' s = - ∫ s in (0 : ℝ)..(-t), W' s
          rw [intervalIntegral.integral_symm t 0]
          congr 1
          have hev : ∀ s, W' (-s) = W' s := fun s => by dsimp [W', ρ]; ring_nf
          have hcomp := intervalIntegral.integral_comp_neg (f := W') (a := (0 : ℝ)) (b := -t)
          simp only [neg_zero, neg_neg] at hcomp
          rw [← hcomp]
          congr 1; ext s; exact hev s
        rw [hWneg, abs_neg, abOfNn]
        exact intervalIntegral.integral_nonneg (by linarith) fun s _ => le_trans zero_le_one (hW'_bd s).1
    rw [hW_even]
    have hge_a : ∫ s in (0 : ℝ)..a, W' s ≤ ∫ s in (0 : ℝ)..|t|, W' s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hW'_cont.intervalIntegrable (μ := volume) 0 a) (hW'_cont.intervalIntegrable (μ := volume) a |t|)
      have hnn : 0 ≤ ∫ s in a..|t|, W' s := intervalIntegral.integral_nonneg ha_le_abs fun s _ => le_trans zero_le_one (hW'_bd s).1
      linarith
    have hge_pow : ∫ s in (0 : ℝ)..a, s ^ (β / m) ≤ ∫ s in (0 : ℝ)..a, W' s := by
      refine intervalIntegral.integral_mono_on ha_nn
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [div_nonneg hβ hm_pos.le]))
        (hW'_cont.intervalIntegrable 0 a) fun s hs => ?_
      have hs2 : s ^ 2 ≤ M ^ 2 := by nlinarith [hs.1, hs.2, ha_le_M]
      have hρs : ρ s = 1 + s ^ 2 := min_eq_left (by linarith)
      dsimp [W']; rw [hρs]
      calc
        s ^ (β / m) = (s ^ 2) ^ (β / (2 * m)) := by
          rw [← rpNat, ← rpMul hs.1]; congr 1; push_cast; field_simp [hm_pos.ne']
        _ ≤ (1 + s ^ 2) ^ (β / (2 * m)) := rple (sqnn s) (by linarith) (by positivity)
    have hint_pow : ∫ s in (0 : ℝ)..a, s ^ (β / m) = (m / (m + β)) * a ^ ((m + β) / m) := by
      rw [integral_rpow (Or.inl (by linarith [div_nonneg hβ hm_pos.le]))]
      have hexp : β / m + 1 = (m + β) / m := by field_simp [hm_pos.ne']; ring
      rw [hexp, rp0 (by positivity), sub_zero]
      field_simp [hm_pos.ne', (by linarith : m + β ≠ 0)]
    linarith
  exact ⟨hψ_deriv, hψ'_cont, hψ'_bd, hW_deriv, hW'_cont, hW'_bd, hW'_pow, hψ_abs_le, hW_abs_le, hW_lower⟩

private lemma mosCaccPt {N : ℕ} {m Mη : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (hMη : 0 ≤ Mη)
    (G dη : RN N) {η u_val ψ_val ψ'_val : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hdη : ∀ i, |dη i| ≤ Mη)
    (hψ'_nn : 0 ≤ ψ'_val) (hψ_bd : |ψ_val| ≤ |u_val| * ψ'_val) :
    (1 / 2) * η ^ 2 * ψ'_val * (1 + eucNormSq G) ^ (m / 2) ≤ (∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val + η ^ 2 * ψ'_val * G i)) + η ^ 2 * ψ'_val + (2 ^ (m - 1) * (2 * (N : ℝ) * Mη) ^ m) * ψ'_val * |u_val| ^ m := by
  have hm_pos : 0 < m := by linarith
  have h1G_ge1 : 1 ≤ 1 + eucNormSq G := by linarith [eSq_nn G]
  have h1G_pos : 0 < 1 + eucNormSq G := by linarith
  have hA : (1 + eucNormSq G) ^ (m / 2) ≤ (∑ i : Fin N, fF m G i * G i) + 1 := by
    have hsum : ∑ i : Fin N, fF m G i * G i = (1 + eucNormSq G) ^ (m / 2 - 1) * eucNormSq G := by
      dsimp [fF, eucNormSq]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hle1 : (1 + eucNormSq G) ^ (m / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1G_ge1 (by linarith)
    have hsplit : (1 + eucNormSq G) ^ (m / 2) = (1 + eucNormSq G) ^ (m / 2 - 1) * (1 + eucNormSq G) := by
      conv_lhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [rpAdd h1G_pos, rp1]
    rw [hsplit]; nlinarith
  have hB : |∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)| ≤ (2 * (N : ℝ) * Mη) * η * |u_val| * ψ'_val * (1 + eucNormSq G) ^ ((m - 1) / 2) := by
    calc
      |∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)|
        ≤ ∑ i : Fin N, |fF m G i * (2 * η * dη i * ψ_val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1 + eucNormSq G) ^ ((m - 1) / 2) * (2 * η * Mη * (|u_val| * ψ'_val)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn hη0]
          gcongr
          · exact fFAbsLe hm1 hm2 G i
          · exact hdη i
      _ = (2 * (N : ℝ) * Mη) * η * |u_val| * ψ'_val * (1 + eucNormSq G) ^ ((m - 1) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hη_pow : η ≤ η ^ (2 * (m - 1) / m) := by
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · rw [rp0 (by positivity)]
    · have hexp_le1 : 2 * (m - 1) / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
      calc
        η = η ^ (1 : ℝ) := (rp1 η).symm
        _ ≤ η ^ (2 * (m - 1) / m) := Real.rpow_le_rpow_of_exponent_ge hη_pos hη1 hexp_le1
  have hpq : (m / (m - 1)).HolderConjugate m := (Real.holderConjugate_iff.mpr ⟨hm1, by
    field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩).symm
  let A : ℝ := (1 / 2 : ℝ) ^ ((m - 1) / m) * η ^ (2 * (m - 1) / m) * (1 + eucNormSq G) ^ ((m - 1) / 2)
  let B : ℝ := (2 : ℝ) ^ ((m - 1) / m) * (2 * (N : ℝ) * Mη) * |u_val|
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hY := Real.young_inequality_of_nonneg hA_nn hB_nn hpq
  have hAp : A ^ (m / (m - 1)) = (1 / 2) * η ^ 2 * (1 + eucNormSq G) ^ (m / 2) := by
    dsimp [A]
    rw [mulRp (by positivity) (by positivity), mulRp (by positivity) (by positivity), ← rpMul (by norm_num), ← rpMul hη0, ← rpMul h1G_pos.le]
    have e1 : ((m - 1) / m) * (m / (m - 1)) = 1 := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
    have e2 : (2 * (m - 1) / m) * (m / (m - 1)) = 2 := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
    have e3 : ((m - 1) / 2) * (m / (m - 1)) = m / 2 := by field_simp [show m - 1 ≠ 0 by linarith]
    rw [e1, e2, e3, rp1, Real.rpow_two]
  have hBq : B ^ m = (2 ^ (m - 1) * (2 * (N : ℝ) * Mη) ^ m) * |u_val| ^ m := by
    dsimp [B]
    rw [mulRp (by positivity) (abnn _), mulRp (by positivity) (by positivity), ← rpMul (by norm_num)]
    have e1 : ((m - 1) / m) * m = m - 1 := by field_simp [hm_pos.ne']
    rw [e1]
  have hAB_eq : A * B = (2 * (N : ℝ) * Mη) * η ^ (2 * (m - 1) / m) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2) := by
    dsimp [A, B]
    have h2inv : (1 / 2 : ℝ) ^ ((m - 1) / m) * (2 : ℝ) ^ ((m - 1) / m) = 1 := by
      rw [← mulRp (by norm_num) (by norm_num)]; norm_num
    calc
      (1 / 2 : ℝ) ^ ((m - 1) / m) * η ^ (2 * (m - 1) / m) * (1 + eucNormSq G) ^ ((m - 1) / 2) * ((2 : ℝ) ^ ((m - 1) / m) * (2 * (N : ℝ) * Mη) * |u_val|)
        = ((1 / 2 : ℝ) ^ ((m - 1) / m) * (2 : ℝ) ^ ((m - 1) / m)) * ((2 * (N : ℝ) * Mη) * η ^ (2 * (m - 1) / m) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) := by ring
      _ = (2 * (N : ℝ) * Mη) * η ^ (2 * (m - 1) / m) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2) := by
          rw [h2inv, one_mul]
  have hY_simp : A * B ≤ (1 / 2) * η ^ 2 * (1 + eucNormSq G) ^ (m / 2) + (2 ^ (m - 1) * (2 * (N : ℝ) * Mη) ^ m) * |u_val| ^ m := by
    have h1 : A ^ (m / (m - 1)) / (m / (m - 1)) ≤ A ^ (m / (m - 1)) := div_le_self (rpn hA_nn _) (by rw [le_div_iff₀ (by linarith)]; linarith)
    have h2 : B ^ m / m ≤ B ^ m := div_le_self (rpn hB_nn _) hm1.le
    rw [hAp] at h1; rw [hBq] at h2; rw [hAp, hBq] at hY
    linarith
  have hB2 : |∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)| ≤ (1 / 2) * η ^ 2 * ψ'_val * (1 + eucNormSq G) ^ (m / 2) + (2 ^ (m - 1) * (2 * (N : ℝ) * Mη) ^ m) * ψ'_val * |u_val| ^ m := by
    have h1 : (2 * (N : ℝ) * Mη) * η * |u_val| * ψ'_val * (1 + eucNormSq G) ^ ((m - 1) / 2) ≤ ψ'_val * (A * B) := by
      rw [hAB_eq]
      have : (2 * (N : ℝ) * Mη) * η * |u_val| * ψ'_val * (1 + eucNormSq G) ^ ((m - 1) / 2) =
          ψ'_val * ((2 * (N : ℝ) * Mη) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) * η := by ring
      have : ψ'_val * ((2 * (N : ℝ) * Mη) * η ^ (2 * (m - 1) / m) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) =
          ψ'_val * ((2 * (N : ℝ) * Mη) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) * η ^ (2 * (m - 1) / m) := by ring
      calc
        (2 * (N : ℝ) * Mη) * η * |u_val| * ψ'_val * (1 + eucNormSq G) ^ ((m - 1) / 2)
          = ψ'_val * ((2 * (N : ℝ) * Mη) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) * η := by ring
        _ ≤ ψ'_val * ((2 * (N : ℝ) * Mη) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) * η ^ (2 * (m - 1) / m) := mlml hη_pow (by positivity)
        _ = ψ'_val * ((2 * (N : ℝ) * Mη) * η ^ (2 * (m - 1) / m) * |u_val| * (1 + eucNormSq G) ^ ((m - 1) / 2)) := by ring
    have h2 := mlml hY_simp hψ'_nn
    linarith [hB]
  have hsum_split : (∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val + η ^ 2 * ψ'_val * G i)) =
      (∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)) +
      η ^ 2 * ψ'_val * (∑ i : Fin N, fF m G i * G i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_split]
  have hA' := mlml hA (mnn (sqnn η) hψ'_nn)
  have hneg : -(∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)) ≤
      |∑ i : Fin N, fF m G i * (2 * η * dη i * ψ_val)| := neg_le_abs _
  linarith

private lemma mosEn {n : ℕ} {m r R p M : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hp : m ≤ p) (hM_ge1 : 1 ≤ M)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    (hu1p_int : IntegrableOn (fun x => (1 + |u x|) ^ p) (ball (n + 2) R) volume)
    {η : RN (n + 2) → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bd : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_out : ∀ x, x ∉ ball (n + 2) R → η x = 0)
    {Mη : ℝ} (hMη_nn : 0 ≤ Mη) (hMη_bd : ∀ i : Fin (n + 2), ∀ x, |fderiv ℝ η x (Pi.single i 1)| ≤ Mη) :
    ∫ x in unitBall (n + 2), (η x) ^ 2 * (min (1 + (u x) ^ 2) (1 + M ^ 2)) ^ ((p - m) / 2) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) ≤ 2 * (1 + 2 ^ (m - 1) * (2 * ((n : ℝ) + 2) * Mη) ^ m) * ∫ x in ball (n + 2) R, (1 + |u x|) ^ p := by
  let d : ℝ := (n : ℝ) + 2
  let β : ℝ := p - m
  have hm_pos : 0 < m := by linarith
  have hβ_nn : 0 ≤ β := by dsimp [β]; linarith
  have hR_sub_unit : ball (n + 2) R ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono (by linarith) hR1.le
  let I_u : ℝ := ∫ x in ball (n + 2) R, (1 + |u x|) ^ p
  let C_Y : ℝ := 2 ^ (m - 1) * (2 * d * Mη) ^ m
  have hCY_nn : 0 ≤ C_Y := by positivity
  let ρ : ℝ → ℝ := fun s => min (1 + s ^ 2) (1 + M ^ 2)
  let ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (ρ s) ^ (β / 2)
  let ψ' : ℝ → ℝ := fun t => (ρ t) ^ (β / 2)
  obtain ⟨hψ_d, hψ'_c, hψ'_b, _, _, _, _, hψ_le, _, _⟩ := mosTrunc (m := m) (β := β) (M := M) hm1 hβ_nn hM_ge1
  let η2 : RN (n + 2) → ℝ := fun x => (η x) ^ 2
  have hη2_cd : ContDiff ℝ (⊤ : ℕ∞) η2 := hη_cd.pow 2
  have hη2_fd : ∀ i x, fderiv ℝ η2 x (Pi.single i 1) = 2 * η x * fderiv ℝ η x (Pi.single i 1) := by
    intro i x
    have h1 := ((hη_cd.differentiable (by simp) x).hasFDerivAt).mul ((hη_cd.differentiable (by simp) x).hasFDerivAt)
    have heq : η2 = η * η := by ext y; dsimp [η2]; simp [sq]
    rw [heq, h1.fderiv]; simp; ring
  have hLψ_nn : 0 ≤ (1 + M ^ 2) ^ (β / 2) := by positivity
  have hψ_wd : ∀ i, HasWeakPartialBall (fun x => ψ (u x)) (fun x => ψ' (u x) * g i x) i := fun i =>
    wpCompC1 hm1 hsol.1 hψ_d hψ'_c hLψ_nn
      (fun t => by rw [abOfNn (le_trans zero_le_one (hψ'_b t).1)]; exact (hψ'_b t).2) i
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ_d t).continuousAt
  have hψ_lin : ∀ t, |ψ t| ≤ (1 + M ^ 2) ^ (β / 2) * |t| := fun t => by
    have h1 := hψ_le t; have h2 := (hψ'_b t).2; nlinarith [abnn t]
  have hu_m : MemLp ((unitBall (n + 2)).indicator u) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr hsol.1.1
  let φ : RN (n + 2) → ℝ := fun x => η2 x * ψ (u x)
  let dφ : Fin (n + 2) → RN (n + 2) → ℝ :=
    fun i x => fderiv ℝ η2 x (Pi.single i 1) * ψ (u x) + η2 x * (ψ' (u x) * g i x)
  have hφ_mem : MemLp φ (ENNReal.ofReal m) volume := by
    have hmeas : AEStronglyMeasurable φ volume := by
      have h1 : φ = fun x => η2 x * ψ ((unitBall (n + 2)).indicator u x) := by
        ext x; by_cases hx : x ∈ ball (n + 2) R
        · rw [indM (hR_sub_unit hx)]
        · simp [φ, η2, hη_out x hx]
      rw [h1]
      exact hη2_cd.continuous.aestronglyMeasurable.mul (hψ_cont.comp_aestronglyMeasurable hu_m.aestronglyMeasurable)
    refine (hu_m.const_mul ((1 + M ^ 2) ^ (β / 2))).mono hmeas (aeAll _ fun x => ?_)
    rw [rnabs, abs_mul, abOfNn (sqnn (η x))]
    by_cases hx : x ∈ ball (n + 2) R
    · rw [indM (hR_sub_unit hx)]
      have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
      calc
        (η x) ^ 2 * |ψ (u x)| ≤ 1 * ((1 + M ^ 2) ^ (β / 2) * |u x|) := mul_le_mul hη2_le1 (hψ_lin (u x)) (abnn _) zero_le_one
        _ = ‖(1 + M ^ 2) ^ (β / 2) * u x‖ := by rw [one_mul, rnabs, abs_mul, abOfNn hLψ_nn]
    · simp [hη_out x hx]; positivity
  have hdφ_mem : ∀ i, MemLp (dφ i) (ENNReal.ofReal m) volume := fun i => by
    have h1 : MemLp (fun x => fderiv ℝ η2 x (Pi.single i 1) * ψ (u x)) (ENNReal.ofReal m) volume := by
      have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ η2 x (Pi.single i 1) * ψ (u x)) volume := by
        have heq : (fun x => fderiv ℝ η2 x (Pi.single i 1) * ψ (u x)) =
            fun x => fderiv ℝ η2 x (Pi.single i 1) * ψ ((unitBall (n + 2)).indicator u x) := by
          ext x; by_cases hx : x ∈ ball (n + 2) R
          · rw [indM (hR_sub_unit hx)]
          · rw [hη2_fd i x, hη_out x hx]; simp
        rw [heq]
        exact (cdFd1 hη2_cd i).continuous.aestronglyMeasurable.mul
          (hψ_cont.comp_aestronglyMeasurable hu_m.aestronglyMeasurable)
      refine (hu_m.const_mul (2 * Mη * (1 + M ^ 2) ^ (β / 2))).mono hmeas (aeAll _ fun x => ?_)
      rw [hη2_fd i x, rnabs]
      by_cases hx : x ∈ ball (n + 2) R
      · rw [indM (hR_sub_unit hx), abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hη_bd x).1]
        have hbd1 : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |ψ (u x)| ≤ 2 * Mη * (1 + M ^ 2) ^ (β / 2) * |u x| := by
          have hA : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| ≤ 2 * Mη := by
            nlinarith [(hη_bd x).1, (hη_bd x).2, hMη_bd i x]
          calc
            2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |ψ (u x)|
              ≤ (2 * Mη) * ((1 + M ^ 2) ^ (β / 2) * |u x|) := mul_le_mul hA (hψ_lin (u x)) (abnn _) (mnn (by norm_num) hMη_nn)
            _ = 2 * Mη * (1 + M ^ 2) ^ (β / 2) * |u x| := by ring
        refine hbd1.trans_eq ?_
        rw [rnabs, abs_mul, abOfNn (mnn (mnn (by norm_num) hMη_nn) hLψ_nn)]
      · rw [hη_out x hx]; simp; positivity
    have h2 : MemLp (fun x => η2 x * (ψ' (u x) * g i x)) (ENNReal.ofReal m) volume := by
      have hgi_m := (memLp_indicator_iff_restrict (uBMeas (n + 2))).mpr (hsol.1.2.1 i)
      have hmeas : AEStronglyMeasurable (fun x => η2 x * (ψ' (u x) * g i x)) volume := by
        have heq : (fun x => η2 x * (ψ' (u x) * g i x)) =
            fun x => η2 x * (ψ' ((unitBall (n + 2)).indicator u x) * (unitBall (n + 2)).indicator (g i) x) := by
          ext x; by_cases hx : x ∈ ball (n + 2) R
          · rw [indM (hR_sub_unit hx), indM (hR_sub_unit hx)]
          · simp [η2, hη_out x hx]
        rw [heq]
        exact hη2_cd.continuous.aestronglyMeasurable.mul
          ((hψ'_c.comp_aestronglyMeasurable hu_m.aestronglyMeasurable).mul hgi_m.aestronglyMeasurable)
      refine (hgi_m.const_mul ((1 + M ^ 2) ^ (β / 2))).mono hmeas (aeAll _ fun x => ?_)
      rw [rnabs, abs_mul, abs_mul, abOfNn (sqnn (η x))]
      by_cases hx : x ∈ ball (n + 2) R
      · rw [indM (hR_sub_unit hx), abOfNn (le_trans zero_le_one (hψ'_b (u x)).1)]
        have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
        calc
          (η x) ^ 2 * (ψ' (u x) * |g i x|) ≤ 1 * ((1 + M ^ 2) ^ (β / 2) * |g i x|) := mul_le_mul hη2_le1 (mlmr (hψ'_b (u x)).2 (abnn _))
              (mnn (le_trans zero_le_one (hψ'_b (u x)).1) (abnn _)) zero_le_one
          _ = ‖(1 + M ^ 2) ^ (β / 2) * g i x‖ := by rw [one_mul, rnabs, abs_mul, abOfNn hLψ_nn]
      · simp [hη_out x hx]; positivity
    exact h1.add h2
  have hφ_out : ∀ x, x ∉ ball (n + 2) R → φ x = 0 := fun x hx => by simp [φ, η2, hη_out x hx]
  have hdφ_out : ∀ i x, x ∉ ball (n + 2) R → dφ i x = 0 := fun i x hx => by
    simp [dφ, hη2_fd i x, η2, hη_out x hx]
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  have hψu_int : IntegrableOn (fun x => ψ (u x)) (unitBall (n + 2)) volume := by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    exact ((hsol.1.1.integrable hm_one).norm.const_mul ((1 + M ^ 2) ^ (β / 2))).mono'
      (hψ_cont.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable)
      (aeAll _ fun x => by simpa [rnabs] using hψ_lin (u x))
  have hψ'g_int : ∀ i, IntegrableOn (fun x => ψ' (u x) * g i x) (unitBall (n + 2)) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    exact (((hsol.1.2.1 i).integrable hm_one).norm.const_mul ((1 + M ^ 2) ^ (β / 2))).mono'
      ((hψ'_c.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable).mul (hsol.1.2.1 i).aestronglyMeasurable)
      (aeAll _ fun x => by
        rw [rnabs, abs_mul, abOfNn (le_trans zero_le_one (hψ'_b (u x)).1)]
        exact mlmr (hψ'_b (u x)).2 (abnn _))
  have hφ_wd : ∀ i, HasWeakPartialBall φ (dφ i) i := fun i =>
    wpMulSm hη2_cd hψu_int (hψ'g_int i) (hψ_wd i)
  have hpde0 : ∫ x in unitBall (n + 2), ∑ i : Fin (n + 2), fF m (fun j => g j x) i * dφ i x = 0 := wSolTest hm1 hm2 (by linarith) hR1 hsol hφ_mem hdφ_mem hφ_out hdφ_out hφ_wd
  have hgm_int : ∀ j : Fin (n + 2), IntegrableOn (fun x => |g j x| ^ m) (unitBall (n + 2)) volume :=
    fun j => ((mlpIff hm_pos).mp (hsol.1.2.1 j)).2
  have h1G_int : IntegrableOn (fun x => (1 + eucNormSq (fun j => g j x)) ^ (m / 2)) (unitBall (n + 2)) volume := by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    have hdom := ((integrable_const (1 : ℝ)).add (intFsum Finset.univ fun j _ => hgm_int j)).const_mul
      ((((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2))
    have hmeas : AEStronglyMeasurable (fun x => (1 + eucNormSq (fun j => g j x)) ^ (m / 2))
        (volume.restrict (unitBall (n + 2))) :=
      (aesmC.add (aesmFsum _ fun j _ =>
        (hsol.1.2.1 j).aestronglyMeasurable.pow 2)).pow_const (m / 2)
    exact hdom.mono' hmeas (aeAll _ fun x => by
      rw [rnn (rpn (by linarith [eSq_nn (fun j => g j x)]) _)]
      exact eSqRpowLe hm_pos _)
  have hL_int : IntegrableOn (fun x => (1 / 2) * (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2))
      (unitBall (n + 2)) volume := by
    have hm_L : AEStronglyMeasurable
        (fun x => (1 / 2) * (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2))
        (volume.restrict (unitBall (n + 2))) :=
      ((aesmC.mul (hη2_cd.continuous.aestronglyMeasurable)).mul
        (hψ'_c.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable)).mul h1G_int.aestronglyMeasurable
    refine (h1G_int.const_mul ((1 + M ^ 2) ^ (β / 2))).mono' hm_L (aeAll _ fun x => ?_)
    have hnnL : 0 ≤ (1 / 2) * (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := mnn (mnn (mnn (by norm_num) (sqnn _)) (le_trans zero_le_one (hψ'_b (u x)).1))
        (rpn (by linarith [eSq_nn (fun j => g j x)]) _)
    rw [rnn hnnL]
    have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
    have h1 : (1 / 2) * (η x) ^ 2 * ψ' (u x) ≤ (1 + M ^ 2) ^ (β / 2) := by
      have := (hψ'_b (u x)).2; nlinarith [le_trans zero_le_one (hψ'_b (u x)).1]
    exact mlmr h1 (rpn (by linarith [eSq_nn (fun j => g j x)]) _)
  have hpde_int : IntegrableOn (fun x => ∑ i : Fin (n + 2), fF m (fun j => g j x) i * dφ i x)
      (unitBall (n + 2)) volume := by
    have hq_conj : (m / (m - 1)).HolderConjugate m := (Real.holderConjugate_iff.mpr ⟨hm1, by
      field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩).symm
    refine intFsum _ fun i _ => ?_
    have hm_F : AEStronglyMeasurable (fun x => fF m (fun j => g j x) i) (volume.restrict (unitBall (n + 2))) := ((aesmC.add (aesmFsum _ fun j _ =>
        (hsol.1.2.1 j).aestronglyMeasurable.pow 2)).pow_const (m / 2 - 1)).mul (hsol.1.2.1 i).aestronglyMeasurable
    have hF_q : IntegrableOn (fun x => |fF m (fun j => g j x) i| ^ (m / (m - 1))) (unitBall (n + 2)) volume := h1G_int.mono' (hm_F.abs.pow_const _) (aeAll _ fun x => by
        rw [rnn (rpn (abnn _) _)]
        calc
          |fF m (fun j => g j x) i| ^ (m / (m - 1))
            ≤ ((1 + eucNormSq (fun j => g j x)) ^ ((m - 1) / 2)) ^ (m / (m - 1)) := rple (abnn _) (fFAbsLe hm1 hm2 _ i) (by positivity)
          _ = (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
              rw [← rpMul (by linarith [eSq_nn (fun j => g j x)])]
              congr 1; field_simp [show m - 1 ≠ 0 by linarith])
    exact (intHolder hq_conj hm_F (hdφ_mem i).aestronglyMeasurable.restrict
      hF_q (((mlpIff hm_pos).mp (hdφ_mem i)).2.integrableOn)).1
  let rhs2 : RN (n + 2) → ℝ := fun x => (ball (n + 2) R).indicator (fun y => (1 + C_Y) * (1 + |u y|) ^ p) x
  have hrhs2_int : IntegrableOn rhs2 (unitBall (n + 2)) volume := ((hu1p_int.const_mul (1 + C_Y)).integrable_indicator (bMeas R)).integrableOn
  have hpt_bd : ∀ x : RN (n + 2), (1 / 2) * (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) ≤ (∑ i : Fin (n + 2), fF m (fun j => g j x) i * dφ i x) + rhs2 x := by
    intro x
    by_cases hx : x ∈ ball (n + 2) R
    · have hc := mosCaccPt hm1 hm2 hMη_nn (fun j => g j x)
        (fun i => fderiv ℝ η x (Pi.single i 1)) (hη_bd x).1 (hη_bd x).2 (fun i => hMη_bd i x)
        (le_trans zero_le_one (hψ'_b (u x)).1) (hψ_le (u x))
      have hsum_eq : (∑ i : Fin (n + 2), fF m (fun j => g j x) i * (2 * η x * fderiv ℝ η x (Pi.single i 1) * ψ (u x) + (η x) ^ 2 * ψ' (u x) * g i x)) =
          ∑ i : Fin (n + 2), fF m (fun j => g j x) i * dφ i x := by
        refine Finset.sum_congr rfl fun i _ => by dsimp [dφ, η2]; rw [hη2_fd i x]; ring
      rw [hsum_eq] at hc
      have hψ'_le_pow : ψ' (u x) ≤ (1 + |u x|) ^ β := by
        have h1 : ρ (u x) ≤ (1 + |u x|) ^ 2 := (min_le_left _ _).trans (by nlinarith [abnn (u x), sq_abs (u x)])
        calc
          ψ' (u x) ≤ ((1 + |u x|) ^ 2) ^ (β / 2) := rple (by positivity) h1 (by positivity)
          _ = (1 + |u x|) ^ β := by
              rw [← rpNat, ← rpMul (by positivity)]; congr 1; push_cast; ring
      have h1um : 1 + |u x| ^ m ≤ (1 + |u x|) ^ m := by
        have h1 : 1 ≤ (1 + |u x|) ^ (m - 1) := Real.one_le_rpow (by linarith [abnn (u x)]) (by linarith)
        have h2 : |u x| ^ (m - 1) ≤ (1 + |u x|) ^ (m - 1) := rple (abnn _) (by linarith) (by linarith)
        have hsplit : (1 + |u x|) ^ m = (1 + |u x|) * (1 + |u x|) ^ (m - 1) := by
          conv_lhs => rw [show m = 1 + (m - 1) by ring]
          rw [rpAdd (by positivity), rp1]
        have hum : |u x| ^ m = |u x| * |u x| ^ (m - 1) := by
          rcases eq_or_lt_of_le (abnn (u x)) with h0 | hpos
          · rw [← h0, rp0 hm_pos.ne', zero_mul]
          · conv_lhs => rw [show m = 1 + (m - 1) by ring]
            rw [rpAdd hpos, rp1]
        rw [hsplit, hum]; nlinarith [abnn (u x)]
      have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
      have hC_cast : 2 ^ (m - 1) * (2 * ((n + 2 : ℕ) : ℝ) * Mη) ^ m = C_Y := by dsimp [C_Y, d]; push_cast; rfl
      rw [hC_cast] at hc
      have htail : (η x) ^ 2 * ψ' (u x) + C_Y * ψ' (u x) * |u x| ^ m ≤ rhs2 x := by
        dsimp [rhs2]; rw [indM hx]
        have hA1 : (η x) ^ 2 * ψ' (u x) + C_Y * ψ' (u x) * |u x| ^ m ≤ (1 + C_Y) * ψ' (u x) * (1 + |u x| ^ m) := by
          have hψ'_nn := le_trans zero_le_one (hψ'_b (u x)).1
          nlinarith [rpn (abnn (u x)) m]
        have hA2 : ψ' (u x) * (1 + |u x| ^ m) ≤ (1 + |u x|) ^ p := by
          calc
            ψ' (u x) * (1 + |u x| ^ m) ≤ (1 + |u x|) ^ β * (1 + |u x|) ^ m := mul_le_mul hψ'_le_pow h1um (by positivity) (by positivity)
            _ = (1 + |u x|) ^ (β + m) := (rpAdd (by positivity) _ _).symm
            _ = (1 + |u x|) ^ p := by congr 1; dsimp [β]; ring
        nlinarith [hA1, hA2]
      linarith
    · have h0 : η x = 0 := hη_out x hx
      have hd0 : ∀ i, dφ i x = 0 := fun i => hdφ_out i x hx
      simp [h0, hd0, rhs2, indNM hx]
  have hsum_int : IntegrableOn (fun x =>
      (∑ i : Fin (n + 2), fF m (fun j => g j x) i * dφ i x) + rhs2 x) (unitBall (n + 2)) volume :=
    hpde_int.add hrhs2_int
  have hint_le := intMono hL_int hsum_int hpt_bd
  rw [intAdd hpde_int hrhs2_int, hpde0, zero_add] at hint_le
  have hrhs2_eq : (∫ x in unitBall (n + 2), rhs2 x) = (1 + C_Y) * I_u := by
    dsimp [rhs2]
    rw [sIntInd (bMeas R), Set.inter_eq_self_of_subset_right hR_sub_unit, intCMul]
  rw [hrhs2_eq] at hint_le
  have hL_pull : (∫ x in unitBall (n + 2), (1 / 2) * (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2)) =
      (1 / 2) * ∫ x in unitBall (n + 2), (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
    rw [← intCMul]; congr 1; ext x; ring
  rw [hL_pull] at hint_le
  linarith

private lemma mosGrad {n : ℕ} {m r R p M : ℝ} (hm1 : 1 < m) (_hm2 : m < 2)
    (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hp : m ≤ p) (hM_ge1 : 1 ≤ M)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    (hu1p_int : IntegrableOn (fun x => (1 + |u x|) ^ p) (ball (n + 2) R) volume)
    {η : RN (n + 2) → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bd : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_out : ∀ x, x ∉ ball (n + 2) R → η x = 0)
    {Mη : ℝ} (hMη_nn : 0 ≤ Mη) (hMη_bd : ∀ i : Fin (n + 2), ∀ x, |fderiv ℝ η x (Pi.single i 1)| ≤ Mη)
    (h_energy_bd :
      ∫ x in unitBall (n + 2), (η x) ^ 2 * (min (1 + (u x) ^ 2) (1 + M ^ 2)) ^ ((p - m) / 2) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) ≤ 2 * (1 + 2 ^ (m - 1) * (2 * ((n : ℝ) + 2) * Mη) ^ m) * ∫ x in ball (n + 2) R, (1 + |u x|) ^ p)
    (i : Fin (n + 2))
    (hdv_mem_i : MemLp (fun x => fderiv ℝ (fun y => (η y) ^ 2) x (Pi.single i 1) * (∫ s in (0 : ℝ)..(u x), (min (1 + s ^ 2) (1 + M ^ 2)) ^ ((p - m) / (2 * m))) + (η x) ^ 2 * ((min (1 + (u x) ^ 2) (1 + M ^ 2)) ^ ((p - m) / (2 * m)) * g i x))
      (ENNReal.ofReal m) volume) :
    let d : ℝ := (n : ℝ) + 2
    let I_u : ℝ := ∫ x in ball (n + 2) R, (1 + |u x|) ^ p
    let C_Y : ℝ := 2 ^ (m - 1) * (2 * d * Mη) ^ m
    ∫ x : RN (n + 2), |fderiv ℝ (fun y => (η y) ^ 2) x (Pi.single i 1) * (∫ s in (0 : ℝ)..(u x), (min (1 + s ^ 2) (1 + M ^ 2)) ^ ((p - m) / (2 * m))) + (η x) ^ 2 * ((min (1 + (u x) ^ 2) (1 + M ^ 2)) ^ ((p - m) / (2 * m)) * g i x)| ^ m ≤
      (2 ^ m) * ((2 * Mη) ^ m + 2 * (1 + C_Y)) * I_u := by
  intro d I_u C_Y
  let β : ℝ := p - m
  have hm_pos : 0 < m := by linarith
  have hβ_nn : 0 ≤ β := by dsimp [β]; linarith
  have hmp_eq : m + β = p := by dsimp [β]; ring
  have hR_sub_unit : ball (n + 2) R ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono (by linarith) hR1.le
  let ρ : ℝ → ℝ := fun s => min (1 + s ^ 2) (1 + M ^ 2)
  let ψ' : ℝ → ℝ := fun t => (ρ t) ^ (β / 2)
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (ρ s) ^ (β / (2 * m))
  let W' : ℝ → ℝ := fun t => (ρ t) ^ (β / (2 * m))
  obtain ⟨_, hψ'_c, hψ'_b, _, _, hW'_b, hW'_pow, _, hW_le, _⟩ := mosTrunc (m := m) (β := β) (M := M) hm1 hβ_nn hM_ge1
  rw [hmp_eq] at hW_le
  let η2 : RN (n + 2) → ℝ := fun x => (η x) ^ 2
  have hη2_cd : ContDiff ℝ (⊤ : ℕ∞) η2 := hη_cd.pow 2
  have hη2_fd : ∀ x, fderiv ℝ η2 x (Pi.single i 1) = 2 * η x * fderiv ℝ η x (Pi.single i 1) := fun x => by
    have h1 := ((hη_cd.differentiable (by simp) x).hasFDerivAt).mul ((hη_cd.differentiable (by simp) x).hasFDerivAt)
    have heq : η2 = η * η := by ext y; dsimp [η2]; simp [sq]
    rw [heq, h1.fderiv]; simp; ring
  let dvi : RN (n + 2) → ℝ := fun x => fderiv ℝ η2 x (Pi.single i 1) * W (u x) + η2 x * (W' (u x) * g i x)
  have hdvi_out : ∀ x, x ∉ ball (n + 2) R → dvi x = 0 := fun x hx => by
    simp [dvi, hη2_fd x, η2, hη_out x hx]
  have hi_dv : Integrable (fun x : RN (n + 2) => |dvi x| ^ m) volume := ((mlpIff hm_pos).mp hdv_mem_i).2
  have hsplit_ball : ∫ x : RN (n + 2), |dvi x| ^ m = ∫ x in unitBall (n + 2), |dvi x| ^ m := by
    rw [← intInd (uBMeas _)]
    congr 1; ext x
    by_cases hx : x ∈ unitBall (n + 2)
    · rw [indM hx]
    · rw [indNM hx, hdvi_out x (fun hR => hx (hR_sub_unit hR)), abs_zero, rp0 hm_pos.ne']
  change ∫ x : RN (n + 2), |dvi x| ^ m ≤ _
  rw [hsplit_ball]
  let T1 : RN (n + 2) → ℝ := fun x => (ball (n + 2) R).indicator (fun y => (2 * Mη) ^ m * (1 + |u y|) ^ p) x
  let T2 : RN (n + 2) → ℝ := fun x => (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2)
  have hT1_int : IntegrableOn T1 (unitBall (n + 2)) volume := ((hu1p_int.const_mul ((2 * Mη) ^ m)).integrable_indicator (bMeas R)).integrableOn
  have hT2_int : IntegrableOn T2 (unitBall (n + 2)) volume := by
    have hgm_int : ∀ j : Fin (n + 2), IntegrableOn (fun x => |g j x| ^ m) (unitBall (n + 2)) volume :=
      fun j => ((mlpIff hm_pos).mp (hsol.1.2.1 j)).2
    have h1G_int : IntegrableOn (fun x => (1 + eucNormSq (fun j => g j x)) ^ (m / 2)) (unitBall (n + 2)) volume := by
      have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
      refine (((integrable_const (1 : ℝ)).add (intFsum Finset.univ fun j _ => hgm_int j)).const_mul
        ((((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2))).mono'
        ((aesmC.add (aesmFsum _ fun j _ =>
          (hsol.1.2.1 j).aestronglyMeasurable.pow 2)).pow_const (m / 2))
        (aeAll _ fun x => by
          rw [rnn (rpn (by linarith [eSq_nn (fun j => g j x)]) _)]
          exact eSqRpowLe hm_pos _)
    refine (h1G_int.const_mul ((1 + M ^ 2) ^ (β / 2))).mono'
      ((hη2_cd.continuous.aestronglyMeasurable.mul
        (hψ'_c.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable)).mul h1G_int.aestronglyMeasurable)
      (aeAll _ fun x => ?_)
    have hnnT2 : 0 ≤ (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := mnn (mnn (sqnn _) (le_trans zero_le_one (hψ'_b (u x)).1))
        (rpn (by linarith [eSq_nn (fun j => g j x)]) _)
    rw [rnn hnnT2]
    have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
    exact mlmr (by nlinarith [(hψ'_b (u x)).2, le_trans zero_le_one (hψ'_b (u x)).1])
      (rpn (by linarith [eSq_nn (fun j => g j x)]) _)
  have hpt_dv : ∀ x : RN (n + 2), |dvi x| ^ m ≤ 2 ^ m * (T1 x + T2 x) := by
    intro x
    by_cases hx : x ∈ ball (n + 2) R
    · let a := fderiv ℝ η2 x (Pi.single i 1) * W (u x)
      let b := η2 x * (W' (u x) * g i x)
      have hab : |a + b| ^ m ≤ 2 ^ m * (|a| ^ m + |b| ^ m) := by
        have h1 : |a + b| ≤ 2 * max |a| |b| := by
          have := abs_add_le a b; linarith [le_max_left |a| |b|, le_max_right |a| |b|]
        have h2 := rple (abnn _) h1 hm_pos.le
        rw [mulRp (by norm_num) (le_trans (abnn _) (le_max_right _ _))] at h2
        rcases max_choice |a| |b| with hmax | hmax
        · rw [hmax] at h2; nlinarith [rpn (abnn b) m, rpn (by norm_num : (0 : ℝ) ≤ 2) m]
        · rw [hmax] at h2; nlinarith [rpn (abnn a) m, rpn (by norm_num : (0 : ℝ) ≤ 2) m]
      have ha_bd : |a| ^ m ≤ T1 x := by
        dsimp [a, T1]; rw [indM hx, hη2_fd x, abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hη_bd x).1]
        have hA : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| ≤ 2 * Mη := by
          nlinarith [(hη_bd x).1, (hη_bd x).2, hMη_bd i x]
        have h1 : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |W (u x)| ≤ (2 * Mη) * |W (u x)| := mlmr hA (abnn _)
        have hnn_a : 0 ≤ 2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |W (u x)| := mnn (mnn (mnn (by norm_num) (hη_bd x).1) (abnn _)) (abnn _)
        calc
          (2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |W (u x)|) ^ m
            ≤ ((2 * Mη) * |W (u x)|) ^ m := rple hnn_a h1 hm_pos.le
          _ = (2 * Mη) ^ m * |W (u x)| ^ m := mulRp (by positivity) (abnn _)
          _ ≤ (2 * Mη) ^ m * (1 + |u x|) ^ p := mlml (hW_le (u x)) (by positivity)
      have hb_bd : |b| ^ m ≤ T2 x := by
        dsimp [b, η2, T2]
        have hW'_nn : 0 ≤ W' (u x) := le_trans zero_le_one (hW'_b (u x)).1
        rw [abs_mul, abs_mul, abOfNn (sqnn (η x)), abOfNn hW'_nn, mulRp (sqnn _) (mnn hW'_nn (abnn _)), mulRp hW'_nn (abnn _), hW'_pow]
        have hη_pow2 : ((η x) ^ 2) ^ m ≤ (η x) ^ 2 := by
          have hsq_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
          rcases eq_or_lt_of_le (sqnn (η x)) with h0 | hpos
          · rw [← h0, rp0 hm_pos.ne']
          · calc
              ((η x) ^ 2) ^ m ≤ ((η x) ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hsq_le1 hm1.le
              _ = (η x) ^ 2 := rp1 _
        have hgi_le : |g i x| ^ m ≤ (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
          have h1 : (g i x) ^ 2 ≤ 1 + eucNormSq (fun j => g j x) := (Finset.single_le_sum (f := fun j => (g j x) ^ 2) (fun _ _ => sqnn _) (Finset.mem_univ i)).trans
              (by dsimp [eucNormSq]; linarith)
          calc
            |g i x| ^ m = ((g i x) ^ 2) ^ (m / 2) := by
              rw [← sq_abs, ← rpNat, ← rpMul (abnn _)]; congr 1; push_cast; ring
            _ ≤ (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := rple (sqnn _) h1 (by positivity)
        have hψ'_nn := le_trans zero_le_one (hψ'_b (u x)).1
        have h1 : ((η x) ^ 2) ^ m * (ψ' (u x) * |g i x| ^ m) ≤ (η x) ^ 2 * (ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2)) := by
          gcongr
        linarith
      have : |dvi x| ^ m = |a + b| ^ m := rfl
      rw [this]
      nlinarith [hab, ha_bd, hb_bd, rpn (by norm_num : (0 : ℝ) ≤ 2) m]
    · rw [hdvi_out x hx, abs_zero, rp0 hm_pos.ne']
      have hT1_nn : 0 ≤ T1 x := Set.indicator_nonneg (fun _ _ => by positivity) x
      have hT2_nn : 0 ≤ T2 x := mnn (mnn (sqnn _) (le_trans zero_le_one (hψ'_b (u x)).1))
        (rpn (by linarith [eSq_nn (fun j => g j x)]) _)
      positivity
  have hsum_int : IntegrableOn (fun x => 2 ^ m * (T1 x + T2 x)) (unitBall (n + 2)) volume := (hT1_int.add hT2_int).const_mul (2 ^ m)
  calc
    ∫ x in unitBall (n + 2), |dvi x| ^ m
      ≤ ∫ x in unitBall (n + 2), 2 ^ m * (T1 x + T2 x) := intMono hi_dv.integrableOn hsum_int hpt_dv
    _ = 2 ^ m * ((∫ x in unitBall (n + 2), T1 x) + (∫ x in unitBall (n + 2), T2 x)) := by
        rw [intCMul, intAdd hT1_int hT2_int]
    _ ≤ 2 ^ m * ((2 * Mη) ^ m * I_u + 2 * (1 + C_Y) * I_u) := by
        have hT1_eq : (∫ x in unitBall (n + 2), T1 x) = (2 * Mη) ^ m * I_u := by
          dsimp [T1]
          rw [sIntInd (bMeas R), Set.inter_eq_self_of_subset_right hR_sub_unit, intCMul]
        rw [hT1_eq]
        gcongr
    _ = (2 ^ m) * ((2 * Mη) ^ m + 2 * (1 + C_Y)) * I_u := by ring

private lemma mosLvl {n : ℕ} {m r R p M : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hp : m ≤ p) (hM_ge1 : 1 ≤ M)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    (hu_Lp : MemLp u (ENNReal.ofReal p) (volume.restrict (ball (n + 2) R)))
    (hu1p_int : IntegrableOn (fun x => (1 + |u x|) ^ p) (ball (n + 2) R) volume)
    {η : RN (n + 2) → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bd : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_one : ∀ x ∈ ball (n + 2) r, η x = 1)
    (hη_out : ∀ x, x ∉ ball (n + 2) R → η x = 0)
    {Mη : ℝ} (hMη_nn : 0 ≤ Mη) (hMη_bd : ∀ i : Fin (n + 2), ∀ x, |fderiv ℝ η x (Pi.single i 1)| ≤ Mη) :
    let d : ℝ := (n : ℝ) + 2
    let dm1 : ℝ := (n : ℝ) + 1
    let ms : ℝ := d * m / (d - m)
    let p' : ℝ := p * d / (d - m)
    let I_u : ℝ := ∫ x in ball (n + 2) R, (1 + |u x|) ^ p
    let C_Y : ℝ := 2 ^ (m - 1) * (2 * d * Mη) ^ m
    let s_sob : ℝ := m * dm1 / (d - m)
    let C_grad : ℝ := (2 ^ m) * ((2 * Mη) ^ m + 2 * (1 + C_Y)) * I_u
    ∫ x in ball (n + 2) r, (min |u x| M) ^ p' ≤ (p / m) ^ ms * (s_sob * d * C_grad ^ (1 / m)) ^ ms := by
  intro d dm1 ms p' I_u C_Y s_sob C_grad
  let β : ℝ := p - m
  have hd_ge2 : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdm_pos : 0 < d - m := by linarith
  have hm_pos : 0 < m := by linarith
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by dsimp [p']; positivity
  have hms_pos : 0 < ms := by dsimp [ms]; positivity
  have hβ_nn : 0 ≤ β := by dsimp [β]; linarith
  have hmp_eq : m + β = p := by dsimp [β]; ring
  have hR_sub_unit : ball (n + 2) R ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono (by linarith) hR1.le
  have hr_sub_R : ball (n + 2) r ⊆ ball (n + 2) R := bMono hr.le hrR.le
  have hIu_nn : 0 ≤ I_u := intnn fun _ => rpn (by positivity) _
  have hCY_nn : 0 ≤ C_Y := by positivity
  have hCgrad_nn : 0 ≤ C_grad := by positivity
  let ρ : ℝ → ℝ := fun s => min (1 + s ^ 2) (1 + M ^ 2)
  let ψ' : ℝ → ℝ := fun t => (ρ t) ^ (β / 2)
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (ρ s) ^ (β / (2 * m))
  let W' : ℝ → ℝ := fun t => (ρ t) ^ (β / (2 * m))
  obtain ⟨_, hψ'_c, hψ'_b, hW_d, hW'_c, hW'_b, hW'_pow, _, hW_le, hW_low⟩ := mosTrunc (m := m) (β := β) (M := M) hm1 hβ_nn hM_ge1
  rw [hmp_eq] at hW_le hW_low
  let η2 : RN (n + 2) → ℝ := fun x => (η x) ^ 2
  have hη2_cd : ContDiff ℝ (⊤ : ℕ∞) η2 := hη_cd.pow 2
  have hη2_fd : ∀ i x, fderiv ℝ η2 x (Pi.single i 1) = 2 * η x * fderiv ℝ η x (Pi.single i 1) := by
    intro i x
    have h1 := ((hη_cd.differentiable (by simp) x).hasFDerivAt).mul ((hη_cd.differentiable (by simp) x).hasFDerivAt)
    have heq : η2 = η * η := by ext y; dsimp [η2]; simp [sq]
    rw [heq, h1.fderiv]; simp; ring
  have hLW_nn : 0 ≤ (1 + M ^ 2) ^ (β / (2 * m)) := by positivity
  have hW_wd : ∀ i, HasWeakPartialBall (fun x => W (u x)) (fun x => W' (u x) * g i x) i := fun i =>
    wpCompC1 hm1 hsol.1 hW_d hW'_c hLW_nn
      (fun t => by rw [abOfNn (le_trans zero_le_one (hW'_b t).1)]; exact (hW'_b t).2) i
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW_d t).continuousAt
  have hW_lin : ∀ t, |W t| ≤ (1 + M ^ 2) ^ (β / (2 * m)) * |t| := fun t => by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := W') (C := (1 + M ^ 2) ^ (β / (2 * m))) fun s _ => by
        rw [rnn (le_trans zero_le_one (hW'_b s).1)]; exact (hW'_b s).2
    simpa [W, W', rnabs, sub_zero, mul_comm] using hnorm
  have h_energy_bd :
      ∫ x in unitBall (n + 2), (η x) ^ 2 * ψ' (u x) * (1 + eucNormSq (fun j => g j x)) ^ (m / 2) ≤ 2 * (1 + C_Y) * I_u :=
    mosEn hm1 hm2 hr hrR hR1 hp hM_ge1 hsol hu1p_int hη_cd hη_bd hη_out hMη_nn hMη_bd
  have hu_m : MemLp ((unitBall (n + 2)).indicator u) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr hsol.1.1
  let v : RN (n + 2) → ℝ := fun x => η2 x * W (u x)
  let dv : Fin (n + 2) → RN (n + 2) → ℝ :=
    fun i x => fderiv ℝ η2 x (Pi.single i 1) * W (u x) + η2 x * (W' (u x) * g i x)
  have hv_mem : MemLp v (ENNReal.ofReal m) volume := by
    have hmeas : AEStronglyMeasurable v volume := by
      have h1 : v = fun x => η2 x * W ((unitBall (n + 2)).indicator u x) := by
        ext x; by_cases hx : x ∈ ball (n + 2) R
        · rw [indM (hR_sub_unit hx)]
        · simp [v, η2, hη_out x hx]
      rw [h1]
      exact hη2_cd.continuous.aestronglyMeasurable.mul (hW_cont.comp_aestronglyMeasurable hu_m.aestronglyMeasurable)
    refine (hu_m.const_mul ((1 + M ^ 2) ^ (β / (2 * m)))).mono hmeas (aeAll _ fun x => ?_)
    rw [rnabs, abs_mul, abOfNn (sqnn (η x))]
    by_cases hx : x ∈ ball (n + 2) R
    · rw [indM (hR_sub_unit hx)]
      have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
      calc
        (η x) ^ 2 * |W (u x)| ≤ 1 * ((1 + M ^ 2) ^ (β / (2 * m)) * |u x|) := mul_le_mul hη2_le1 (hW_lin (u x)) (abnn _) zero_le_one
        _ = ‖(1 + M ^ 2) ^ (β / (2 * m)) * u x‖ := by rw [one_mul, rnabs, abs_mul, abOfNn hLW_nn]
    · simp [hη_out x hx]; positivity
  have hdv_mem : ∀ i, MemLp (dv i) (ENNReal.ofReal m) volume := fun i => by
    have h1 : MemLp (fun x => fderiv ℝ η2 x (Pi.single i 1) * W (u x)) (ENNReal.ofReal m) volume := by
      have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ η2 x (Pi.single i 1) * W (u x)) volume := by
        have heq : (fun x => fderiv ℝ η2 x (Pi.single i 1) * W (u x)) =
            fun x => fderiv ℝ η2 x (Pi.single i 1) * W ((unitBall (n + 2)).indicator u x) := by
          ext x; by_cases hx : x ∈ ball (n + 2) R
          · rw [indM (hR_sub_unit hx)]
          · rw [hη2_fd i x, hη_out x hx]; simp
        rw [heq]
        exact (cdFd1 hη2_cd i).continuous.aestronglyMeasurable.mul
          (hW_cont.comp_aestronglyMeasurable hu_m.aestronglyMeasurable)
      refine (hu_m.const_mul (2 * Mη * (1 + M ^ 2) ^ (β / (2 * m)))).mono hmeas (aeAll _ fun x => ?_)
      rw [hη2_fd i x, rnabs]
      by_cases hx : x ∈ ball (n + 2) R
      · rw [indM (hR_sub_unit hx), abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hη_bd x).1]
        have hbd1 : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |W (u x)| ≤ 2 * Mη * (1 + M ^ 2) ^ (β / (2 * m)) * |u x| := by
          have hA : 2 * η x * |fderiv ℝ η x (Pi.single i 1)| ≤ 2 * Mη := by
            nlinarith [(hη_bd x).1, (hη_bd x).2, hMη_bd i x]
          calc
            2 * η x * |fderiv ℝ η x (Pi.single i 1)| * |W (u x)|
              ≤ (2 * Mη) * ((1 + M ^ 2) ^ (β / (2 * m)) * |u x|) := mul_le_mul hA (hW_lin (u x)) (abnn _) (mnn (by norm_num) hMη_nn)
            _ = 2 * Mη * (1 + M ^ 2) ^ (β / (2 * m)) * |u x| := by ring
        refine hbd1.trans_eq ?_
        rw [rnabs, abs_mul, abOfNn (mnn (mnn (by norm_num) hMη_nn) hLW_nn)]
      · rw [hη_out x hx]; simp; positivity
    have h2 : MemLp (fun x => η2 x * (W' (u x) * g i x)) (ENNReal.ofReal m) volume := by
      have hgi_m := (memLp_indicator_iff_restrict (uBMeas (n + 2))).mpr (hsol.1.2.1 i)
      have hmeas : AEStronglyMeasurable (fun x => η2 x * (W' (u x) * g i x)) volume := by
        have heq : (fun x => η2 x * (W' (u x) * g i x)) =
            fun x => η2 x * (W' ((unitBall (n + 2)).indicator u x) * (unitBall (n + 2)).indicator (g i) x) := by
          ext x; by_cases hx : x ∈ ball (n + 2) R
          · rw [indM (hR_sub_unit hx), indM (hR_sub_unit hx)]
          · simp [η2, hη_out x hx]
        rw [heq]
        exact hη2_cd.continuous.aestronglyMeasurable.mul
          ((hW'_c.comp_aestronglyMeasurable hu_m.aestronglyMeasurable).mul hgi_m.aestronglyMeasurable)
      refine (hgi_m.const_mul ((1 + M ^ 2) ^ (β / (2 * m)))).mono hmeas (aeAll _ fun x => ?_)
      rw [rnabs, abs_mul, abs_mul, abOfNn (sqnn (η x))]
      by_cases hx : x ∈ ball (n + 2) R
      · rw [indM (hR_sub_unit hx), abOfNn (le_trans zero_le_one (hW'_b (u x)).1)]
        have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_bd x).1, (hη_bd x).2]
        calc
          (η x) ^ 2 * (W' (u x) * |g i x|) ≤ 1 * ((1 + M ^ 2) ^ (β / (2 * m)) * |g i x|) := mul_le_mul hη2_le1 (mlmr (hW'_b (u x)).2 (abnn _))
              (mnn (le_trans zero_le_one (hW'_b (u x)).1) (abnn _)) zero_le_one
          _ = ‖(1 + M ^ 2) ^ (β / (2 * m)) * g i x‖ := by rw [one_mul, rnabs, abs_mul, abOfNn hLW_nn]
      · simp [hη_out x hx]; positivity
    exact h1.add h2
  have hv_out : ∀ x, x ∉ ball (n + 2) R → v x = 0 := fun x hx => by simp [v, η2, hη_out x hx]
  have hdv_out : ∀ i x, x ∉ ball (n + 2) R → dv i x = 0 := fun i x hx => by
    simp [dv, hη2_fd i x, η2, hη_out x hx]
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  have hWu_int : IntegrableOn (fun x => W (u x)) (unitBall (n + 2)) volume := by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    exact ((hsol.1.1.integrable hm_one).norm.const_mul ((1 + M ^ 2) ^ (β / (2 * m)))).mono'
      (hW_cont.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable)
      (aeAll _ fun x => by simpa [rnabs] using hW_lin (u x))
  have hW'g_int : ∀ i, IntegrableOn (fun x => W' (u x) * g i x) (unitBall (n + 2)) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    exact (((hsol.1.2.1 i).integrable hm_one).norm.const_mul ((1 + M ^ 2) ^ (β / (2 * m)))).mono'
      ((hW'_c.comp_aestronglyMeasurable hsol.1.1.aestronglyMeasurable).mul (hsol.1.2.1 i).aestronglyMeasurable)
      (aeAll _ fun x => by
        rw [rnabs, abs_mul, abOfNn (le_trans zero_le_one (hW'_b (u x)).1)]
        exact mlmr (hW'_b (u x)).2 (abnn _))
  have hv_wd : ∀ i, HasWeakPartialBall v (dv i) i := fun i =>
    wpMulSm hη2_cd hWu_int (hW'g_int i) (hW_wd i)
  obtain ⟨hv_ms_mem, hv_sob⟩ := sobW1m hm1 hm2 (by linarith) hR1 hv_mem hdv_mem hv_out hdv_out hv_wd
  have hdv_bd : ∀ i : Fin (n + 2), ∫ x : RN (n + 2), |dv i x| ^ m ≤ C_grad := fun i =>
    mosGrad hm1 hm2 hr hrR hR1 hp hM_ge1 hsol hu1p_int hη_cd hη_bd hη_out hMη_nn hMη_bd
      h_energy_bd i (hdv_mem i)
  have hv_ms_bd : ∫ x : RN (n + 2), |v x| ^ ms ≤ (s_sob * d * C_grad ^ (1 / m)) ^ ms := by
    have hsum_le : s_sob * ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |dv i x| ^ m) ^ (1 / m) ≤ s_sob * d * C_grad ^ (1 / m) := by
      have h1 : ∑ i : Fin (n + 2), (∫ x : RN (n + 2), |dv i x| ^ m) ^ (1 / m) ≤ ∑ _i : Fin (n + 2), C_grad ^ (1 / m) := Finset.sum_le_sum fun i _ => rple (intnn fun _ => rpn (abnn _) _)
          (hdv_bd i) (by positivity)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hd_cast : ((n + 2 : ℕ) : ℝ) = d := by dsimp [d]; push_cast; rfl
      rw [hd_cast] at h1
      have hs_nn : 0 ≤ s_sob := by dsimp [s_sob, dm1]; positivity
      nlinarith
    have h2 := rple (rpn (intnn fun _ => rpn (abnn _) _) _)
      (hv_sob.trans hsum_le) hms_pos.le
    have hinv : ((d - m) / (d * m)) * ms = 1 := by
      dsimp [ms]; field_simp [hdm_pos.ne', hm_pos.ne', (by linarith : d ≠ 0)]
    rwa [← rpMul (intnn fun _ => rpn (abnn _) _), hinv, rp1] at h2
  have hmin_int : IntegrableOn (fun x => (min |u x| M) ^ p') (ball (n + 2) r) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (n + 2) r)) := bFin r
    refine (integrable_const (M ^ p')).mono'
      (((hu_Lp.aestronglyMeasurable.mono_measure (resMono hr_sub_R le_rfl)).abs.min
        aesmC).pow_const p') (aeAll _ fun x => ?_)
    rw [rnn (rpn (le_min (abnn _) (by linarith)) _)]
    exact rple (le_min (abnn _) (by linarith)) (min_le_right _ _) hp'_pos.le
  have hpt_r : ∀ x ∈ ball (n + 2) r, (min |u x| M) ^ p' ≤ (p / m) ^ ms * |v x| ^ ms := by
    intro x hx
    have hv_eq : |v x| = |W (u x)| := by dsimp [v, η2]; rw [hη_one x hx]; simp
    rw [hv_eq]
    have hlow := hW_low (u x)
    have hpow := rple (by positivity) hlow hms_pos.le
    rw [mulRp (by positivity) (rpn (le_min (abnn _) (by linarith)) _), ← rpMul (le_min (abnn _) (by linarith))] at hpow
    have hexp : (p / m) * ms = p' := by dsimp [ms, p']; field_simp [hm_pos.ne', hdm_pos.ne']
    rw [hexp] at hpow
    have hmul := mlml hpow (rpn (by positivity : 0 ≤ p / m) ms)
    have hinv_pm : (p / m) ^ ms * (m / p) ^ ms = 1 := by
      rw [← mulRp (by positivity) (by positivity)]
      have : (p / m) * (m / p) = 1 := by field_simp [hp_pos.ne', hm_pos.ne']
      rw [this, Real.one_rpow]
    have hL_simp : (p / m) ^ ms * ((m / p) ^ ms * (min |u x| M) ^ p') = (min |u x| M) ^ p' := by
      rw [← mul_assoc, hinv_pm, one_mul]
    rwa [hL_simp] at hmul
  have hv_ms_int : Integrable (fun x : RN (n + 2) => |v x| ^ ms) volume := ((mlpIff hms_pos).mp hv_ms_mem).2
  calc
    ∫ x in ball (n + 2) r, (min |u x| M) ^ p'
      ≤ ∫ x in ball (n + 2) r, (p / m) ^ ms * |v x| ^ ms := setIntegral_mono_on hmin_int (hv_ms_int.integrableOn.const_mul _) (bMeas r) hpt_r
    _ = (p / m) ^ ms * ∫ x in ball (n + 2) r, |v x| ^ ms := intCMul _ _
    _ ≤ (p / m) ^ ms * ∫ x : RN (n + 2), |v x| ^ ms := mlml (setIntegral_le_integral hv_ms_int (aeAll _ fun _ => rpn (abnn _) _))
          (by positivity)
    _ ≤ (p / m) ^ ms * (s_sob * d * C_grad ^ (1 / m)) ^ ms := mlml hv_ms_bd (by positivity)

private lemma mosStep {n : ℕ} {m r R p : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hp : m ≤ p)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    (hu_Lp : MemLp u (ENNReal.ofReal p) (volume.restrict (ball (n + 2) R))) :
    MemLp u (ENNReal.ofReal (p * ((n : ℝ) + 2) / (((n : ℝ) + 2) - m)))
      (volume.restrict (ball (n + 2) r)) := by
  let d : ℝ := (n : ℝ) + 2
  let dm1 : ℝ := (n : ℝ) + 1
  let ms : ℝ := d * m / (d - m)
  let p' : ℝ := p * d / (d - m)
  have hd_ge2 : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdm_pos : 0 < d - m := by linarith
  have hm_pos : 0 < m := by linarith
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by dsimp [p']; positivity
  obtain ⟨η, hη_cd, hη_cs, _, hη_bd, hη_one, hη_out⟩ := bCut (n := n + 2) hr hrR
  have hη'_bd_ex : ∃ Mη : ℝ, 0 ≤ Mη ∧ ∀ i : Fin (n + 2), ∀ x : RN (n + 2),
      |fderiv ℝ η x (Pi.single i 1)| ≤ Mη := by
    have hex : ∀ i : Fin (n + 2), ∃ M : ℝ, ∀ x : RN (n + 2), |fderiv ℝ η x (Pi.single i 1)| ≤ M := by
      intro i
      have hcd_i := cdFd1 hη_cd i
      have hcs_i : HasCompactSupport (fun x => fderiv ℝ η x (Pi.single i 1)) := hcsSub hη_cs ((subTs _).trans (tsFd1Sub η i))
      obtain ⟨M0, hM0⟩ := hcs_i.exists_bound_of_continuousOn hcd_i.continuous.continuousOn
      refine ⟨max M0 0, fun x => ?_⟩
      by_cases hx : x ∈ tsupport (fun y => fderiv ℝ η y (Pi.single i 1))
      · exact (rnabs _ ▸ hM0 x hx).trans (le_max_left _ _)
      · have h0 : fderiv ℝ η x (Pi.single i 1) = 0 := by by_contra hne; exact hx (subTs _ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    choose Mi hMi using hex
    refine ⟨max (∑ i : Fin (n + 2), max (Mi i) 0) 0, le_max_right _ _, fun i x => ?_⟩
    exact ((hMi i x).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun j _ => le_max_right (Mi j) 0) (Finset.mem_univ i)).trans (le_max_left _ _))
  obtain ⟨Mη, hMη_nn, hMη_bd⟩ := hη'_bd_ex
  have hr_sub_R : ball (n + 2) r ⊆ ball (n + 2) R := bMono hr.le hrR.le
  have hu1p_int : IntegrableOn (fun x => (1 + |u x|) ^ p) (ball (n + 2) R) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (n + 2) R)) := bFin R
    have h1 : MemLp (fun x => (1 : ℝ) + |u x|) (ENNReal.ofReal p) (volume.restrict (ball (n + 2) R)) := (memLp_const (1 : ℝ)).add hu_Lp.norm
    have hi := ((mlpIff hp_pos).mp h1).2
    refine hi.congr (aeAll _ fun x => ?_)
    dsimp only; rw [abOfNn (by positivity)]
  let I_u : ℝ := ∫ x in ball (n + 2) R, (1 + |u x|) ^ p
  let C_Y : ℝ := 2 ^ (m - 1) * (2 * d * Mη) ^ m
  let s_sob : ℝ := m * dm1 / (d - m)
  let C_grad : ℝ := (2 ^ m) * ((2 * Mη) ^ m + 2 * (1 + C_Y)) * I_u
  let C_tot : ℝ := (p / m) ^ ms * (s_sob * d * C_grad ^ (1 / m)) ^ ms
  have hM_bound : ∀ k : ℕ, ∫ x in ball (n + 2) r, (min |u x| ((k : ℝ) + 1)) ^ p' ≤ C_tot := fun k =>
    mosLvl hm1 hm2 hr hrR hR1 hp (by linarith [Nat.cast_nonneg (α := ℝ) k])
      hsol hu_Lp hu1p_int hη_cd hη_bd hη_one hη_out hMη_nn hMη_bd
  have hu_meas_r : AEStronglyMeasurable u (volume.restrict (ball (n + 2) r)) := hu_Lp.aestronglyMeasurable.mono_measure (resMono hr_sub_R le_rfl)
  let g_seq : ℕ → RN (n + 2) → ℝ≥0∞ := fun k x => ENNReal.ofReal ((min |u x| ((k : ℝ) + 1)) ^ p')
  have hg_mono : Monotone g_seq := fun j k hjk x => by
    refine ofRLe (rple (le_min (abnn _) (by positivity)) ?_ hp'_pos.le)
    exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hjk 1)
  have hg_meas : ∀ k, AEMeasurable (g_seq k) (volume.restrict (ball (n + 2) r)) := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hu_meas_r.abs.min aesmC).pow_const p').aemeasurable)
  have hsup_eq : ∀ x : RN (n + 2), (⨆ k : ℕ, g_seq k x) = ENNReal.ofReal (|u x| ^ p') := by
    intro x
    apply le_antisymm
    · refine iSup_le fun k => ofRLe
        (rple (le_min (abnn _) (by positivity)) (min_le_left _ _) hp'_pos.le)
    · obtain ⟨k, hk⟩ := exists_nat_gt |u x|
      refine le_trans ?_ (le_iSup (fun j => g_seq j x) k)
      dsimp [g_seq]
      rw [min_eq_left (by linarith)]
  have hlint_bd : (∫⁻ x in ball (n + 2) r, ENNReal.ofReal (|u x| ^ p')) ≤ ENNReal.ofReal C_tot := by
    have heq : (fun x => ENNReal.ofReal (|u x| ^ p')) = fun x => ⨆ k : ℕ, g_seq k x := funext fun x => (hsup_eq x).symm
    rw [heq, lintegral_iSup' hg_meas (aeAll _ fun x j k hjk => hg_mono hjk x)]
    refine iSup_le fun k => ?_
    have hmin_int : IntegrableOn (fun x => (min |u x| ((k : ℝ) + 1)) ^ p') (ball (n + 2) r) volume := by
      have : IsFiniteMeasure (volume.restrict (ball (n + 2) r)) := bFin r
      refine (integrable_const (((k : ℝ) + 1) ^ p')).mono'
        (((hu_meas_r.abs.min aesmC).pow_const p')) (aeAll _ fun x => ?_)
      rw [rnn (rpn (le_min (abnn _) (by positivity)) _)]
      exact rple (le_min (abnn _) (by positivity)) (min_le_right _ _) hp'_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
      (aeAll _ fun _ => rpn (le_min (abnn _) (by positivity)) _)]
    exact ofRLe (hM_bound k)
  refine (mlpIff hp'_pos).mpr ⟨hu_meas_r, ⟨(hu_meas_r.abs).pow_const p', ?_⟩⟩
  unfold HasFiniteIntegral
  have heq : (fun x => ‖|u x| ^ p'‖ₑ) = fun x => ENNReal.ofReal (|u x| ^ p') := by
    ext x; rw [← ofReal_norm, rnn (rpn (abnn _) _)]
  rw [heq]
  exact lt_of_le_of_lt hlint_bd ENNReal.ofReal_lt_top

private lemma weakSol_memLp_conj {n : ℕ} {m r : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr : 0 < r) (hr1 : r < 1)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g) :
    MemLp u (ENNReal.ofReal (m / (m - 1))) (volume.restrict (ball (n + 2) r)) := by
  let d : ℝ := (n : ℝ) + 2
  let θ : ℝ := d / (d - m)
  have hd_ge2 : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdm_pos : 0 < d - m := by linarith
  have hm_pos : 0 < m := by linarith
  have hθ_gt1 : 1 < θ := by dsimp [θ]; rw [one_lt_div hdm_pos]; linarith
  have hiter : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s < 1 → MemLp u (ENNReal.ofReal (m * θ ^ k)) (volume.restrict (ball (n + 2) s)) := by
    intro k
    induction k with
    | zero =>
      intro s hs0 hs1
      simp only [pow_zero, mul_one]
      have hsub : ball (n + 2) s ⊆ unitBall (n + 2) := by
        rw [← b1Eq]; exact bMono hs0.le hs1.le
      exact hsol.1.1.mono_measure (resMono hsub le_rfl)
    | succ k ih =>
      intro s hs0 hs1
      have hmid0 : 0 < (s + 1) / 2 := by linarith
      have hmid_gt : s < (s + 1) / 2 := by linarith
      have hmid1 : (s + 1) / 2 < 1 := by linarith
      have hp_ge : m ≤ m * θ ^ k := by
        have h1 : (1 : ℝ) ≤ θ ^ k := one_le_pow₀ hθ_gt1.le
        nlinarith
      have hnext := mosStep hm1 hm2 hs0 hmid_gt hmid1 hp_ge hsol (ih ((s + 1) / 2) hmid0 hmid1)
      have hexp : m * θ ^ k * ((n : ℝ) + 2) / (((n : ℝ) + 2) - m) = m * θ ^ (k + 1) := by
        dsimp [θ, d]; rw [pow_succ]; ring
      rwa [hexp] at hnext
  have hlim : Tendsto (fun k : ℕ => m * θ ^ k) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hθ_gt1).const_mul_atTop hm_pos
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp hlim (m / (m - 1))).exists
  have : IsFiniteMeasure (volume.restrict (ball (n + 2) r)) := bFin r
  exact (hiter K r hr hr1).mono_exponent (ofRLe hK)


/-! ### Section 4: Algebraic Flux Bounds and Uniform $\zeta^4$-Cutoff Difference-Quotient Estimate -/

private noncomputable def Wp {n : ℕ} (p q : RN n) : ℝ := Real.sqrt (1 + eucNormSq p + eucNormSq q)

private lemma Wp_ge1 {n : ℕ} (p q : RN n) : 1 ≤ Wp p q := by
  dsimp [Wp]
  have h1 : (1 : ℝ) ≤ 1 + eucNormSq p + eucNormSq q := by
    linarith [eSq_nn p, eSq_nn q]
  simpa using Real.sqrt_le_sqrt h1

private lemma Wp_pos {n : ℕ} (p q : RN n) : 0 < Wp p q := lt_of_lt_of_le zero_lt_one (Wp_ge1 p q)

private lemma Wp_sq {n : ℕ} (p q : RN n) : (Wp p q) ^ 2 = 1 + eucNormSq p + eucNormSq q := Real.sq_sqrt (by linarith [eSq_nn p, eSq_nn q])

private lemma fFCoerc {n : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (p q : RN n) :
    (m - 1) * (Wp p q) ^ (m - 2) * eucNormSq (p - q) ≤ ∑ i : Fin n, (fF m p i - fF m q i) * (p i - q i) := by
  let v : RN n := p - q
  let γ : ℝ → RN n := fun t => q + t • v
  let A : ℝ → ℝ := fun t => 1 + eucNormSq (γ t)
  let B : ℝ → ℝ := fun t => ∑ i : Fin n, γ t i * v i
  let Φ : ℝ → ℝ := fun t => (A t) ^ (m / 2 - 1) * B t
  have hA_ge1 : ∀ t, 1 ≤ A t := fun t => by dsimp [A]; linarith [eSq_nn (γ t)]
  have hA_pos : ∀ t, 0 < A t := fun t => lt_of_lt_of_le zero_lt_one (hA_ge1 t)
  have hγ_deriv : ∀ (i : Fin n) (t : ℝ), HasDerivAt (fun s => γ s i) (v i) t := fun i t => by
    have heq : (fun s => γ s i) = fun s => q i + s * v i := by ext s; simp [γ]
    rw [heq]
    have h := (hasDerivAt_const t (q i)).add ((hasDerivAt_id t).mul_const (v i))
    rw [zero_add, one_mul] at h
    exact h
  have hA_deriv : ∀ t, HasDerivAt A (2 * B t) t := fun t => by
    have hsum : HasDerivAt (fun s => ∑ i : Fin n, (γ s i) ^ 2) (∑ i : Fin n, 2 * (γ t i) ^ 1 * v i) t := HasDerivAt.fun_sum fun i _ => (hγ_deriv i t).pow 2
    have h1 : HasDerivAt A (0 + ∑ i : Fin n, 2 * (γ t i) ^ 1 * v i) t := (hasDerivAt_const t (1 : ℝ)).add hsum
    have heq : 0 + ∑ i : Fin n, 2 * (γ t i) ^ 1 * v i = 2 * B t := by
      dsimp [B]; rw [zero_add, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    exact heq ▸ h1
  have hB_deriv : ∀ t, HasDerivAt B (eucNormSq v) t := fun t => by
    have hsum : HasDerivAt B (∑ i : Fin n, v i * v i) t := HasDerivAt.fun_sum fun i _ => (hγ_deriv i t).mul_const (v i)
    have heq : ∑ i : Fin n, v i * v i = eucNormSq v := by
      dsimp [eucNormSq]; refine Finset.sum_congr rfl fun i _ => by ring
    exact heq ▸ hsum
  let Φ' : ℝ → ℝ := fun t =>
    (A t) ^ (m / 2 - 2) * ((m - 2) * (B t) ^ 2 + A t * eucNormSq v)
  have hΦ_deriv : ∀ t, HasDerivAt Φ (Φ' t) t := fun t => by
    have hrp : HasDerivAt (fun s => (A s) ^ (m / 2 - 1))
        ((m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * B t)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (hA_pos t).ne')).comp t (hA_deriv t)
    have hmul : HasDerivAt Φ
        ((m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * B t) * B t + (A t) ^ (m / 2 - 1) * eucNormSq v) t :=
      hrp.mul (hB_deriv t)
    have heq : (m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * B t) * B t + (A t) ^ (m / 2 - 1) * eucNormSq v = Φ' t := by
      dsimp [Φ']
      have hsplit : (A t) ^ (m / 2 - 1) = (A t) ^ (m / 2 - 2) * A t := by
        conv_lhs => rw [show m / 2 - 1 = (m / 2 - 2) + 1 by ring]
        rw [rpAdd (hA_pos t), rp1]
      have hsub : m / 2 - 1 - 1 = m / 2 - 2 := by ring
      rw [hsplit, hsub]; ring
    exact heq ▸ hmul
  have hΦ'_cont : Continuous Φ' := by
    have hγ_c : ∀ i, Continuous (fun t => γ t i) := fun i => contC.add (contId.mul contC)
    have hA_c : Continuous A := contC.add (contFsum _ fun i _ => (hγ_c i).pow 2)
    have hB_c : Continuous B := contFsum _ fun i _ => (hγ_c i).mul contC
    exact (hA_c.rpow_const (fun t => Or.inl (hA_pos t).ne')).mul
      ((contC.mul (hB_c.pow 2)).add (hA_c.mul contC))
  have hΦ'_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, (m - 1) * (Wp p q) ^ (m - 2) * eucNormSq v ≤ Φ' t := by
    intro t ht
    have hcs : (B t) ^ 2 ≤ eucNormSq (γ t) * eucNormSq v := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (γ t) v
    have hcsA : (B t) ^ 2 ≤ A t * eucNormSq v := by
      dsimp [A]; nlinarith [eSq_nn v]
    have hbrack : (m - 1) * A t * eucNormSq v ≤ (m - 2) * (B t) ^ 2 + A t * eucNormSq v := by
      nlinarith
    have hA_le_W2 : A t ≤ (Wp p q) ^ 2 := by
      rw [Wp_sq]; dsimp [A, eucNormSq]
      have hpt : ∀ i : Fin n, (γ t i) ^ 2 ≤ (p i) ^ 2 + (q i) ^ 2 := fun i => by
        have hγi : γ t i = (1 - t) * q i + t * p i := by dsimp [γ, v]; ring
        rw [hγi]
        have hconv : ((1 - t) * q i + t * p i) ^ 2 ≤ (1 - t) * (q i) ^ 2 + t * (p i) ^ 2 := by
          have hid : (1 - t) * (q i) ^ 2 + t * (p i) ^ 2 - ((1 - t) * q i + t * p i) ^ 2 =
              t * (1 - t) * (p i - q i) ^ 2 := by ring
          have hnn : 0 ≤ t * (1 - t) * (p i - q i) ^ 2 := mnn (mnn ht.1 (by linarith [ht.2])) (sqnn _)
          linarith
        nlinarith [ht.1, ht.2, sqnn (p i), sqnn (q i)]
      linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i, Finset.sum_add_distrib (s := Finset.univ) (f := fun i => (p i) ^ 2) (g := fun i => (q i) ^ 2)]
    have hpow_lb : (Wp p q) ^ (m - 2) ≤ (A t) ^ (m / 2 - 1) := by
      have h1 : ((Wp p q) ^ 2) ^ (m / 2 - 1) ≤ (A t) ^ (m / 2 - 1) := Real.rpow_le_rpow_of_nonpos (hA_pos t) hA_le_W2 (by linarith)
      have h2 : ((Wp p q) ^ 2) ^ (m / 2 - 1) = (Wp p q) ^ (m - 2) := by
        rw [← rpNat, ← rpMul (Wp_pos p q).le]; congr 1; push_cast; ring
      rwa [h2] at h1
    have hsplit : (A t) ^ (m / 2 - 2) * A t = (A t) ^ (m / 2 - 1) := by
      rw [← Real.rpow_add_one (hA_pos t).ne']; congr 1; ring
    calc
      (m - 1) * (Wp p q) ^ (m - 2) * eucNormSq v
        ≤ (m - 1) * (A t) ^ (m / 2 - 1) * eucNormSq v := mlmr (mlml hpow_lb (by linarith)) (eSq_nn v)
      _ = (A t) ^ (m / 2 - 2) * ((m - 1) * A t * eucNormSq v) := by rw [← hsplit]; ring
      _ ≤ (A t) ^ (m / 2 - 2) * ((m - 2) * (B t) ^ 2 + A t * eucNormSq v) := mlml hbrack (rpn (hA_pos t).le _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hΦ_deriv t) (hΦ'_cont.intervalIntegrable 0 1)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume)) (hΦ'_cont.intervalIntegrable (μ := volume) 0 1) hΦ'_lb
  rw [intervalIntegral.integral_const, sub_zero, one_smul, hftc] at hmono
  have hΦ_diff : Φ 1 - Φ 0 = ∑ i : Fin n, (fF m p i - fF m q i) * (p i - q i) := by
    have hγ1 : γ 1 = p := by ext i; dsimp [γ, v]; ring
    have hγ0 : γ 0 = q := by ext i; dsimp [γ, v]; ring
    dsimp [Φ, A, B, fF]
    rw [hγ1, hγ0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  rwa [hΦ_diff] at hmono

private lemma fFLip {n : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) (p q : RN n) :
    eucNorm (fun i => fF m p i - fF m q i) ≤ 8 * (Wp p q) ^ (m - 2) * eucNorm (p - q) := by
  let R : ℝ := max (eucNorm p) (eucNorm q)
  have hR_nn : 0 ≤ R := le_trans (eN_nn p) (le_max_left _ _)
  let w : RN n := fun i => fF m p i - fF m q i
  by_cases hcase : eucNorm (p - q) ≤ (1 / 2) * R ∨ R ≤ 1
  · -- Case 1: segment γ(t) stays bounded away from 0 relative to Wp p q
    let v : RN n := p - q
    let γ : ℝ → RN n := fun t => q + t • v
    let A : ℝ → ℝ := fun t => 1 + eucNormSq (γ t)
    let C : ℝ → ℝ := fun t => ∑ i : Fin n, γ t i * w i
    let Ψ : ℝ → ℝ := fun t => (A t) ^ (m / 2 - 1) * C t
    have hA_ge1 : ∀ t, 1 ≤ A t := fun t => by dsimp [A]; linarith [eSq_nn (γ t)]
    have hA_pos : ∀ t, 0 < A t := fun t => lt_of_lt_of_le zero_lt_one (hA_ge1 t)
    have hγ_deriv : ∀ (i : Fin n) (t : ℝ), HasDerivAt (fun s => γ s i) (v i) t := fun i t => by
      have heq : (fun s => γ s i) = fun s => q i + s * v i := by ext s; simp [γ]
      rw [heq]
      have h := (hasDerivAt_const t (q i)).add ((hasDerivAt_id t).mul_const (v i))
      rw [zero_add, one_mul] at h
      exact h
    have hA_deriv : ∀ t, HasDerivAt A (2 * ∑ i : Fin n, γ t i * v i) t := fun t => by
      have hsum : HasDerivAt (fun s => ∑ i : Fin n, (γ s i) ^ 2) (∑ i : Fin n, 2 * (γ t i) ^ 1 * v i) t := HasDerivAt.fun_sum fun i _ => (hγ_deriv i t).pow 2
      have h1 : HasDerivAt A (0 + ∑ i : Fin n, 2 * (γ t i) ^ 1 * v i) t := (hasDerivAt_const t (1 : ℝ)).add hsum
      have heq : 0 + ∑ i : Fin n, 2 * (γ t i) ^ 1 * v i = 2 * ∑ i : Fin n, γ t i * v i := by
        rw [zero_add, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      exact heq ▸ h1
    have hC_deriv : ∀ t, HasDerivAt C (∑ i : Fin n, v i * w i) t := fun t =>
      HasDerivAt.fun_sum fun i _ => (hγ_deriv i t).mul_const (w i)
    let Ψ' : ℝ → ℝ := fun t =>
      (A t) ^ (m / 2 - 2) * ((m - 2) * (∑ i : Fin n, γ t i * v i) * C t + A t * ∑ i : Fin n, v i * w i)
    have hΨ_deriv : ∀ t, HasDerivAt Ψ (Ψ' t) t := fun t => by
      have hrp : HasDerivAt (fun s => (A s) ^ (m / 2 - 1))
          ((m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * ∑ i : Fin n, γ t i * v i)) t :=
        (Real.hasDerivAt_rpow_const (Or.inl (hA_pos t).ne')).comp t (hA_deriv t)
      have hmul : HasDerivAt Ψ
          ((m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * ∑ i : Fin n, γ t i * v i) * C t + (A t) ^ (m / 2 - 1) * ∑ i : Fin n, v i * w i) t :=
        hrp.mul (hC_deriv t)
      have heq : (m / 2 - 1) * (A t) ^ (m / 2 - 1 - 1) * (2 * ∑ i : Fin n, γ t i * v i) * C t + (A t) ^ (m / 2 - 1) * ∑ i : Fin n, v i * w i = Ψ' t := by
        dsimp [Ψ']
        have hsplit : (A t) ^ (m / 2 - 1) = (A t) ^ (m / 2 - 2) * A t := by
          conv_lhs => rw [show m / 2 - 1 = (m / 2 - 2) + 1 by ring]
          rw [rpAdd (hA_pos t), rp1]
        have hsub : m / 2 - 1 - 1 = m / 2 - 2 := by ring
        rw [hsplit, hsub]; ring
      exact heq ▸ hmul
    have hΨ'_cont : Continuous Ψ' := by
      have hγ_c : ∀ i, Continuous (fun t => γ t i) := fun i => contC.add (contId.mul contC)
      have hA_c : Continuous A := contC.add (contFsum _ fun i _ => (hγ_c i).pow 2)
      have hC_c : Continuous C := contFsum _ fun i _ => (hγ_c i).mul contC
      have hB_c : Continuous (fun t => ∑ i : Fin n, γ t i * v i) := contFsum _ fun i _ => (hγ_c i).mul contC
      exact (hA_c.rpow_const (fun t => Or.inl (hA_pos t).ne')).mul
        (((contC.mul hB_c).mul hC_c).add (hA_c.mul contC))
    have hA_ge_W2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 8) * (Wp p q) ^ 2 ≤ A t := by
      intro t ht
      rw [Wp_sq]
      rcases hcase with hdist | hR1
      · have hγ_norm : R / 2 ≤ eucNorm (γ t) := by
          rcases max_choice (eucNorm p) (eucNorm q) with hR | hR
          · have hp_eq : p = γ t + (1 - t) • v := by ext i; dsimp [γ, v]; ring
            have htri : eucNorm p ≤ eucNorm (γ t) + (1 - t) * eucNorm v := by
              calc
                eucNorm p = eucNorm (γ t + (1 - t) • v) := by rw [← hp_eq]
                _ ≤ eucNorm (γ t) + eucNorm ((1 - t) • v) := eN_add _ _
                _ = eucNorm (γ t) + (1 - t) * eucNorm v := by rw [eN_smul, abOfNn (by linarith [ht.2])]
            have hv1 : (1 - t) * eucNorm v ≤ eucNorm v := by nlinarith [ht.1, ht.2, eN_nn v]
            linarith [hR, hdist]
          · have hq_eq : q = γ t - t • v := by ext i; dsimp [γ, v]; ring
            have htri : eucNorm q ≤ eucNorm (γ t) + t * eucNorm v := by
              calc
                eucNorm q = eucNorm (γ t - t • v) := by rw [← hq_eq]
                _ ≤ eucNorm (γ t) + eucNorm (t • v) := eN_sub _ _
                _ = eucNorm (γ t) + t * eucNorm v := by rw [eN_smul, abOfNn ht.1]
            have hv1 : t * eucNorm v ≤ eucNorm v := by nlinarith [ht.1, ht.2, eN_nn v]
            linarith [hR, hdist]
        have hγ_sq : R ^ 2 / 4 ≤ eucNormSq (γ t) := by
          rw [← eN_sq]; nlinarith [hR_nn, eN_nn (γ t)]
        have hp_sq : eucNormSq p ≤ R ^ 2 := by
          rw [← eN_sq]; nlinarith [le_max_left (eucNorm p) (eucNorm q), eN_nn p]
        have hq_sq : eucNormSq q ≤ R ^ 2 := by
          rw [← eN_sq]; nlinarith [le_max_right (eucNorm p) (eucNorm q), eN_nn q]
        dsimp [A]; linarith
      · have hp_sq : eucNormSq p ≤ 1 := by
          rw [← eN_sq]; have : eucNorm p ≤ 1 := (le_max_left _ _).trans hR1
          nlinarith [eN_nn p]
        have hq_sq : eucNormSq q ≤ 1 := by
          rw [← eN_sq]; have : eucNorm q ≤ 1 := (le_max_right _ _).trans hR1
          nlinarith [eN_nn q]
        dsimp [A]; linarith [eSq_nn (γ t)]
    have hΨ'_ub : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ' t ≤ 6 * (Wp p q) ^ (m - 2) * eucNorm v * eucNorm w := by
      intro t ht
      have h1 : |∑ i : Fin n, γ t i * v i| ≤ eucNorm (γ t) * eucNorm v := eIn_le (γ t) v
      have h2 : |C t| ≤ eucNorm (γ t) * eucNorm w := eIn_le (γ t) w
      have h3 : |∑ i : Fin n, v i * w i| ≤ eucNorm v * eucNorm w := eIn_le v w
      have hprod : |(m - 2) * (∑ i : Fin n, γ t i * v i) * C t| ≤ A t * eucNorm v * eucNorm w := by
        rw [abs_mul, abs_mul, abs_of_neg (by linarith : m - 2 < 0)]
        have hm_lt1 : -(m - 2) ≤ 1 := by linarith
        have hγ2 : eucNorm (γ t) * eucNorm (γ t) ≤ A t := by
          rw [← sq, eN_sq]; dsimp [A]; linarith
        calc
          -(m - 2) * |∑ i : Fin n, γ t i * v i| * |C t|
            ≤ 1 * (eucNorm (γ t) * eucNorm v) * (eucNorm (γ t) * eucNorm w) := mul_le_mul (mul_le_mul hm_lt1 h1 (abnn _) zero_le_one) h2 (abnn _)
                (mnn zero_le_one (mnn (eN_nn _) (eN_nn _)))
          _ = (eucNorm (γ t) * eucNorm (γ t)) * eucNorm v * eucNorm w := by ring
          _ ≤ A t * eucNorm v * eucNorm w := mlmr (mlmr hγ2 (eN_nn v)) (eN_nn w)
      have hbrack : (m - 2) * (∑ i : Fin n, γ t i * v i) * C t + A t * ∑ i : Fin n, v i * w i ≤ 2 * A t * eucNorm v * eucNorm w := by
        have hA_d : A t * ∑ i : Fin n, v i * w i ≤ A t * eucNorm v * eucNorm w := by
          have : ∑ i : Fin n, v i * w i ≤ eucNorm v * eucNorm w := (le_abs_self _).trans h3
          nlinarith [hA_pos t]
        linarith [le_abs_self ((m - 2) * (∑ i : Fin n, γ t i * v i) * C t)]
      have hA_pow : (A t) ^ (m / 2 - 1) ≤ 3 * (Wp p q) ^ (m - 2) := by
        have h1' : (A t) ^ (m / 2 - 1) ≤ ((1 / 8) * (Wp p q) ^ 2) ^ (m / 2 - 1) := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (sq_pos_of_pos (Wp_pos p q))) (hA_ge_W2 t ht) (by linarith)
        rw [mulRp (by positivity) (sqnn _), ← rpNat (Wp p q) 2, ← rpMul (Wp_pos p q).le] at h1'
        have hexp : ((2 : ℕ) : ℝ) * (m / 2 - 1) = m - 2 := by push_cast; ring
        rw [hexp] at h1'
        have h8 : (1 / 8 : ℝ) ^ (m / 2 - 1) ≤ 3 := by
          have hinv : (1 / 8 : ℝ) ^ (m / 2 - 1) = (8 : ℝ) ^ (1 - m / 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
          rw [hinv]
          have hle_sqrt : (8 : ℝ) ^ (1 - m / 2) ≤ (8 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hsqrt3 : (8 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 := by
            rw [← Real.sqrt_eq_rpow]
            exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          exact hle_sqrt.trans hsqrt3
        exact h1'.trans (mlmr h8 (rpn (Wp_pos p q).le _))
      have hsplit : (A t) ^ (m / 2 - 2) * A t = (A t) ^ (m / 2 - 1) := by
        rw [← Real.rpow_add_one (hA_pos t).ne']; congr 1; ring
      calc
        Ψ' t ≤ (A t) ^ (m / 2 - 2) * (2 * A t * eucNorm v * eucNorm w) := mlml hbrack (rpn (hA_pos t).le _)
        _ = 2 * (A t) ^ (m / 2 - 1) * eucNorm v * eucNorm w := by rw [← hsplit]; ring
        _ ≤ 2 * (3 * (Wp p q) ^ (m - 2)) * eucNorm v * eucNorm w := mlmr (mlmr
              (mlml hA_pow (by norm_num)) (eN_nn v)) (eN_nn w)
        _ = 6 * (Wp p q) ^ (m - 2) * eucNorm v * eucNorm w := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hΨ_deriv t) (hΨ'_cont.intervalIntegrable 0 1)
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hΨ'_cont.intervalIntegrable (μ := volume) 0 1) (intervalIntegrable_const (μ := volume)) hΨ'_ub
    rw [intervalIntegral.integral_const, sub_zero, one_smul, hftc] at hmono
    have hΨ_diff : Ψ 1 - Ψ 0 = (eucNorm w) ^ 2 := by
      have hγ1 : γ 1 = p := by ext i; dsimp [γ, v]; ring
      have hγ0 : γ 0 = q := by ext i; dsimp [γ, v]; ring
      rw [eN_sq]
      dsimp [Ψ, A, C, eucNormSq, w, fF]
      rw [hγ1, hγ0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hΨ_diff] at hmono
    rcases eq_or_lt_of_le (eN_nn w) with hw0 | hw_pos
    · rw [← hw0]
      exact mnn (mnn (by norm_num) (rpn (Wp_pos p q).le _)) (eN_nn _)
    · have hle6 : eucNorm w ≤ 6 * (Wp p q) ^ (m - 2) * eucNorm v := by
        nlinarith [sq (eucNorm w)]
      have hnn : 0 ≤ (Wp p q) ^ (m - 2) * eucNorm v := mnn (rpn (Wp_pos p q).le _) (eN_nn v)
      linarith
  · -- Case 2: R > 1 and |p - q| > (1/2) R
    push Not at hcase
    obtain ⟨hdist, hR1⟩ := hcase
    have hF_norm : ∀ u : RN n, eucNorm (fF m u) ≤ (1 + eucNormSq u) ^ ((m - 1) / 2) := fun u => by
      dsimp [eucNorm, fF]
      have hsum : (∑ i : Fin n, ((1 + eucNormSq u) ^ (m / 2 - 1) * u i) ^ 2) =
          ((1 + eucNormSq u) ^ (m / 2 - 1)) ^ 2 * eucNormSq u := by
        dsimp [eucNormSq]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      change Real.sqrt (∑ i : Fin n, ((1 + eucNormSq u) ^ (m / 2 - 1) * u i) ^ 2) ≤ (1 + eucNormSq u) ^ ((m - 1) / 2)
      rw [hsum, Real.sqrt_mul (sqnn _), Real.sqrt_sq (rpn (by linarith [eSq_nn u]) _)]
      have hsq : Real.sqrt (eucNormSq u) ≤ (1 + eucNormSq u) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      calc
        (1 + eucNormSq u) ^ (m / 2 - 1) * Real.sqrt (eucNormSq u)
          ≤ (1 + eucNormSq u) ^ (m / 2 - 1) * (1 + eucNormSq u) ^ ((1 : ℝ) / 2) := mlml hsq (rpn (by linarith [eSq_nn u]) _)
        _ = (1 + eucNormSq u) ^ ((m - 1) / 2) := by
            rw [← rpAdd (by linarith [eSq_nn u])]; congr 1; ring
    have hFp : eucNorm (fF m p) ≤ (Wp p q) ^ (m - 1) := by
      refine (hF_norm p).trans ?_
      calc
        (1 + eucNormSq p) ^ ((m - 1) / 2)
          ≤ ((Wp p q) ^ 2) ^ ((m - 1) / 2) := rple (by linarith [eSq_nn p]) (by rw [Wp_sq]; linarith [eSq_nn q]) (by linarith)
        _ = (Wp p q) ^ (m - 1) := by
            rw [← rpNat, ← rpMul (Wp_pos p q).le]; congr 1; push_cast; ring
    have hFq : eucNorm (fF m q) ≤ (Wp p q) ^ (m - 1) := by
      refine (hF_norm q).trans ?_
      calc
        (1 + eucNormSq q) ^ ((m - 1) / 2)
          ≤ ((Wp p q) ^ 2) ^ ((m - 1) / 2) := rple (by linarith [eSq_nn q]) (by rw [Wp_sq]; linarith [eSq_nn p]) (by linarith)
        _ = (Wp p q) ^ (m - 1) := by
            rw [← rpNat, ← rpMul (Wp_pos p q).le]; congr 1; push_cast; ring
    have hW_le : Wp p q ≤ 2 * R := by
      dsimp [Wp]
      have hp2 : eucNormSq p ≤ R ^ 2 := by rw [← eN_sq]; nlinarith [le_max_left (eucNorm p) (eucNorm q), eN_nn p]
      have hq2 : eucNormSq q ≤ R ^ 2 := by rw [← eN_sq]; nlinarith [le_max_right (eucNorm p) (eucNorm q), eN_nn q]
      have h1 : 1 + eucNormSq p + eucNormSq q ≤ (2 * R) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩
    have hsplit : (Wp p q) ^ (m - 1) = (Wp p q) ^ (m - 2) * Wp p q := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by ring]
      rw [rpAdd (Wp_pos p q), rp1]
    have htri : eucNorm w ≤ eucNorm (fF m p) + eucNorm (fF m q) := eN_sub (fF m p) (fF m q)
    calc
      eucNorm w ≤ 2 * (Wp p q) ^ (m - 1) := by linarith
      _ = 2 * (Wp p q) ^ (m - 2) * Wp p q := by rw [hsplit]; ring
      _ ≤ 2 * (Wp p q) ^ (m - 2) * (4 * eucNorm (p - q)) := mlml (by linarith) (mnn (by norm_num) (rpn (Wp_pos p q).le _))
      _ = 8 * (Wp p q) ^ (m - 2) * eucNorm (p - q) := by ring

private lemma wpTrCut {n : ℕ} {r h : ℝ} (hr : 0 < r) (hsum : r + |h| < 1)
    {u v η : RN n → ℝ} {i k : Fin n}
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_out : ∀ x, x ∉ ball n r → η x = 0)
    (hu_int : IntegrableOn u (unitBall n) volume) (hv_int : IntegrableOn v (unitBall n) volume)
    (hwd : HasWeakPartialBall u v i) :
    HasWeakPartialBall (fun x => η x * u (x + h • Pi.single k 1))
      (fun x => fderiv ℝ η x (Pi.single i 1) * u (x + h • Pi.single k 1) + η x * v (x + h • Pi.single k 1)) i := by
  intro φ hφ
  let e : RN n := h • Pi.single k (1 : ℝ)
  have he_norm : eucNorm e = |h| := by
    dsimp [e]; rw [eN_smul, eN_single, mul_one]
  have hts_η : tsupport η ⊆ { x : RN n | eucNormSq x ≤ r ^ 2 } := closure_minimal (fun x hx => le_of_lt (show eucNormSq x < r ^ 2 from by by_contra hnot; exact hx (hη_out x hnot)))
      (isClosed_le eSqCd.continuous contC)
  have hts_shift : ∀ x ∈ tsupport η, x + e ∈ unitBall n := fun x hx => by
    rw [← b1Eq, memB zero_le_one]
    have h1 : eucNorm x ≤ r := by have := Real.sqrt_le_sqrt (hts_η hx); rwa [Real.sqrt_sq hr.le] at this
    calc
      eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
      _ ≤ r + |h| := by rw [he_norm]; linarith
      _ < 1 := hsum
  have hts_in_unit : ∀ x ∈ tsupport η, x ∈ unitBall n := fun x hx => by
    rw [← b1Eq, memB zero_le_one]
    have h1 : eucNorm x ≤ r := by have := Real.sqrt_le_sqrt (hts_η hx); rwa [Real.sqrt_sq hr.le] at this
    linarith [abnn h]
  let Kφ : Set (RN n) := (fun x : RN n => x + e) '' tsupport φ
  have hKφ_cpt : IsCompact Kφ := IsCompact.image hφ.2.1 (contId.add contC)
  have hKφ_out : ∀ y, y ∉ Kφ → φ (y - e) = 0 ∧ fderiv ℝ φ (y - e) (Pi.single i 1) = 0 := fun y hy => by
    have hnot : y - e ∉ tsupport φ := fun hm => hy ⟨y - e, hm, sub_add_cancel y e⟩
    exact ⟨by by_contra hne; exact hnot (subTs φ hne), by by_contra hne; exact hnot (tsFd1Sub φ i (subTs _ hne))⟩
  let ψ : RN n → ℝ := fun y => η (y - e) * φ (y - e)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (hη_cd.mul hφ.1).comp (contDiff_id.sub contDiff_const)
  have hψ_cs : HasCompactSupport ψ := hcsSub hKφ_cpt fun y hy => by
      by_contra hnot; exact hy (by simp [ψ, (hKφ_out y hnot).1])
  have hψ_ts : tsupport ψ ⊆ unitBall n := by
    have hpre : Function.support ψ ⊆ (fun y => y - e) ⁻¹' tsupport η :=
      fun y hy => subTs η fun h0 => hy (by simp [ψ, h0])
    have hcl : IsClosed ((fun y => y - e) ⁻¹' tsupport η) := isClosed_closure.preimage (contId.sub contC)
    refine (closure_minimal hpre hcl).trans fun y hy => ?_
    have h1 := hts_shift (y - e) hy
    simpa [sub_add_cancel] using h1
  have h1 := hwd ψ ⟨hψ_cd, hψ_cs, hψ_ts⟩
  have hfd_ψ : ∀ y : RN n, fderiv ℝ ψ y (Pi.single i 1) =
      fderiv ℝ η (y - e) (Pi.single i 1) * φ (y - e) + η (y - e) * fderiv ℝ φ (y - e) (Pi.single i 1) := by
    intro y
    have hsub : HasFDerivAt (fun w : RN n => w - e) (ContinuousLinearMap.id ℝ (RN n)) y := (hasFDerivAt_id y).sub_const e
    have hprod := ((hη_cd.differentiable (by simp) (y - e)).hasFDerivAt).mul
      ((hφ.1.differentiable (by simp) (y - e)).hasFDerivAt)
    have hval := congrArg (fun L : RN n →L[ℝ] ℝ => L (Pi.single i 1)) (hprod.comp y hsub).fderiv
    have hcomp : ((η * φ) ∘ fun w : RN n => w - e) = ψ := rfl
    rw [hcomp] at hval
    simpa [mul_comm, add_comm] using hval
  have hη'_zero_out : ∀ x, x ∉ tsupport η → fderiv ℝ η x (Pi.single i 1) = 0 := fun x hx => by
    by_contra hne; exact hx (tsFd1Sub η i (subTs _ hne))
  have hη_zero_out : ∀ x, x ∉ tsupport η → η x = 0 := fun x hx => by
    by_contra hne; exact hx (subTs η hne)
  have hbdd_int : ∀ (w f : RN n → ℝ), IntegrableOn w (unitBall n) volume → Continuous f → HasCompactSupport f → IntegrableOn (fun y => w y * f y) (unitBall n) volume := by
    intro w f hw hf_c hf_cs
    obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_c.continuousOn
    refine (hw.norm.const_mul (max M0 0)).mono' (hw.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
      (aeAll _ fun y => ?_)
    rw [norm_mul, mul_comm]
    refine mlmr ?_ (nrmNn _)
    by_cases hy : y ∈ tsupport f
    · exact (hM0 y hy).trans (le_max_left _ _)
    · have h0 : f y = 0 := by by_contra hne; exact hy (subTs f hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  have hφ'_cd := cdFd1 hφ.1 i
  have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
  have hη'_cd := cdFd1 hη_cd i
  have hshift_eq : ∀ (F : RN n → ℝ), (∀ x, x ∉ tsupport η → F x = 0) → (∫ x in unitBall n, F x) = ∫ y in unitBall n, F (y - e) := by
    intro F hF_out
    have hL : (∫ x in unitBall n, F x) = ∫ x : RN n, F x := by
      rw [← intInd (uBMeas n)]
      congr 1; ext x; by_cases hx : x ∈ unitBall n
      · rw [indM hx]
      · rw [indNM hx, hF_out x (fun hts => hx (hts_in_unit x hts))]
    have hR : (∫ y in unitBall n, F (y - e)) = ∫ y : RN n, F (y - e) := by
      rw [← intInd (uBMeas n)]
      congr 1; ext y; by_cases hy : y ∈ unitBall n
      · rw [indM hy]
      · rw [indNM hy, hF_out (y - e) (fun hts => hy (by simpa [sub_add_cancel] using hts_shift (y - e) hts))]
    rw [hL, hR, integral_sub_right_eq_self]
  have hL_shift := hshift_eq
    (fun x => (fderiv ℝ η x (Pi.single i 1) * u (x + e) + η x * v (x + e)) * φ x)
    (fun x hx => by simp [hη'_zero_out x hx, hη_zero_out x hx])
  have hR_shift := hshift_eq
    (fun x => η x * u (x + e) * fderiv ℝ φ x (Pi.single i 1))
    (fun x hx => by simp [hη_zero_out x hx])
  rw [hL_shift, hR_shift]
  simp only [sub_add_cancel]
  have hi1 : IntegrableOn (fun y => u y * (fderiv ℝ η (y - e) (Pi.single i 1) * φ (y - e))) (unitBall n) volume := hbdd_int u _ hu_int
      ((hη'_cd.continuous.mul hφ.1.continuous).comp (contId.sub contC))
      (hcsSub hKφ_cpt fun y hy => by
        by_contra hnot; exact hy (by simp [(hKφ_out y hnot).1]))
  have hi2 : IntegrableOn (fun y => v y * (η (y - e) * φ (y - e))) (unitBall n) volume := hbdd_int v _ hv_int hψ_cd.continuous hψ_cs
  have hi3 : IntegrableOn (fun y => u y * (η (y - e) * fderiv ℝ φ (y - e) (Pi.single i 1))) (unitBall n) volume := hbdd_int u _ hu_int
      ((hη_cd.continuous.mul hφ'_cd.continuous).comp (contId.sub contC))
      (hcsSub hKφ_cpt fun y hy => by
        by_contra hnot; exact hy (by simp [(hKφ_out y hnot).2]))
  have hL_rew : (fun y => (fderiv ℝ η (y - e) (Pi.single i 1) * u y + η (y - e) * v y) * φ (y - e)) =
      fun y => u y * (fderiv ℝ η (y - e) (Pi.single i 1) * φ (y - e)) + v y * (η (y - e) * φ (y - e)) := by
    ext y; ring
  have h1_rew : (fun y => u y * fderiv ℝ ψ y (Pi.single i 1)) =
      fun y => u y * (fderiv ℝ η (y - e) (Pi.single i 1) * φ (y - e)) + u y * (η (y - e) * fderiv ℝ φ (y - e) (Pi.single i 1)) := by
    ext y; rw [hfd_ψ y]; ring
  have hR_rew : (fun y => η (y - e) * u y * fderiv ℝ φ (y - e) (Pi.single i 1)) =
      fun y => u y * (η (y - e) * fderiv ℝ φ (y - e) (Pi.single i 1)) := by ext y; ring
  have hψ_eq : (fun y => v y * (η (y - e) * φ (y - e))) = fun y => v y * ψ y := rfl
  rw [hL_rew, intAdd hi1 hi2, hψ_eq, h1, h1_rew, intAdd hi1 hi3, hR_rew]
  ring

private lemma wpDQ {n : ℕ} {r h : ℝ} (hr : 0 < r) (hsum : r + |h| < 1)
    {v dv : RN n → ℝ} {i k : Fin n}
    (hv_out : ∀ x, x ∉ ball n r → v x = 0) (hdv_out : ∀ x, x ∉ ball n r → dv x = 0)
    (hv_int : IntegrableOn v (unitBall n) volume) (hdv_int : IntegrableOn dv (unitBall n) volume)
    (hwd : HasWeakPartialBall v dv i) :
    HasWeakPartialBall (dQ k h v) (dQ k h dv) i := by
  intro φ hφ
  let e : RN n := h • Pi.single k (1 : ℝ)
  have he_norm : eucNorm e = |h| := by
    dsimp [e]; rw [eN_smul, eN_single, mul_one]
  obtain ⟨η, hη_cd, _, _, _, hη_one, hη_out⟩ := bCut (n := n) (r := r) (R := (r + (1 - |h|)) / 2)
    hr (by linarith)
  have hmid_lt : (r + (1 - |h|)) / 2 < 1 := by linarith [abnn h]
  have hmid_sum : (r + (1 - |h|)) / 2 + |h| < 1 := by linarith
  have hshift_eq_v : ∀ x, v (x + e) = η (x + e) * v (x + e) := fun x => by
    by_cases hx : x + e ∈ ball n r
    · rw [hη_one _ hx, one_mul]
    · rw [hv_out _ hx, mul_zero]
  have hshift_eq_dv : ∀ x, dv (x + e) = η (x + e) * dv (x + e) := fun x => by
    by_cases hx : x + e ∈ ball n r
    · rw [hη_one _ hx, one_mul]
    · rw [hdv_out _ hx, mul_zero]
  let ψ : RN n → ℝ := fun y => η y * φ (y - e)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hη_cd.mul (hφ.1.comp (contDiff_id.sub contDiff_const))
  have hψ_cs : HasCompactSupport ψ := (hφ.2.1.comp_homeomorph (Homeomorph.subRight e)).mul_left
  have hψ_ts : tsupport ψ ⊆ unitBall n := by
    have hpre : Function.support ψ ⊆ { y : RN n | eucNormSq y ≤ ((r + (1 - |h|)) / 2) ^ 2 } := by
      intro y hy; rw [Function.mem_support] at hy; by_contra hnot
      change ¬ eucNormSq y ≤ ((r + (1 - |h|)) / 2) ^ 2 at hnot; push Not at hnot
      exact hy (by simp [ψ, hη_out y (fun hm => absurd hm (not_lt.mpr hnot.le))])
    refine (closure_minimal hpre (isClosed_le eSqCd.continuous contC)).trans fun y hy => ?_
    rw [← b1Eq, memB zero_le_one]
    have h1 : eucNorm y ≤ (r + (1 - |h|)) / 2 := by
      have := Real.sqrt_le_sqrt hy; rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  have hshift_wd : ∫ x in unitBall n, dv (x + e) * φ x = - ∫ x in unitBall n, v (x + e) * fderiv ℝ φ x (Pi.single i 1) := by
    have hL : (∫ x in unitBall n, dv (x + e) * φ x) = ∫ y in unitBall n, dv y * ψ y := by
      have h1 : (∫ x in unitBall n, dv (x + e) * φ x) = ∫ x : RN n, dv (x + e) * φ x := by
        rw [← intInd (uBMeas n)]
        congr 1; ext x; by_cases hx : x ∈ unitBall n
        · rw [indM hx]
        · rw [indNM hx]
          have hout : x + e ∉ ball n r := fun hmem => hx (by
            rw [← b1Eq, memB zero_le_one]
            have hlt : eucNorm (x + e) < r := (memB hr.le).mp hmem
            have hxeq : x = (x + e) - e := by abel
            calc
              eucNorm x = eucNorm ((x + e) - e) := by rw [← hxeq]
              _ ≤ eucNorm (x + e) + eucNorm e := eN_sub _ _
              _ < r + |h| := by rw [he_norm]; linarith
              _ < 1 := hsum)
          rw [hdv_out _ hout, zero_mul]
      have h2 : (∫ y in unitBall n, dv y * ψ y) = ∫ y : RN n, dv y * φ (y - e) := by
        rw [← intInd (uBMeas n)]
        congr 1; ext y; by_cases hy : y ∈ ball n r
        · have hy1 : y ∈ unitBall n := by rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hy
          rw [indM hy1]; dsimp [ψ]; rw [hη_one y hy, one_mul]
        · rw [hdv_out y hy, zero_mul]
          by_cases hy1 : y ∈ unitBall n <;> simp [hy1, hdv_out y hy]
      rw [h1, h2, ← integral_add_right_eq_self (fun y => dv y * φ (y - e)) e]
      simp
    have hR : (∫ x in unitBall n, v (x + e) * fderiv ℝ φ x (Pi.single i 1)) =
        ∫ y in unitBall n, v y * fderiv ℝ ψ y (Pi.single i 1) := by
      have h1 : (∫ x in unitBall n, v (x + e) * fderiv ℝ φ x (Pi.single i 1)) =
          ∫ x : RN n, v (x + e) * fderiv ℝ φ x (Pi.single i 1) := by
        rw [← intInd (uBMeas n)]
        congr 1; ext x; by_cases hx : x ∈ unitBall n
        · rw [indM hx]
        · rw [indNM hx]
          have hout : x + e ∉ ball n r := fun hmem => hx (by
            rw [← b1Eq, memB zero_le_one]
            have hlt : eucNorm (x + e) < r := (memB hr.le).mp hmem
            have hxeq : x = (x + e) - e := by abel
            calc
              eucNorm x = eucNorm ((x + e) - e) := by rw [← hxeq]
              _ ≤ eucNorm (x + e) + eucNorm e := eN_sub _ _
              _ < r + |h| := by rw [he_norm]; linarith
              _ < 1 := hsum)
          rw [hv_out _ hout, zero_mul]
      have h2 : (∫ y in unitBall n, v y * fderiv ℝ ψ y (Pi.single i 1)) =
          ∫ y : RN n, v y * fderiv ℝ φ (y - e) (Pi.single i 1) := by
        rw [← intInd (uBMeas n)]
        congr 1; ext y; by_cases hy : y ∈ ball n r
        · have hy1 : y ∈ unitBall n := by rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hy
          rw [indM hy1]
          have hev : ψ =ᶠ[𝓝 y] fun w => φ (w - e) := by
            filter_upwards [(ball_isOpen r).mem_nhds hy] with w hw
            dsimp [ψ]; rw [hη_one w hw, one_mul]
          rw [hev.fderiv_eq]
          have hsub : HasFDerivAt (fun w : RN n => w - e) (ContinuousLinearMap.id ℝ (RN n)) y := (hasFDerivAt_id y).sub_const e
          have hc := (hφ.1.differentiable (by simp) (y - e)).hasFDerivAt.comp y hsub
          have hval := congrArg (fun L : RN n →L[ℝ] ℝ => L (Pi.single i 1)) hc.fderiv
          simp at hval
          change v y * (fderiv ℝ (φ ∘ fun w : RN n => w - e) y) (Pi.single i 1) = _
          rw [hval]
        · rw [hv_out y hy, zero_mul]
          by_cases hy1 : y ∈ unitBall n <;> simp [hy1, hv_out y hy]
      rw [h1, h2, ← integral_add_right_eq_self (fun y => v y * fderiv ℝ φ (y - e) (Pi.single i 1)) e]
      simp
    rw [hL, hR, hwd ψ ⟨hψ_cd, hψ_cs, hψ_ts⟩]
  have hbdd_int : ∀ (w f : RN n → ℝ), IntegrableOn w (unitBall n) volume → Continuous f → HasCompactSupport f → IntegrableOn (fun x => w x * f x) (unitBall n) volume := by
    intro w f hw hf_c hf_cs
    obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_c.continuousOn
    refine (hw.norm.const_mul (max M0 0)).mono' (hw.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
      (aeAll _ fun x => ?_)
    rw [norm_mul, mul_comm]; refine mlmr ?_ (nrmNn _)
    by_cases hx : x ∈ tsupport f
    · exact (hM0 x hx).trans (le_max_left _ _)
    · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  have hφ'_cd := cdFd1 hφ.1 i
  have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
  have hv_int_all : Integrable v volume := by
    have : v = (unitBall n).indicator v := by
      ext x; by_cases hx : x ∈ unitBall n
      · rw [indM hx]
      · rw [indNM hx, hv_out x (fun hm => hx (by rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hm))]
    rw [this, integrable_indicator_iff (uBMeas n)]; exact hv_int
  have hdv_int_all : Integrable dv volume := by
    have : dv = (unitBall n).indicator dv := by
      ext x; by_cases hx : x ∈ unitBall n
      · rw [indM hx]
      · rw [indNM hx, hdv_out x (fun hm => hx (by rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hm))]
    rw [this, integrable_indicator_iff (uBMeas n)]; exact hdv_int
  have hi_dv_s : IntegrableOn (fun x => dv (x + e) * φ x) (unitBall n) volume := hbdd_int (fun x => dv (x + e)) φ (hdv_int_all.comp_add_right e).integrableOn hφ.1.continuous hφ.2.1
  have hi_dv : IntegrableOn (fun x => dv x * φ x) (unitBall n) volume := hbdd_int dv φ hdv_int hφ.1.continuous hφ.2.1
  have hi_v_s : IntegrableOn (fun x => v (x + e) * fderiv ℝ φ x (Pi.single i 1)) (unitBall n) volume := hbdd_int (fun x => v (x + e)) _ (hv_int_all.comp_add_right e).integrableOn hφ'_cd.continuous hφ'_cs
  have hi_v : IntegrableOn (fun x => v x * fderiv ℝ φ x (Pi.single i 1)) (unitBall n) volume := hbdd_int v _ hv_int hφ'_cd.continuous hφ'_cs
  have hL_rew : (fun x => dQ k h dv x * φ x) =
      fun x => (dv (x + e) * φ x - dv x * φ x) / h := by ext x; dsimp [dQ, e]; ring
  have hR_rew : (fun x => dQ k h v x * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => (v (x + e) * fderiv ℝ φ x (Pi.single i 1) - v x * fderiv ℝ φ x (Pi.single i 1)) / h := by
    ext x; dsimp [dQ, e]; ring
  rw [hL_rew, integral_div, intSub hi_dv_s hi_dv, hshift_wd, hwd φ hφ, hR_rew, integral_div, intSub hi_v_s hi_v]
  ring

private lemma intDIbp {n : ℕ} {r h : ℝ} (hr : 0 < r) (hsum : r + |h| < 1)
    (k : Fin n) {F w : RN n → ℝ}
    (hw_out : ∀ x, x ∉ ball n r → w x = 0)
    (hi1 : IntegrableOn (fun x => F (x + h • Pi.single k 1) * w x) (unitBall n) volume)
    (hi2 : IntegrableOn (fun x => F x * w x) (unitBall n) volume) :
    ∫ x in unitBall n, F x * (- dQ k (-h) w x) =
      ∫ x in unitBall n, dQ k h F x * w x := by
  let e : RN n := h • Pi.single k (1 : ℝ)
  have he_norm : eucNorm e = |h| := by
    dsimp [e]; rw [eN_smul, eN_single, mul_one]
  have hrew_L : (fun x => F x * (- dQ k (-h) w x)) =
      fun x => (F x * w (x - e) - F x * w x) / h := by
    ext x; dsimp [dQ, e]; rw [neg_smul, ← sub_eq_add_neg]; ring
  have hrew_R : (fun x => dQ k h F x * w x) =
      fun x => (F (x + e) * w x - F x * w x) / h := by
    ext x; dsimp [dQ, e]; ring
  have hshift_eq : (∫ x in unitBall n, F x * w (x - e)) = ∫ x in unitBall n, F (x + e) * w x := by
    have hL : (∫ x in unitBall n, F x * w (x - e)) = ∫ x : RN n, F x * w (x - e) := by
      rw [← intInd (uBMeas n)]
      congr 1; ext x; by_cases hx : x ∈ unitBall n
      · rw [indM hx]
      · rw [indNM hx]
        have hout : x - e ∉ ball n r := fun hmem => hx (by
          rw [← b1Eq, memB zero_le_one]
          have hlt : eucNorm (x - e) < r := (memB hr.le).mp hmem
          have hxeq : x = (x - e) + e := by abel
          calc
            eucNorm x = eucNorm ((x - e) + e) := by rw [← hxeq]
            _ ≤ eucNorm (x - e) + eucNorm e := eN_add _ _
            _ < r + |h| := by rw [he_norm]; linarith
            _ < 1 := hsum)
        rw [hw_out _ hout, mul_zero]
    have hR : (∫ x in unitBall n, F (x + e) * w x) = ∫ x : RN n, F (x + e) * w x := by
      rw [← intInd (uBMeas n)]
      congr 1; ext x; by_cases hx : x ∈ unitBall n
      · rw [indM hx]
      · rw [indNM hx, hw_out x (fun hm => hx (by
          rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hm)), mul_zero]
    rw [hL, hR, ← integral_add_right_eq_self (fun x => F x * w (x - e)) e]
    simp
  have hi1_shift : IntegrableOn (fun x => F x * w (x - e)) (unitBall n) volume := by
    have h_all : Integrable (fun x : RN n => F (x + e) * w x) volume := by
      have : (fun x : RN n => F (x + e) * w x) = (unitBall n).indicator (fun x => F (x + e) * w x) := by
        ext x; by_cases hx : x ∈ unitBall n
        · rw [indM hx]
        · rw [indNM hx, hw_out x (fun hm => hx (by
            rw [← b1Eq]; exact bMono hr.le (by linarith [abnn h]) hm)), mul_zero]
      rw [this, integrable_indicator_iff (uBMeas n)]; exact hi1
    have h_comp := h_all.comp_sub_right e
    have heq : (fun x : RN n => F (x - e + e) * w (x - e)) = fun x => F x * w (x - e) := by
      ext x; simp
    rw [heq] at h_comp
    exact h_comp.integrableOn
  rw [hrew_L, hrew_R, integral_div, integral_div, intSub hi1_shift hi2, intSub hi1 hi2, hshift_eq]

private lemma mulCutMlp {n : ℕ} {m r1 : ℝ} {q f : RN (n + 2) → ℝ}
    (hq_c : Continuous q) (hq_out : ∀ x, x ∉ ball (n + 2) r1 → q x = 0)
    {Mq : ℝ} (hMq_nn : 0 ≤ Mq) (hMq : ∀ x, |q x| ≤ Mq)
    (hf : MemLp f (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1))) :
    MemLp (fun x => q x * f x) (ENNReal.ofReal m) volume := by
  have heq : (fun x => q x * f x) = (ball (n + 2) r1).indicator (fun x => q x * f x) := by
    ext x; by_cases hx : x ∈ ball (n + 2) r1
    · rw [indM hx]
    · rw [indNM hx, hq_out x hx, zero_mul]
  rw [heq]
  have hres : MemLp (fun x => q x * f x) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) := (hf.const_mul Mq).mono (hq_c.aestronglyMeasurable.mul hf.aestronglyMeasurable) (aeAll _ fun x => by
      rw [rnabs, rnabs, abs_mul, abs_mul, abOfNn hMq_nn]
      exact mlmr (hMq x) (abnn _))
  exact (memLp_indicator_iff_restrict (bMeas r1)).mpr hres

private lemma dQWhBd {n : ℕ} {m r1 r2 h : ℝ} (hm1 : 1 < m) (_hm2 : m < 2)
    (hr1 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 < 1) (hh : h ≠ 0) (hh_lt : |h| < (r2 - r1) / 2)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    {ζ : RN (n + 2) → ℝ} (hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_out : ∀ x, x ∉ ball (n + 2) r1 → ζ x = 0)
    (k : Fin (n + 2)) :
    let d : ℝ := (n : ℝ) + 2
    let r_mid : ℝ := (r1 + r2) / 2
    let e : RN (n + 2) := h • Pi.single k (1 : ℝ)
    let Wh : RN (n + 2) → ℝ := fun x => Wp (fun i => g i x) (fun i => g i (x + e))
    let Dsq : RN (n + 2) → ℝ := fun x => ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2
    let C_W : ℝ := (2 * d + 1) ^ (m / 2) * ((volume (unitBall (n + 2))).toReal + 2 * ∑ i : Fin (n + 2), ∫ x in unitBall (n + 2), |g i x| ^ m)
    (∀ i : Fin (n + 2), MemLp (fun x => g i (x + e)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r_mid))) ∧
    IntegrableOn (fun x => (Wh x) ^ m) (ball (n + 2) r1) volume ∧
    (∫ x in ball (n + 2) r1, (Wh x) ^ m ≤ C_W) ∧
    IntegrableOn (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) (ball (n + 2) r1) volume ∧
    IntegrableOn (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) (unitBall (n + 2)) volume := by
  intro d r_mid e Wh Dsq C_W
  have hm_pos : 0 < m := by linarith
  have hrmid_gt : r1 < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < r2 := by dsimp [r_mid]; linarith
  have he_norm : eucNorm e = |h| := by dsimp [e]; rw [eN_smul, eN_single, mul_one]
  have hr1_h : r1 + |h| < r_mid := by dsimp [r_mid]; linarith
  have hrmid_h : r_mid + |h| < r2 := by dsimp [r_mid]; linarith
  have hr1_2h : r1 + |h| < 1 := by linarith
  have hr1_sub_unit : ball (n + 2) r1 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono hr1.le (by linarith)
  have hr1_sub_rmid : ball (n + 2) r1 ⊆ ball (n + 2) r_mid := bMono hr1.le hrmid_gt.le
  have hgm_int : ∀ i : Fin (n + 2), IntegrableOn (fun x => |g i x| ^ m) (unitBall (n + 2)) volume :=
    fun i => ((mlpIff hm_pos).mp (hsol.1.2.1 i)).2
  have hgi_shift_mem : ∀ i : Fin (n + 2), MemLp (fun x => g i (x + e)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r_mid)) := by
    intro i
    have hi_all : MemLp ((unitBall (n + 2)).indicator (g i)) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr (hsol.1.2.1 i)
    have hi_tr : MemLp (fun x => (unitBall (n + 2)).indicator (g i) (x + e)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hi_all.aestronglyMeasurable.comp_add_right e, (((mlpIff hm_pos).mp hi_all).2).comp_add_right e⟩
    refine (hi_tr.restrict (ball (n + 2) r_mid)).congr_ae ?_
    filter_upwards [ae_restrict_mem (bMeas r_mid)] with x hx
    have hx_e : x + e ∈ unitBall (n + 2) := by
      rw [← b1Eq, memB zero_le_one]
      have h1 : eucNorm x < r_mid := (memB (by linarith)).mp hx
      calc
        eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
        _ < r_mid + |h| := by rw [he_norm]; linarith
        _ < 1 := by linarith
    exact indM hx_e (g i)
  have hpt_W : ∀ x : RN (n + 2), (Wh x) ^ m ≤ (2 * d + 1) ^ (m / 2) * (1 + (∑ i : Fin (n + 2), |g i x| ^ m) + (∑ i : Fin (n + 2), |g i (x + e)| ^ m)) := by
    intro x
    let Mv : ℝ := max (1 : ℝ) (max (‖fun i => g i x‖ ^ 2) (‖fun i => g i (x + e)‖ ^ 2))
    have hMv_ge1 : 1 ≤ Mv := le_max_left _ _
    have hsq1 : eucNormSq (fun i => g i x) ≤ d * ‖fun i => g i x‖ ^ 2 := by
      calc
        eucNormSq (fun i => g i x) = ∑ i : Fin (n + 2), (g i x) ^ 2 := rfl
        _ ≤ ∑ _i : Fin (n + 2), ‖fun i => g i x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            have := norm_le_pi_norm (fun j => g j x) i; rw [rnabs] at this
            nlinarith [abnn (g i x), sq_abs (g i x)]
        _ = d * ‖fun i => g i x‖ ^ 2 := by simp [nsmul_eq_mul, d]
    have hsq2 : eucNormSq (fun i => g i (x + e)) ≤ d * ‖fun i => g i (x + e)‖ ^ 2 := by
      calc
        eucNormSq (fun i => g i (x + e)) = ∑ i : Fin (n + 2), (g i (x + e)) ^ 2 := rfl
        _ ≤ ∑ _i : Fin (n + 2), ‖fun i => g i (x + e)‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            have := norm_le_pi_norm (fun j => g j (x + e)) i; rw [rnabs] at this
            nlinarith [abnn (g i (x + e)), sq_abs (g i (x + e))]
        _ = d * ‖fun i => g i (x + e)‖ ^ 2 := by simp [nsmul_eq_mul, d]
    have h1 : (Wh x) ^ 2 ≤ (2 * d + 1) * Mv := by
      rw [Wp_sq]
      have hM1 : ‖fun i => g i x‖ ^ 2 ≤ Mv := (le_max_left _ _).trans (le_max_right _ _)
      have hM2 : ‖fun i => g i (x + e)‖ ^ 2 ≤ Mv := (le_max_right _ _).trans (le_max_right _ _)
      have hd_nn : 0 ≤ d := by dsimp [d]; positivity
      nlinarith
    have hW_pow : (Wh x) ^ m = ((Wh x) ^ 2) ^ (m / 2) := by
      rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
    have h2 : (Wh x) ^ m ≤ (2 * d + 1) ^ (m / 2) * Mv ^ (m / 2) := by
      rw [hW_pow]
      calc
        ((Wh x) ^ 2) ^ (m / 2) ≤ ((2 * d + 1) * Mv) ^ (m / 2) := rple (sqnn _) h1 (by positivity)
        _ = (2 * d + 1) ^ (m / 2) * Mv ^ (m / 2) := mulRp (by positivity) (by linarith)
    have hMv_le : Mv ^ (m / 2) ≤ 1 + (∑ i : Fin (n + 2), |g i x| ^ m) + (∑ i : Fin (n + 2), |g i (x + e)| ^ m) := by
      have hnorm_sum : ∀ v : RN (n + 2), (‖v‖ ^ 2) ^ (m / 2) ≤ ∑ i : Fin (n + 2), |v i| ^ m := fun v => by
        rw [← rpNat ‖v‖ 2, ← rpMul (nrmNn v)]
        have : ((2 : ℕ) : ℝ) * (m / 2) = m := by push_cast; ring
        rw [this]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 2))) (fun i => ‖v i‖₊)
        have hnv : ‖v‖ = |v i₀| := by
          rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀, coe_nnnorm, rnabs]
        rw [hnv]
        exact Finset.single_le_sum (f := fun i => |v i| ^ m) (fun _ _ => rpn (abnn _) _) (Finset.mem_univ i₀)
      dsimp only [Mv]
      rcases max_choice (1 : ℝ) (max (‖fun i => g i x‖ ^ 2) (‖fun i => g i (x + e)‖ ^ 2)) with hA | hA
      · rw [hA, Real.one_rpow]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => rpn (abnn (g i x)) m, Finset.sum_nonneg (s := Finset.univ) fun i _ => rpn (abnn (g i (x + e))) m]
      · rw [hA]
        rcases max_choice (‖fun i => g i x‖ ^ 2) (‖fun i => g i (x + e)‖ ^ 2) with hB | hB
        · rw [hB]
          linarith [hnorm_sum (fun i => g i x), Finset.sum_nonneg (s := Finset.univ) fun i _ => rpn (abnn (g i (x + e))) m]
        · rw [hB]
          linarith [hnorm_sum (fun i => g i (x + e)), Finset.sum_nonneg (s := Finset.univ) fun i _ => rpn (abnn (g i x)) m]
    exact h2.trans (mlml hMv_le (by positivity))
  have h1_int : IntegrableOn (fun _ : RN (n + 2) => (1 : ℝ)) (ball (n + 2) r1) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (n + 2) r1)) := bFin r1
    exact integrable_const (1 : ℝ)
  have hs1_int : IntegrableOn (fun x => ∑ i : Fin (n + 2), |g i x| ^ m) (ball (n + 2) r1) volume := intFsum _ fun i _ => (hgm_int i).mono_set hr1_sub_unit
  have hs2_int : IntegrableOn (fun x => ∑ i : Fin (n + 2), |g i (x + e)| ^ m) (ball (n + 2) r1) volume := intFsum _ fun i _ => (((mlpIff hm_pos).mp (hgi_shift_mem i)).2).mono_set hr1_sub_rmid
  have h1s1_int : IntegrableOn (fun x => 1 + ∑ i : Fin (n + 2), |g i x| ^ m) (ball (n + 2) r1) volume := h1_int.add hs1_int
  have hdom_int : IntegrableOn (fun x => (2 * d + 1) ^ (m / 2) * (1 + (∑ i : Fin (n + 2), |g i x| ^ m) + (∑ i : Fin (n + 2), |g i (x + e)| ^ m))) (ball (n + 2) r1) volume := (h1s1_int.add hs2_int).const_mul _
  have hm_Wh_r1 : AEStronglyMeasurable Wh (volume.restrict (ball (n + 2) r1)) := by
    have h1 : AEStronglyMeasurable (fun x => eucNormSq (fun i => g i x)) (volume.restrict (ball (n + 2) r1)) := aesmFsum _ fun i _ =>
        ((hsol.1.2.1 i).aestronglyMeasurable.mono_measure (resMono hr1_sub_unit le_rfl)).pow 2
    have h2 : AEStronglyMeasurable (fun x => eucNormSq (fun i => g i (x + e))) (volume.restrict (ball (n + 2) r1)) := aesmFsum _ fun i _ =>
        ((hgi_shift_mem i).aestronglyMeasurable.mono_measure (resMono hr1_sub_rmid le_rfl)).pow 2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable ((aesmC.add h1).add h2)
  have hWh_int : IntegrableOn (fun x => (Wh x) ^ m) (ball (n + 2) r1) volume := hdom_int.mono' (hm_Wh_r1.pow_const m) (aeAll _ fun x => by
      rw [rnn (rpn (Wp_pos _ _).le _)]; exact hpt_W x)
  have hWh_le : ∫ x in ball (n + 2) r1, (Wh x) ^ m ≤ C_W := by
    have hle := intMono hWh_int hdom_int hpt_W
    rw [intCMul, intAdd h1s1_int hs2_int, intAdd h1_int hs1_int, setIntegral_const, smul_eq_mul, mul_one, intgFsum _ fun i _ => (hgm_int i).mono_set hr1_sub_unit, intgFsum _ fun i _ => (((mlpIff hm_pos).mp (hgi_shift_mem i)).2).mono_set hr1_sub_rmid] at hle
    have hvol_fin : volume (unitBall (n + 2)) ≠ ⊤ := by
      have h := (uBFin (n + 2)).measure_univ_lt_top
      rw [Measure.restrict_apply_univ] at h
      exact h.ne
    have hvol_le : (volume (ball (n + 2) r1)).toReal ≤ (volume (unitBall (n + 2))).toReal := ENNReal.toReal_mono hvol_fin (measure_mono hr1_sub_unit)
    have hgi_le1 : ∀ i : Fin (n + 2), ∫ x in ball (n + 2) r1, |g i x| ^ m ≤ ∫ x in unitBall (n + 2), |g i x| ^ m := fun i =>
      setIntegral_mono_set (hgm_int i) (aeAll _ fun _ => rpn (abnn _) _) hr1_sub_unit.eventuallyLE
    have hgi_le2 : ∀ i : Fin (n + 2), ∫ x in ball (n + 2) r1, |g i (x + e)| ^ m ≤ ∫ x in unitBall (n + 2), |g i x| ^ m := fun i => by
      have h_all : Integrable ((unitBall (n + 2)).indicator (fun x => |g i x| ^ m)) volume := (hgm_int i).integrable_indicator (uBMeas _)
      calc
        ∫ x in ball (n + 2) r1, |g i (x + e)| ^ m
          = ∫ x : RN (n + 2), (ball (n + 2) r1).indicator (fun y => |g i (y + e)| ^ m) x := (intInd (bMeas r1)).symm
        _ ≤ ∫ x : RN (n + 2), (unitBall (n + 2)).indicator (fun y => |g i y| ^ m) (x + e) := by
            refine intMono ((((mlpIff hm_pos).mp (hgi_shift_mem i)).2).mono_set hr1_sub_rmid
              |>.integrable_indicator (bMeas r1))
              (h_all.comp_add_right e) fun x => ?_
            by_cases hx : x ∈ ball (n + 2) r1
            · have hx_e : x + e ∈ unitBall (n + 2) := by
                rw [← b1Eq, memB zero_le_one]
                have hlt : eucNorm x < r1 := (memB hr1.le).mp hx
                calc
                  eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
                  _ < r1 + |h| := by rw [he_norm]; linarith
                  _ < 1 := hr1_2h
              rw [indM hx, indM hx_e]
            · rw [indNM hx]
              exact Set.indicator_nonneg (fun _ _ => rpn (abnn _) _) _
        _ = ∫ x in unitBall (n + 2), |g i x| ^ m := by
            rw [integral_add_right_eq_self _ e, intInd (uBMeas _)]
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgi_le1 i
    have hsum2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgi_le2 i
    have hvr : (volume.real (ball (n + 2) r1)) = (volume (ball (n + 2) r1)).toReal := rfl
    rw [hvr] at hle
    refine hle.trans ?_
    dsimp [C_W]
    refine mlml ?_ (by positivity)
    linarith
  have hm_Dsq_r1 : AEStronglyMeasurable Dsq (volume.restrict (ball (n + 2) r1)) := aesmFsum _ fun i _ =>
      ((((hgi_shift_mem i).aestronglyMeasurable.mono_measure (resMono hr1_sub_rmid le_rfl)).sub
        ((hsol.1.2.1 i).aestronglyMeasurable.mono_measure (resMono hr1_sub_unit le_rfl))).div_const h).pow 2
  have hDsq_le_Wh2 : ∀ x : RN (n + 2), Dsq x ≤ (2 / h ^ 2) * (Wh x) ^ 2 := fun x => by
    rw [Wp_sq]; dsimp [Dsq, dQ, eucNormSq]
    have hpt : ∀ i : Fin (n + 2), ((g i (x + e) - g i x) / h) ^ 2 ≤ (2 / h ^ 2) * ((g i x) ^ 2 + (g i (x + e)) ^ 2) := fun i => by
      rw [div_pow]
      have hsq : (g i (x + e) - g i x) ^ 2 ≤ 2 * ((g i x) ^ 2 + (g i (x + e)) ^ 2) := by
        nlinarith [sqnn (g i (x + e) + g i x)]
      have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
      rw [div_le_iff₀ hh2]
      calc
        (g i (x + e) - g i x) ^ 2 ≤ 2 * ((g i x) ^ 2 + (g i (x + e)) ^ 2) := hsq
        _ = 2 / h ^ 2 * ((g i x) ^ 2 + (g i (x + e)) ^ 2) * h ^ 2 := by field_simp [hh2.ne']
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hnn : 0 ≤ 2 / h ^ 2 := by positivity
    nlinarith
  have hIh_int_r1 : IntegrableOn (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) (ball (n + 2) r1) volume := by
    refine (hWh_int.const_mul (2 / h ^ 2)).mono'
      (((hζ_cd.continuous.pow 4).aestronglyMeasurable.mul (hm_Wh_r1.pow_const (m - 2))).mul hm_Dsq_r1)
      (aeAll _ fun x => ?_)
    have hnn : 0 ≤ (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x := mnn (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _))
        (Finset.sum_nonneg fun _ _ => sqnn _)
    rw [rnn hnn]
    have hζ4 : (ζ x) ^ 4 ≤ 1 := pow_le_one₀ (hζ_bd x).1 (hζ_bd x).2
    have hW_split : (Wh x) ^ (m - 2) * (Wh x) ^ 2 = (Wh x) ^ m := by
      rw [← rpNat (Wh x) 2, ← rpAdd (Wp_pos _ _)]; congr 1; push_cast; ring
    calc
      (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x
        ≤ 1 * (Wh x) ^ (m - 2) * ((2 / h ^ 2) * (Wh x) ^ 2) := mul_le_mul (mlmr hζ4 (rpn (Wp_pos _ _).le _))
            (hDsq_le_Wh2 x) (Finset.sum_nonneg fun _ _ => sqnn _)
            (mnn zero_le_one (rpn (Wp_pos _ _).le _))
      _ = (2 / h ^ 2) * ((Wh x) ^ (m - 2) * (Wh x) ^ 2) := by ring
      _ = (2 / h ^ 2) * (Wh x) ^ m := by rw [hW_split]
  have hIh_int : IntegrableOn (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) (unitBall (n + 2)) volume := by
    have heq : (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) =
        (ball (n + 2) r1).indicator (fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) := by
      ext x; by_cases hx : x ∈ ball (n + 2) r1
      · rw [indM hx]
      · rw [indNM hx, hζ_out x hx]; simp
    rw [heq]; exact (hIh_int_r1.integrable_indicator (bMeas r1)).integrableOn
  exact ⟨hgi_shift_mem, hWh_int, hWh_le, hIh_int_r1, hIh_int⟩

private lemma dQCoerc {n : ℕ} {m r1 r2 h Mζ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr1 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 < 1) (_hh : h ≠ 0) (hh_lt : |h| < (r2 - r1) / 2)
    (hMζ_nn : 0 ≤ Mζ)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    (hu_conj : MemLp u (ENNReal.ofReal (m / (m - 1))) (volume.restrict (ball (n + 2) r2)))
    {ζ : RN (n + 2) → ℝ} (hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_out : ∀ x, x ∉ ball (n + 2) r1 → ζ x = 0)
    (hMζ_bd : ∀ x : RN (n + 2), eucNorm (fun i => fderiv ℝ ζ x (Pi.single i 1)) ≤ Mζ)
    (k : Fin (n + 2))
    (hgi_shift_mem : ∀ i : Fin (n + 2), MemLp (fun x => g i (x + h • Pi.single k 1)) (ENNReal.ofReal m)
      (volume.restrict (ball (n + 2) ((r1 + r2) / 2))))
    (hIh_int : IntegrableOn (fun x => (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) (unitBall (n + 2)) volume) :
    (∫ x in unitBall (n + 2), (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) ≤ ((32 * Mζ) ^ 2 / (m - 1) ^ 2) * ∫ x in unitBall (n + 2), (ζ x) ^ 2 * (dQ k h u x) ^ 2 := by
  have hm_pos : 0 < m := by linarith
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  let r_mid : ℝ := (r1 + r2) / 2
  have hrmid_gt : r1 < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < r2 := by dsimp [r_mid]; linarith
  let e : RN (n + 2) := h • Pi.single k (1 : ℝ)
  have he_norm : eucNorm e = |h| := by dsimp [e]; rw [eN_smul, eN_single, mul_one]
  have hr1_h : r1 + |h| < r_mid := by dsimp [r_mid]; linarith
  have hrmid_h : r_mid + |h| < r2 := by dsimp [r_mid]; linarith
  have hr1_2h : r1 + |h| < 1 := by linarith
  have hr1_sub_unit : ball (n + 2) r1 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono hr1.le (by linarith)
  have hr1_sub_rmid : ball (n + 2) r1 ⊆ ball (n + 2) r_mid := bMono hr1.le hrmid_gt.le
  have hrmid_sub_r2 : ball (n + 2) r_mid ⊆ ball (n + 2) r2 := bMono (by linarith) hrmid_lt.le
  have hshift_in_unit : ∀ x ∈ ball (n + 2) r_mid, x + e ∈ unitBall (n + 2) := fun x hx => by
    rw [← b1Eq, memB zero_le_one]
    have h1 : eucNorm x < r_mid := (memB (by linarith)).mp hx
    calc
      eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
      _ < r_mid + |h| := by rw [he_norm]; linarith
      _ < 1 := by linarith
  let Wh : RN (n + 2) → ℝ := fun x => Wp (fun i => g i x) (fun i => g i (x + e))
  let Dsq : RN (n + 2) → ℝ := fun x => ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2
  let Ih : ℝ := ∫ x in unitBall (n + 2), (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x
  let C_A : ℝ := (32 * Mζ) ^ 2 / (m - 1) ^ 2
  have hgm_int : ∀ i : Fin (n + 2), IntegrableOn (fun x => |g i x| ^ m) (unitBall (n + 2)) volume :=
    fun i => ((mlpIff hm_pos).mp (hsol.1.2.1 i)).2
  have hu_shift_mem : MemLp (fun x => u (x + e)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r_mid)) := by
    have hu_all : MemLp ((unitBall (n + 2)).indicator u) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr hsol.1.1
    have hu_tr : MemLp (fun x => (unitBall (n + 2)).indicator u (x + e)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hu_all.aestronglyMeasurable.comp_add_right e, (((mlpIff hm_pos).mp hu_all).2).comp_add_right e⟩
    refine (hu_tr.restrict (ball (n + 2) r_mid)).congr_ae ?_
    filter_upwards [ae_restrict_mem (bMeas r_mid)] with x hx
    exact indM (hshift_in_unit x hx) u
  have hdqu_mem_r1 : MemLp (dQ k h u) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) := ((hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl)).sub
      (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))).div_const h
  have hdqg_mem_r1 : ∀ i, MemLp (dQ k h (g i)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) := fun i =>
    ((hgi_shift_mem i).mono_measure (resMono hr1_sub_rmid le_rfl) |>.sub
      ((hsol.1.2.1 i).mono_measure (resMono hr1_sub_unit le_rfl))).div_const h
  have hζ_pow_bd : ∀ (p_nat : ℕ) (x : RN (n + 2)), |(ζ x) ^ p_nat| ≤ 1 := fun p_nat x => by
    rw [abOfNn (pow_nonneg (hζ_bd x).1 _)]
    exact pow_le_one₀ (hζ_bd x).1 (hζ_bd x).2
  have hdζ_bd_i : ∀ i : Fin (n + 2), ∀ x, |fderiv ℝ ζ x (Pi.single i 1)| ≤ Mζ := fun i x =>
    (abs_le_eN (fun j => fderiv ℝ ζ x (Pi.single j 1)) i).trans (hMζ_bd x)
  let ζ4 : RN (n + 2) → ℝ := fun x => (ζ x) ^ 4
  have hζ4_cd : ContDiff ℝ (⊤ : ℕ∞) ζ4 := hζ_cd.pow 4
  have hζ4_fd : ∀ i x, fderiv ℝ ζ4 x (Pi.single i 1) = 4 * (ζ x) ^ 3 * fderiv ℝ ζ x (Pi.single i 1) := by
    intro i x
    have hd := (hζ_cd.differentiable (by simp) x).hasFDerivAt.pow 4
    have hval := congrArg (fun L : RN (n + 2) →L[ℝ] ℝ => L (Pi.single i 1)) hd.fderiv
    simpa [ζ4] using hval
  have hζ4_fd_bd : ∀ i x, |fderiv ℝ ζ4 x (Pi.single i 1)| ≤ 4 * Mζ := fun i x => by
    rw [hζ4_fd i x, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 4), abOfNn (pow_nonneg (hζ_bd x).1 3)]
    have h3 : (ζ x) ^ 3 ≤ 1 := pow_le_one₀ (hζ_bd x).1 (hζ_bd x).2
    have := hdζ_bd_i i x; nlinarith [pow_nonneg (hζ_bd x).1 3, hMζ_nn]
  let v : RN (n + 2) → ℝ := fun x => ζ4 x * dQ k h u x
  let dv : Fin (n + 2) → RN (n + 2) → ℝ :=
    fun i x => fderiv ℝ ζ4 x (Pi.single i 1) * dQ k h u x + ζ4 x * dQ k h (g i) x
  have hv_out : ∀ x, x ∉ ball (n + 2) r1 → v x = 0 := fun x hx => by simp [v, ζ4, hζ_out x hx]
  have hdv_out : ∀ i x, x ∉ ball (n + 2) r1 → dv i x = 0 := fun i x hx => by
    simp [dv, hζ4_fd i x, ζ4, hζ_out x hx]
  have hv_mem : MemLp v (ENNReal.ofReal m) volume := mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [ζ4, hζ_out x hx]) zero_le_one (hζ_pow_bd 4) hdqu_mem_r1
  have hdv_mem : ∀ i, MemLp (dv i) (ENNReal.ofReal m) volume := fun i =>
    (mulCutMlp (cdFd1 hζ4_cd i).continuous
      (fun x hx => by simp [hζ4_fd i x, hζ_out x hx]) (by positivity) (hζ4_fd_bd i) hdqu_mem_r1).add
      (mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [ζ4, hζ_out x hx]) zero_le_one (hζ_pow_bd 4) (hdqg_mem_r1 i))
  have hv_wd : ∀ i, HasWeakPartialBall v (dv i) i := fun i => by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    have hu1 := hsol.1.1.integrable hm_one
    have hgi1 := (hsol.1.2.1 i).integrable hm_one
    have h1 := wpTrCut (r := r1) (h := h) hr1 hr1_2h (k := k) hζ4_cd
      (fun x hx => by simp [ζ4, hζ_out x hx]) hu1 hgi1 (hsol.1.2.2 i)
    have h2 := wpMulSm hζ4_cd hu1 hgi1 (hsol.1.2.2 i)
    intro φ hφ
    have hbdd_int : ∀ (w f : RN (n + 2) → ℝ), IntegrableOn w (unitBall (n + 2)) volume → Continuous f → HasCompactSupport f → IntegrableOn (fun x => w x * f x) (unitBall (n + 2)) volume := by
      intro w f hw hf_c hf_cs
      obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_c.continuousOn
      refine (hw.norm.const_mul (max M0 0)).mono' (hw.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
        (aeAll _ fun x => ?_)
      rw [norm_mul, mul_comm]; refine mlmr ?_ (nrmNn _)
      by_cases hx : x ∈ tsupport f
      · exact (hM0 x hx).trans (le_max_left _ _)
      · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
        rw [h0, norm_zero]; exact le_max_right _ _
    have hφ'_cd := cdFd1 hφ.1 i
    have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ i))
    have hmem_s_u : IntegrableOn (fun x => ζ4 x * u (x + e)) (unitBall (n + 2)) volume := ((mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [hζ_out x hx]) zero_le_one (hζ_pow_bd 4)
        (hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl))).restrict (unitBall (n + 2))).integrable hm_one
    have hmem_u : IntegrableOn (fun x => ζ4 x * u x) (unitBall (n + 2)) volume := ((mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [hζ_out x hx]) zero_le_one (hζ_pow_bd 4)
        (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))).restrict (unitBall (n + 2))).integrable hm_one
    have hmem_ds : IntegrableOn (fun x => fderiv ℝ ζ4 x (Pi.single i 1) * u (x + e) + ζ4 x * g i (x + e))
        (unitBall (n + 2)) volume :=
      (((mulCutMlp (cdFd1 hζ4_cd i).continuous (fun x hx => by simp [hζ4_fd i x, hζ_out x hx])
          (by positivity) (hζ4_fd_bd i) (hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl))).add
        (mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [hζ_out x hx]) zero_le_one (hζ_pow_bd 4)
          ((hgi_shift_mem i).mono_measure (resMono hr1_sub_rmid le_rfl)))).restrict
        (unitBall (n + 2))).integrable hm_one
    have hmem_d : IntegrableOn (fun x => fderiv ℝ ζ4 x (Pi.single i 1) * u x + ζ4 x * g i x)
        (unitBall (n + 2)) volume :=
      (((mulCutMlp (cdFd1 hζ4_cd i).continuous (fun x hx => by simp [hζ4_fd i x, hζ_out x hx])
          (by positivity) (hζ4_fd_bd i) (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))).add
        (mulCutMlp (hζ_cd.continuous.pow 4) (fun x hx => by simp [hζ_out x hx]) zero_le_one (hζ_pow_bd 4)
          ((hsol.1.2.1 i).mono_measure (resMono hr1_sub_unit le_rfl)))).restrict
        (unitBall (n + 2))).integrable hm_one
    have hL_rew : (fun x => dv i x * φ x) =
        fun x => ((fderiv ℝ ζ4 x (Pi.single i 1) * u (x + e) + ζ4 x * g i (x + e)) * φ x -
          (fderiv ℝ ζ4 x (Pi.single i 1) * u x + ζ4 x * g i x) * φ x) / h := by
      ext x; dsimp [dv, dQ, e]; ring
    have hR_rew : (fun x => v x * fderiv ℝ φ x (Pi.single i 1)) =
        fun x => (ζ4 x * u (x + e) * fderiv ℝ φ x (Pi.single i 1) -
          ζ4 x * u x * fderiv ℝ φ x (Pi.single i 1)) / h := by
      ext x; dsimp [v, dQ, e]; ring
    rw [hL_rew, integral_div, intSub (hbdd_int _ φ hmem_ds hφ.1.continuous hφ.2.1) (hbdd_int _ φ hmem_d hφ.1.continuous hφ.2.1), h1 φ hφ, h2 φ hφ, hR_rew, integral_div, intSub (hbdd_int _ _ hmem_s_u hφ'_cd.continuous hφ'_cs) (hbdd_int _ _ hmem_u hφ'_cd.continuous hφ'_cs)]
    ring
  let φ : RN (n + 2) → ℝ := fun x => - dQ k (-h) v x
  let dφ : Fin (n + 2) → RN (n + 2) → ℝ := fun i x => - dQ k (-h) (dv i) x
  have hφ_out : ∀ x, x ∉ ball (n + 2) r_mid → φ x = 0 := fun x hx => by
    have h1 : x ∉ ball (n + 2) r1 := fun hm => hx (hr1_sub_rmid hm)
    have h2 : x + (-h) • Pi.single k 1 ∉ ball (n + 2) r1 := fun hm => hx (by
      rw [memB (by linarith)]
      have hlt : eucNorm (x + (-h) • Pi.single k 1) < r1 := (memB hr1.le).mp hm
      have he' : eucNorm ((-h) • Pi.single k (1 : ℝ)) = |h| := by
        rw [eN_smul, abs_neg, eN_single, mul_one]
      have hxeq : x = (x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1 := by abel
      calc
        eucNorm x = eucNorm ((x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1) := by rw [← hxeq]
        _ ≤ eucNorm (x + (-h) • Pi.single k 1) + eucNorm ((-h) • Pi.single k 1) := eN_sub _ _
        _ < r1 + |h| := by rw [he']; linarith
        _ < r_mid := hr1_h)
    dsimp only [φ, dQ]
    rw [hv_out _ h1, hv_out _ h2]; simp
  have hdφ_out : ∀ i x, x ∉ ball (n + 2) r_mid → dφ i x = 0 := fun i x hx => by
    have h1 : x ∉ ball (n + 2) r1 := fun hm => hx (hr1_sub_rmid hm)
    have h2 : x + (-h) • Pi.single k 1 ∉ ball (n + 2) r1 := fun hm => hx (by
      rw [memB (by linarith)]
      have hlt : eucNorm (x + (-h) • Pi.single k 1) < r1 := (memB hr1.le).mp hm
      have he' : eucNorm ((-h) • Pi.single k (1 : ℝ)) = |h| := by
        rw [eN_smul, abs_neg, eN_single, mul_one]
      have hxeq : x = (x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1 := by abel
      calc
        eucNorm x = eucNorm ((x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1) := by rw [← hxeq]
        _ ≤ eucNorm (x + (-h) • Pi.single k 1) + eucNorm ((-h) • Pi.single k 1) := eN_sub _ _
        _ < r1 + |h| := by rw [he']; linarith
        _ < r_mid := hr1_h)
    dsimp only [dφ, dQ]
    rw [hdv_out i _ h1, hdv_out i _ h2]; simp
  have hφ_mem : MemLp φ (ENNReal.ofReal m) volume := by
    have ht : MemLp (fun x => v (x + (-h) • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hv_mem.aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp hv_mem).2).comp_add_right _⟩
    exact ((ht.sub hv_mem).div_const (-h)).neg
  have hdφ_mem : ∀ i, MemLp (dφ i) (ENNReal.ofReal m) volume := fun i => by
    have ht : MemLp (fun x => dv i (x + (-h) • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨(hdv_mem i).aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp (hdv_mem i)).2).comp_add_right _⟩
    exact ((ht.sub (hdv_mem i)).div_const (-h)).neg
  have hφ_wd : ∀ i, HasWeakPartialBall φ (dφ i) i := fun i => by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    have hbase : HasWeakPartialBall (dQ k (-h) v) (dQ k (-h) (dv i)) i := wpDQ (r := r1) (h := -h) (k := k) hr1 (by rw [abs_neg]; exact hr1_2h) hv_out (hdv_out i)
        ((hv_mem.restrict (unitBall (n + 2))).integrable hm_one)
        (((hdv_mem i).restrict (unitBall (n + 2))).integrable hm_one) (hv_wd i)
    intro ψ hψ
    have h1 := hbase ψ hψ
    have hL : (fun x => dφ i x * ψ x) = fun x => -(dQ k (-h) (dv i) x * ψ x) := by ext x; dsimp [dφ]; ring
    have hR : (fun x => φ x * fderiv ℝ ψ x (Pi.single i 1)) =
        fun x => -(dQ k (-h) v x * fderiv ℝ ψ x (Pi.single i 1)) := by ext x; dsimp [φ]; ring
    rw [hL, hR, integral_neg, integral_neg, h1]
  have hpde0 := wSolTest hm1 hm2 (by linarith : 0 < r_mid) (by linarith) hsol hφ_mem hdφ_mem hφ_out hdφ_out hφ_wd
  have hq_conj : (m / (m - 1)).HolderConjugate m := (Real.holderConjugate_iff.mpr ⟨hm1, by
    field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩).symm
  have hF_q : ∀ i : Fin (n + 2), IntegrableOn (fun x => |fF m (fun j => g j x) i| ^ (m / (m - 1))) (unitBall (n + 2)) volume := by
    intro i
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    have hdom := ((integrable_const (1 : ℝ)).add (intFsum Finset.univ fun j _ => hgm_int j)).const_mul
      ((((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2))
    have hm_F : AEStronglyMeasurable (fun x => fF m (fun j => g j x) i) (volume.restrict (unitBall (n + 2))) := ((aesmC.add (aesmFsum _ fun j _ =>
        (hsol.1.2.1 j).aestronglyMeasurable.pow 2)).pow_const (m / 2 - 1)).mul (hsol.1.2.1 i).aestronglyMeasurable
    refine hdom.mono' (hm_F.abs.pow_const _) (aeAll _ fun x => ?_)
    rw [rnn (rpn (abnn _) _)]
    have h1 := fFAbsLe hm1 hm2 (fun j => g j x) i
    have h2 : |fF m (fun j => g j x) i| ^ (m / (m - 1)) ≤ (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
      calc
        |fF m (fun j => g j x) i| ^ (m / (m - 1))
          ≤ ((1 + eucNormSq (fun j => g j x)) ^ ((m - 1) / 2)) ^ (m / (m - 1)) := rple (abnn _) h1 (by positivity)
        _ = (1 + eucNormSq (fun j => g j x)) ^ (m / 2) := by
            rw [← rpMul (by linarith [eSq_nn (fun j => g j x)])]
            congr 1; field_simp [show m - 1 ≠ 0 by linarith]
    exact h2.trans (eSqRpowLe hm_pos _)
  have hF_shift_q : ∀ i : Fin (n + 2), IntegrableOn (fun x => |fF m (fun j => g j (x + e)) i| ^ (m / (m - 1)))
      (ball (n + 2) r1) volume := by
    intro i
    have hF_all : Integrable ((unitBall (n + 2)).indicator (fun x => |fF m (fun j => g j x) i| ^ (m / (m - 1)))) volume := (hF_q i).integrable_indicator (uBMeas _)
    refine ((hF_all.comp_add_right e).integrableOn (s := ball (n + 2) r1)).congr_fun (fun x hx => ?_) (bMeas r1)
    exact indM (hshift_in_unit x (hr1_sub_rmid hx)) _
  have hm_F : ∀ i, AEStronglyMeasurable (fun x => fF m (fun j => g j x) i) (volume.restrict (unitBall (n + 2))) := fun i =>
    ((aesmC.add (aesmFsum _ fun j _ =>
      (hsol.1.2.1 j).aestronglyMeasurable.pow 2)).pow_const (m / 2 - 1)).mul (hsol.1.2.1 i).aestronglyMeasurable
  have hm_F_shift : ∀ i, AEStronglyMeasurable (fun x => fF m (fun j => g j (x + e)) i) (volume.restrict (ball (n + 2) r1)) := fun i =>
    ((aesmC.add (aesmFsum _ fun j _ =>
      ((hgi_shift_mem j).aestronglyMeasurable.mono_measure (resMono hr1_sub_rmid le_rfl)).pow 2)).pow_const (m / 2 - 1)).mul
      ((hgi_shift_mem i).aestronglyMeasurable.mono_measure (resMono hr1_sub_rmid le_rfl))
  have hprod_ibp_int : ∀ i : Fin (n + 2), IntegrableOn (fun x => dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) (unitBall (n + 2)) volume := fun i => by
    have h1_r1 : IntegrableOn (fun x => fF m (fun j => g j (x + e)) i * dv i x) (ball (n + 2) r1) volume := (intHolder hq_conj (hm_F_shift i) ((hdv_mem i).aestronglyMeasurable.restrict)
        (hF_shift_q i) (((mlpIff hm_pos).mp (hdv_mem i)).2.integrableOn)).1
    have h2_r1 : IntegrableOn (fun x => fF m (fun j => g j x) i * dv i x) (ball (n + 2) r1) volume := (intHolder hq_conj ((hm_F i).mono_measure (resMono hr1_sub_unit le_rfl))
        ((hdv_mem i).aestronglyMeasurable.restrict) ((hF_q i).mono_set hr1_sub_unit)
        (((mlpIff hm_pos).mp (hdv_mem i)).2.integrableOn)).1
    have hdiff_r1 : IntegrableOn (fun x => dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) (ball (n + 2) r1) volume := by
      have heq : (fun x => dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) =
          fun x => (fF m (fun j => g j (x + e)) i * dv i x - fF m (fun j => g j x) i * dv i x) / h := by
        ext x; dsimp [dQ, e]; ring
      rw [heq]; exact (h1_r1.sub h2_r1).div_const h
    have heq_ind : (fun x => dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) =
        (ball (n + 2) r1).indicator (fun x => dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) := by
      ext x; by_cases hx : x ∈ ball (n + 2) r1
      · rw [indM hx]
      · rw [indNM hx, hdv_out i x hx, mul_zero]
    rw [heq_ind]; exact (hdiff_r1.integrable_indicator (bMeas r1)).integrableOn
  have hpde_ibp : ∫ x in unitBall (n + 2), ∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x = 0 := by
    rw [intgFsum _ fun i _ => hprod_ibp_int i]
    have hsum0 : ∑ i : Fin (n + 2), ∫ x in unitBall (n + 2), fF m (fun j => g j x) i * dφ i x = 0 := by
      rw [← intgFsum]
      · exact hpde0
      · intro i _
        exact (intHolder hq_conj (hm_F i) ((hdφ_mem i).aestronglyMeasurable.restrict)
          (hF_q i) (((mlpIff hm_pos).mp (hdφ_mem i)).2.integrableOn)).1
    rw [← hsum0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : IntegrableOn (fun x => fF m (fun j => g j (x + e)) i * dv i x) (unitBall (n + 2)) volume := by
      have h1_r1 := (intHolder hq_conj (hm_F_shift i) ((hdv_mem i).aestronglyMeasurable.restrict)
        (hF_shift_q i) (((mlpIff hm_pos).mp (hdv_mem i)).2.integrableOn)).1
      have heq : (fun x => fF m (fun j => g j (x + e)) i * dv i x) =
          (ball (n + 2) r1).indicator (fun x => fF m (fun j => g j (x + e)) i * dv i x) := by
        ext x; by_cases hx : x ∈ ball (n + 2) r1
        · rw [indM hx]
        · rw [indNM hx, hdv_out i x hx, mul_zero]
      rw [heq]; exact (h1_r1.integrable_indicator (bMeas r1)).integrableOn
    have hi2 : IntegrableOn (fun x => fF m (fun j => g j x) i * dv i x) (unitBall (n + 2)) volume := (intHolder hq_conj (hm_F i) ((hdv_mem i).aestronglyMeasurable.restrict)
        (hF_q i) (((mlpIff hm_pos).mp (hdv_mem i)).2.integrableOn)).1
    exact (intDIbp hr1 hr1_2h k (hdv_out i) hi1 hi2).symm
  have hu_L2_r2 : MemLp u (ENNReal.ofReal 2) (volume.restrict (ball (n + 2) r2)) := by
    have : IsFiniteMeasure (volume.restrict (ball (n + 2) r2)) := bFin r2
    have h2le : (2 : ℝ) ≤ m / (m - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact hu_conj.mono_exponent (ofRLe h2le)
  have hdqu_L2_r1 : IntegrableOn (fun x => (ζ x) ^ 2 * (dQ k h u x) ^ 2) (unitBall (n + 2)) volume := by
    have hu_r2_all : MemLp ((ball (n + 2) r2).indicator u) (ENNReal.ofReal 2) volume := (memLp_indicator_iff_restrict (bMeas r2)).mpr hu_L2_r2
    have hu_tr : MemLp (fun x => (ball (n + 2) r2).indicator u (x + e)) (ENNReal.ofReal 2) volume := (mlpIff (by norm_num : (0 : ℝ) < 2)).mpr ⟨hu_r2_all.aestronglyMeasurable.comp_add_right e, (((mlpIff (by norm_num : (0 : ℝ) < 2)).mp hu_r2_all).2).comp_add_right e⟩
    have hu_s_r1 : MemLp (fun x => u (x + e)) (ENNReal.ofReal 2) (volume.restrict (ball (n + 2) r1)) := by
      refine (hu_tr.restrict (ball (n + 2) r1)).congr_ae ?_
      filter_upwards [ae_restrict_mem (bMeas r1)] with x hx
      have hx_r2 : x + e ∈ ball (n + 2) r2 := by
        rw [memB (by linarith)]
        have hlt : eucNorm x < r1 := (memB hr1.le).mp hx
        calc
          eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
          _ < r1 + |h| := by rw [he_norm]; linarith
          _ < r2 := by linarith
      exact indM hx_r2 u
    have hdqu2 : MemLp (dQ k h u) (ENNReal.ofReal 2) (volume.restrict (ball (n + 2) r1)) := (hu_s_r1.sub (hu_L2_r2.mono_measure (resMono (hr1_sub_rmid.trans hrmid_sub_r2) le_rfl))).div_const h
    have hi_r1 : IntegrableOn (fun x => (ζ x) ^ 2 * (dQ k h u x) ^ 2) (ball (n + 2) r1) volume := by
      have hi2 := ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp hdqu2).2
      refine hi2.mono' ((hζ_cd.continuous.pow 2).aestronglyMeasurable.mul (hdqu2.aestronglyMeasurable.pow 2))
        (aeAll _ fun x => ?_)
      rw [rnn (mnn (sqnn _) (sqnn _)), Real.rpow_two, sq_abs]
      have hζ2 : (ζ x) ^ 2 ≤ 1 := by nlinarith [(hζ_bd x).1, (hζ_bd x).2]
      nlinarith [sqnn (dQ k h u x)]
    have heq : (fun x => (ζ x) ^ 2 * (dQ k h u x) ^ 2) =
        (ball (n + 2) r1).indicator (fun x => (ζ x) ^ 2 * (dQ k h u x) ^ 2) := by
      ext x; by_cases hx : x ∈ ball (n + 2) r1
      · rw [indM hx]
      · rw [indNM hx, hζ_out x hx]; simp
    rw [heq]; exact (hi_r1.integrable_indicator (bMeas r1)).integrableOn
  have hpt_coerc : ∀ x : RN (n + 2), ((m - 1) / 2) * ((ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) ≤ (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) + ((32 * Mζ) ^ 2 / (2 * (m - 1))) * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) := by
    intro x
    let p : RN (n + 2) := fun j => g j (x + e)
    let q : RN (n + 2) := fun j => g j x
    have hW_symm : Wp p q = Wh x := by dsimp [Wp, Wh, p, q]; congr 1; ring
    have hcoerc := fFCoerc hm1 hm2 p q
    rw [hW_symm] at hcoerc
    have hcoerc_h : (m - 1) * (Wh x) ^ (m - 2) * Dsq x ≤ ∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dQ k h (g i) x := by
      have hdiv := div_le_div_of_nonneg_right hcoerc (sqnn h)
      have hL : (m - 1) * (Wh x) ^ (m - 2) * eucNormSq (p - q) / h ^ 2 = (m - 1) * (Wh x) ^ (m - 2) * Dsq x := by
        dsimp [Dsq, dQ, eucNormSq, p, q, e]
        rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
      have hR : (∑ i : Fin (n + 2), (fF m p i - fF m q i) * (p i - q i)) / h ^ 2 =
          ∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dQ k h (g i) x := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp [dQ, p, q, e]; ring
      rwa [hL, hR] at hdiv
    have hlip := fFLip hm1 hm2 p q
    rw [hW_symm] at hlip
    have hlip_h : eucNorm (fun i => dQ k h (fun y => fF m (fun j => g j y) i) x) ≤ 8 * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) := by
      have hL : eucNorm (fun i => dQ k h (fun y => fF m (fun j => g j y) i) x) =
          eucNorm (fun i => fF m p i - fF m q i) / |h| := by
        have : (fun i => dQ k h (fun y => fF m (fun j => g j y) i) x) =
            h⁻¹ • (fun i => fF m p i - fF m q i) := by ext i; dsimp [dQ, p, q, e]; ring
        rw [this, eN_smul, abs_inv, inv_mul_eq_div]
      have hR : Real.sqrt (Dsq x) = eucNorm (p - q) / |h| := by
        have : (fun i => dQ k h (g i) x) = h⁻¹ • (p - q) := by ext i; dsimp [dQ, p, q, e]; ring
        change eucNorm (fun i => dQ k h (g i) x) = _
        rw [this, eN_smul, abs_inv, inv_mul_eq_div]
      rw [hL, hR, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlip (abnn h)
    have hcross : |∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * (4 * (ζ x) ^ 3 * fderiv ℝ ζ x (Pi.single i 1) * dQ k h u x)| ≤ 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) := by
      have hpull : (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * (4 * (ζ x) ^ 3 * fderiv ℝ ζ x (Pi.single i 1) * dQ k h u x)) =
          (4 * (ζ x) ^ 3 * dQ k h u x) * ∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * fderiv ℝ ζ x (Pi.single i 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 4), abOfNn (pow_nonneg (hζ_bd x).1 3)]
      have hcs := eIn_le (fun i => dQ k h (fun y => fF m (fun j => g j y) i) x)
        (fun i => fderiv ℝ ζ x (Pi.single i 1))
      have hinner : |∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * fderiv ℝ ζ x (Pi.single i 1)| ≤ 8 * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) * Mζ := hcs.trans (mul_le_mul hlip_h (hMζ_bd x) (eN_nn _)
          (mnn (mnn (by norm_num) (rpn (Wp_pos _ _).le _)) (Real.sqrt_nonneg _)))
      calc
        4 * (ζ x) ^ 3 * |dQ k h u x| *
            |∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * fderiv ℝ ζ x (Pi.single i 1)|
          ≤ 4 * (ζ x) ^ 3 * |dQ k h u x| * (8 * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) * Mζ) := mlml hinner
              (mnn (mnn (by norm_num) (pow_nonneg (hζ_bd x).1 3)) (abnn _))
        _ = 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) := by ring
    have hyoung : 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) ≤ ((m - 1) / 2) * ((ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x) + ((32 * Mζ) ^ 2 / (2 * (m - 1))) * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) := by
      let a : ℝ := (ζ x) ^ 2 * (Wh x) ^ ((m - 2) / 2) * Real.sqrt (Dsq x)
      let b : ℝ := 32 * Mζ * ζ x * (Wh x) ^ ((m - 2) / 2) * |dQ k h u x|
      have hab_eq : a * b = 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) := by
        dsimp [a, b]
        have hWadd : (Wh x) ^ ((m - 2) / 2) * (Wh x) ^ ((m - 2) / 2) = (Wh x) ^ (m - 2) := by
          rw [← rpAdd (Wp_pos _ _)]; congr 1; ring
        calc
          (ζ x) ^ 2 * (Wh x) ^ ((m - 2) / 2) * Real.sqrt (Dsq x) * (32 * Mζ * ζ x * (Wh x) ^ ((m - 2) / 2) * |dQ k h u x|)
            = 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * ((Wh x) ^ ((m - 2) / 2) * (Wh x) ^ ((m - 2) / 2)) * Real.sqrt (Dsq x) := by ring
          _ = 32 * Mζ * (ζ x) ^ 3 * |dQ k h u x| * (Wh x) ^ (m - 2) * Real.sqrt (Dsq x) := by rw [hWadd]
      have ha2 : a ^ 2 = (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x := by
        dsimp [a]
        have hW2 : ((Wh x) ^ ((m - 2) / 2)) ^ 2 = (Wh x) ^ (m - 2) := by
          rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, hW2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sqnn _)]; ring
      have hb2 : b ^ 2 ≤ (32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) := by
        dsimp [b]
        have hW2 : ((Wh x) ^ ((m - 2) / 2)) ^ 2 = (Wh x) ^ (m - 2) := by
          rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
        have hWle1 : (Wh x) ^ (m - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (Wp_ge1 _ _) (by linarith)
        calc
          (32 * Mζ * ζ x * (Wh x) ^ ((m - 2) / 2) * |dQ k h u x|) ^ 2
            = (32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) * ((Wh x) ^ ((m - 2) / 2)) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
          _ = (32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) * (Wh x) ^ (m - 2) := by rw [hW2]
          _ ≤ (32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) * 1 := by gcongr
          _ = (32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) := mul_one _
      have hsq_nn : 0 ≤ (Real.sqrt (m - 1) * a - b / Real.sqrt (m - 1)) ^ 2 := sqnn _
      have hsqrt_pos : 0 < Real.sqrt (m - 1) := Real.sqrt_pos.mpr (by linarith)
      have hsq_m : Real.sqrt (m - 1) ^ 2 = m - 1 := Real.sq_sqrt (by linarith)
      have h2ab : a * b ≤ ((m - 1) / 2) * a ^ 2 + (1 / (2 * (m - 1))) * b ^ 2 := by
        have hm1_ne : m - 1 ≠ 0 := by linarith
        have h1 : (Real.sqrt (m - 1) * a - b / Real.sqrt (m - 1)) ^ 2 =
            (Real.sqrt (m - 1)) ^ 2 * a ^ 2 - 2 * (a * b) + b ^ 2 / (Real.sqrt (m - 1)) ^ 2 := by
          field_simp [hsqrt_pos.ne']; ring
        rw [hsq_m] at h1
        have hhalf : (1 / (2 * (m - 1))) * b ^ 2 = (b ^ 2 / (m - 1)) / 2 := by
          field_simp [hm1_ne]
        linarith
      rw [← hab_eq]
      have h1 : (1 / (2 * (m - 1))) * b ^ 2 ≤ ((32 * Mζ) ^ 2 / (2 * (m - 1))) * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) := by
        have := mlml hb2 (by positivity : 0 ≤ 1 / (2 * (m - 1)))
        linarith [show (1 / (2 * (m - 1))) * ((32 * Mζ) ^ 2 * ((ζ x) ^ 2 * (dQ k h u x) ^ 2)) =
          ((32 * Mζ) ^ 2 / (2 * (m - 1))) * ((ζ x) ^ 2 * (dQ k h u x) ^ 2) by ring]
      rw [ha2] at h2ab
      linarith
    have hsplit_sum : (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) =
        (ζ x) ^ 4 * (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dQ k h (g i) x) +
        ∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * (4 * (ζ x) ^ 3 * fderiv ℝ ζ x (Pi.single i 1) * dQ k h u x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp [dv, ζ4]; rw [hζ4_fd i x]; ring
    rw [hsplit_sum]
    have h1 := mlml hcoerc_h (pow_nonneg (hζ_bd x).1 4)
    have hneg := neg_le_abs (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * (4 * (ζ x) ^ 3 * fderiv ℝ ζ x (Pi.single i 1) * dQ k h u x))
    linarith
  have hrhs_add_int : IntegrableOn (fun x =>
      (∑ i : Fin (n + 2), dQ k h (fun y => fF m (fun j => g j y) i) x * dv i x) +
      ((32 * Mζ) ^ 2 / (2 * (m - 1))) * ((ζ x) ^ 2 * (dQ k h u x) ^ 2))
      (unitBall (n + 2)) volume :=
    (intFsum Finset.univ fun i _ => hprod_ibp_int i).add (hdqu_L2_r1.const_mul ((32 * Mζ) ^ 2 / (2 * (m - 1))))
  have hint_le := intMono (hIh_int.const_mul ((m - 1) / 2)) hrhs_add_int hpt_coerc
  rw [intCMul, intAdd (intFsum Finset.univ fun i _ => hprod_ibp_int i)
    (hdqu_L2_r1.const_mul _), hpde_ibp, zero_add, intCMul] at hint_le
  have hmul := mlml hint_le (by positivity : 0 ≤ 2 / (m - 1))
  have hL_simp : (2 / (m - 1)) * (((m - 1) / 2) * Ih) = Ih := by field_simp [show m - 1 ≠ 0 by linarith]
  have hR_simp : (2 / (m - 1)) * (((32 * Mζ) ^ 2 / (2 * (m - 1))) * ∫ x in unitBall (n + 2), (ζ x) ^ 2 * (dQ k h u x) ^ 2) =
      C_A * ∫ x in unitBall (n + 2), (ζ x) ^ 2 * (dQ k h u x) ^ 2 := by
    dsimp [C_A]; field_simp [show m - 1 ≠ 0 by linarith]
  rwa [hL_simp, hR_simp] at hmul

private lemma rpowAddLe {m a b : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / m) ≤ a ^ (1 / m) + b ^ (1 / m) := by
  have hm_pos : 0 < m := by linarith
  have ha_nn : 0 ≤ a ^ (1 / m) := rpn ha _
  have hb_nn : 0 ≤ b ^ (1 / m) := rpn hb _
  have hpow_ge : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ m + y ^ m ≤ (x + y) ^ m := fun x y hx hy => by
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      rw [hx0, hy0, add_zero, rp0 hm_pos.ne', add_zero]
    · have h1' : (x / (x + y)) ^ m ≤ x / (x + y) := by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · simp [rp0 hm_pos.ne']
        · calc
            (x / (x + y)) ^ m ≤ (x / (x + y)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (div_pos hxpos hpos) (div_le_one_of_le₀ (by linarith) hpos.le) hm
            _ = x / (x + y) := rp1 _
      have h2' : (y / (x + y)) ^ m ≤ y / (x + y) := by
        rcases eq_or_lt_of_le hy with rfl | hypos
        · simp [rp0 hm_pos.ne']
        · calc
            (y / (x + y)) ^ m ≤ (y / (x + y)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (div_pos hypos hpos) (div_le_one_of_le₀ (by linarith) hpos.le) hm
            _ = y / (x + y) := rp1 _
      rw [Real.div_rpow hx hpos.le] at h1'
      rw [Real.div_rpow hy hpos.le] at h2'
      have hadd : x ^ m / (x + y) ^ m + y ^ m / (x + y) ^ m ≤ 1 := by
        have : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
        linarith
      rw [← add_div, div_le_one (Real.rpow_pos_of_pos hpos m)] at hadd
      exact hadd
  have h1 : a + b ≤ (a ^ (1 / m) + b ^ (1 / m)) ^ m := by
    have h := hpow_ge (a ^ (1 / m)) (b ^ (1 / m)) ha_nn hb_nn
    rwa [← rpMul ha, ← rpMul hb, one_div_mul_cancel hm_pos.ne', rp1, rp1] at h
  have hr := rple (add_nonneg ha hb) h1 (by positivity : 0 ≤ 1 / m)
  rwa [← rpMul (add_nonneg ha_nn hb_nn), mul_one_div_cancel hm_pos.ne', rp1] at hr

private lemma absAddRpow {m a b : ℝ} (hm : 0 < m) :
    |a + b| ^ m ≤ 2 ^ m * (|a| ^ m + |b| ^ m) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    have := abs_add_le a b; linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have h2 := rple (abnn _) h1 hm.le
  rw [mulRp (by norm_num) (le_trans (abnn _) (le_max_right _ _))] at h2
  rcases max_choice |a| |b| with hmax | hmax
  · rw [hmax] at h2; nlinarith [rpn (abnn b) m, rpn (by norm_num : (0 : ℝ) ≤ 2) m]
  · rw [hmax] at h2; nlinarith [rpn (abnn a) m, rpn (by norm_num : (0 : ℝ) ≤ 2) m]

private lemma dQT2Bd {n : ℕ} {m r1 r2 h C_W : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr1 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 < 1) (hCW_nn : 0 ≤ C_W)
    {g : Fin (n + 2) → RN (n + 2) → ℝ}
    {ζ : RN (n + 2) → ℝ} (hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_out : ∀ x, x ∉ ball (n + 2) r1 → ζ x = 0)
    (k : Fin (n + 2))
    (hm_Wh_r1 : AEStronglyMeasurable
      (fun x => Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1)))
      (volume.restrict (ball (n + 2) r1)))
    (hdqg_mem_r1 : MemLp (dQ k h (g k)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)))
    (hWh_int : IntegrableOn (fun x => (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ m)
      (ball (n + 2) r1) volume)
    (hWh_le : ∫ x in ball (n + 2) r1, (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ m ≤ C_W)
    (hIh_int_r1 : IntegrableOn (fun x => (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) (ball (n + 2) r1) volume)
    (hIh_int : IntegrableOn (fun x => (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) (unitBall (n + 2)) volume) :
    (∫ x : RN (n + 2), |(ζ x) ^ 2 * dQ k h (g k) x| ^ m) ^ (1 / m) ≤ Real.sqrt (∫ x in unitBall (n + 2), (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) * C_W ^ ((2 - m) / (2 * m)) := by
  have hm_pos : 0 < m := by linarith
  have hr1_sub_unit : ball (n + 2) r1 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono hr1.le (by linarith)
  let e : RN (n + 2) := h • Pi.single k (1 : ℝ)
  let Wh : RN (n + 2) → ℝ := fun x => Wp (fun i => g i x) (fun i => g i (x + e))
  let Dsq : RN (n + 2) → ℝ := fun x => ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2
  let Ih : ℝ := ∫ x in unitBall (n + 2), (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x
  have hIh_nn : 0 ≤ Ih := intnn fun _ =>
    mnn (mnn (pow_nonneg (hζ_bd _).1 4) (rpn (Wp_pos _ _).le _))
      (Finset.sum_nonneg fun _ _ => sqnn _)
  let T2 : RN (n + 2) → ℝ := fun x => (ζ x) ^ 2 * dQ k h (g k) x
  change (∫ x : RN (n + 2), |T2 x| ^ m) ^ (1 / m) ≤ Real.sqrt Ih * C_W ^ ((2 - m) / (2 * m))
  have hres_T2 : ∫ x : RN (n + 2), |T2 x| ^ m = ∫ x in ball (n + 2) r1, |T2 x| ^ m := by
    rw [← intInd (bMeas r1)]
    congr 1; ext x; by_cases hx : x ∈ ball (n + 2) r1
    · rw [indM hx]
    · rw [indNM hx]; simp [T2, hζ_out x hx, rp0 hm_pos.ne']
  rw [hres_T2]
  have h2m_conj : (2 / m).HolderConjugate (2 / (2 - m)) := Real.holderConjugate_iff.mpr ⟨by
    rw [one_lt_div hm_pos]; exact hm2, by field_simp [hm_pos.ne', (by linarith : 2 - m ≠ 0)]; ring⟩
  let U : RN (n + 2) → ℝ := fun x => ((ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2) ^ (m / 2)
  let V : RN (n + 2) → ℝ := fun x => (Wh x) ^ (m * (2 - m) / 2)
  have hUV_eq : ∀ x, |T2 x| ^ m = |U x * V x| := fun x => by
    dsimp [T2, U, V]
    have hnnU : 0 ≤ (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 := mnn (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _)) (sqnn _)
    rw [abOfNn (mnn (rpn hnnU _) (rpn (Wp_pos _ _).le _))]
    rw [abs_mul, abOfNn (sqnn (ζ x)), mulRp (sqnn _) (abnn _), mulRp (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _)) (sqnn _), mulRp (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _)]
    have h1 : ((ζ x) ^ 2) ^ m = ((ζ x) ^ 4) ^ (m / 2) := by
      rw [← rpNat (ζ x) 2, ← rpNat (ζ x) 4, ← rpMul (hζ_bd x).1, ← rpMul (hζ_bd x).1]; congr 1; push_cast; ring
    have h2 : |dQ k h (g k) x| ^ m = ((dQ k h (g k) x) ^ 2) ^ (m / 2) := by
      rw [← sq_abs, ← rpNat, ← rpMul (abnn _)]; congr 1; push_cast; ring
    have h3 : ((Wh x) ^ (m - 2)) ^ (m / 2) * (Wh x) ^ (m * (2 - m) / 2) = 1 := by
      rw [← rpMul (Wp_pos _ _).le, ← rpAdd (Wp_pos _ _)]
      have : (m - 2) * (m / 2) + m * (2 - m) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    rw [h1, h2]
    calc
      ((ζ x) ^ 4) ^ (m / 2) * ((dQ k h (g k) x) ^ 2) ^ (m / 2)
        = ((ζ x) ^ 4) ^ (m / 2) * ((dQ k h (g k) x) ^ 2) ^ (m / 2) * 1 := (mul_one _).symm
      _ = ((ζ x) ^ 4) ^ (m / 2) * ((dQ k h (g k) x) ^ 2) ^ (m / 2) * (((Wh x) ^ (m - 2)) ^ (m / 2) * (Wh x) ^ (m * (2 - m) / 2)) := by rw [h3]
      _ = ((ζ x) ^ 4) ^ (m / 2) * ((Wh x) ^ (m - 2)) ^ (m / 2) * ((dQ k h (g k) x) ^ 2) ^ (m / 2) * (Wh x) ^ (m * (2 - m) / 2) := by ring
  have hU_pow : (fun x => |U x| ^ (2 / m)) = fun x => (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 := by
    ext x; dsimp [U]
    have hnnU : 0 ≤ (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 := mnn (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _)) (sqnn _)
    rw [abOfNn (rpn hnnU _), ← rpMul hnnU]
    have : (m / 2) * (2 / m) = 1 := by field_simp [hm_pos.ne']
    rw [this, rp1]
  have hV_pow : (fun x => |V x| ^ (2 / (2 - m))) = fun x => (Wh x) ^ m := by
    ext x; dsimp [V]
    rw [abOfNn (rpn (Wp_pos _ _).le _), ← rpMul (Wp_pos _ _).le]
    have : (m * (2 - m) / 2) * (2 / (2 - m)) = m := by field_simp [(by linarith : 2 - m ≠ 0)]
    rw [this]
  have hU_meas : AEStronglyMeasurable U (volume.restrict (ball (n + 2) r1)) := (((hζ_cd.continuous.pow 4).aestronglyMeasurable.mul (hm_Wh_r1.pow_const (m - 2))).mul
      (hdqg_mem_r1.aestronglyMeasurable.pow 2)).pow_const (m / 2)
  have hV_meas : AEStronglyMeasurable V (volume.restrict (ball (n + 2) r1)) := hm_Wh_r1.pow_const (m * (2 - m) / 2)
  have hU_int : IntegrableOn (fun x => |U x| ^ (2 / m)) (ball (n + 2) r1) volume := by
    rw [hU_pow]
    refine hIh_int_r1.mono'
      (((hζ_cd.continuous.pow 4).aestronglyMeasurable.mul (hm_Wh_r1.pow_const (m - 2))).mul
        (hdqg_mem_r1.aestronglyMeasurable.pow 2)) (aeAll _ fun x => ?_)
    have hnn : 0 ≤ (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 := mnn (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _)) (sqnn _)
    rw [rnn hnn]
    refine mlml ?_ (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _))
    exact Finset.single_le_sum (f := fun i => (dQ k h (g i) x) ^ 2) (fun _ _ => sqnn _) (Finset.mem_univ k)
  have hV_int : IntegrableOn (fun x => |V x| ^ (2 / (2 - m))) (ball (n + 2) r1) volume := by
    rw [hV_pow]; exact hWh_int
  have hhold := (intHolder h2m_conj hU_meas hV_meas hU_int hV_int).2
  rw [hU_pow, hV_pow] at hhold
  have hU_le_Ih : ∫ x in ball (n + 2) r1, (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 ≤ Ih := by
    have h1 : ∫ x in ball (n + 2) r1, (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2 ≤ ∫ x in ball (n + 2) r1, (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x := intMono (by rw [← hU_pow]; exact hU_int) hIh_int_r1 fun x =>
        mlml
          (Finset.single_le_sum (f := fun i => (dQ k h (g i) x) ^ 2) (fun _ _ => sqnn _) (Finset.mem_univ k))
          (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _))
    have h2 : ∫ x in ball (n + 2) r1, (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x ≤ Ih := setIntegral_mono_set hIh_int (aeAll _ fun _ =>
        mnn (mnn (pow_nonneg (hζ_bd _).1 4) (rpn (Wp_pos _ _).le _))
          (Finset.sum_nonneg fun _ _ => sqnn _)) hr1_sub_unit.eventuallyLE
    exact h1.trans h2
  have he1 : 1 / (2 / m) = m / 2 := by field_simp [hm_pos.ne']
  have he2 : 1 / (2 / (2 - m)) = (2 - m) / 2 := by field_simp [(by linarith : 2 - m ≠ 0)]
  rw [he1, he2] at hhold
  have hT2_m : ∫ x in ball (n + 2) r1, |T2 x| ^ m ≤ Ih ^ (m / 2) * C_W ^ ((2 - m) / 2) := by
    calc
      ∫ x in ball (n + 2) r1, |T2 x| ^ m
        = ∫ x in ball (n + 2) r1, |U x * V x| := by congr 1; ext x; exact hUV_eq x
      _ ≤ (∫ x in ball (n + 2) r1, (ζ x) ^ 4 * (Wh x) ^ (m - 2) * (dQ k h (g k) x) ^ 2) ^ (m / 2) * (∫ x in ball (n + 2) r1, (Wh x) ^ m) ^ ((2 - m) / 2) := hhold
      _ ≤ Ih ^ (m / 2) * C_W ^ ((2 - m) / 2) := by
          have h1 := rple
            (intnn fun x => mnn (mnn (pow_nonneg (hζ_bd x).1 4)
              (rpn (Wp_pos _ _).le _)) (sqnn _))
            hU_le_Ih (by positivity : (0 : ℝ) ≤ m / 2)
          have h2 := rple
            (intnn fun x => rpn (Wp_pos _ _).le m)
            hWh_le (by linarith : (0 : ℝ) ≤ (2 - m) / 2)
          exact mul_le_mul h1 h2
            (rpn (intnn fun x => rpn (Wp_pos _ _).le m) _)
            (rpn hIh_nn _)
  have hrp := rple (intnn fun _ => rpn (abnn _) _) hT2_m (by positivity : 0 ≤ 1 / m)
  rw [mulRp (rpn hIh_nn _) (rpn hCW_nn _), ← rpMul hIh_nn, ← rpMul hCW_nn] at hrp
  have ha1 : (m / 2) * (1 / m) = 1 / 2 := by field_simp [hm_pos.ne']
  have ha2 : ((2 - m) / 2) * (1 / m) = (2 - m) / (2 * m) := by field_simp [hm_pos.ne']
  rwa [ha1, ha2, ← Real.sqrt_eq_rpow] at hrp

private lemma dQWL2Bd {n : ℕ} {m r1 r2 : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr1 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 < 1)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g)
    {ζ : RN (n + 2) → ℝ} (hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_out : ∀ x, x ∉ ball (n + 2) r1 → ζ x = 0)
    (k : Fin (n + 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ≠ 0 → |h| < (r2 - r1) / 2 → IntegrableOn (fun x => (ζ x) ^ 4 * (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) * ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) (unitBall (n + 2)) volume ∧ (∫ x in unitBall (n + 2), (ζ x) ^ 4 *
          (Wp (fun i => g i x) (fun i => g i (x + h • Pi.single k 1))) ^ (m - 2) *
          ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2) ≤ C := by
  have hm_pos : 0 < m := by linarith
  have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
  let d : ℝ := (n : ℝ) + 2
  let r_mid : ℝ := (r1 + r2) / 2
  have hrmid_gt : r1 < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < r2 := by dsimp [r_mid]; linarith
  have hMζ_ex : ∃ Mζ : ℝ, 0 ≤ Mζ ∧ ∀ x : RN (n + 2), eucNorm (fun i => fderiv ℝ ζ x (Pi.single i 1)) ≤ Mζ := by
    have hcont : Continuous (fun x => eucNorm (fun i => fderiv ℝ ζ x (Pi.single i 1))) := eucNorm_continuous.comp (continuous_pi fun i => (cdFd1 hζ_cd i).continuous)
    have hcs : HasCompactSupport (fun x => eucNorm (fun i => fderiv ℝ ζ x (Pi.single i 1))) := by
      refine hcsSub hζ_cs fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnot; apply hx
      have h0 : ∀ i, fderiv ℝ ζ x (Pi.single i 1) = 0 := fun i => by
        by_contra hne; exact hnot (tsFd1Sub ζ i (subTs _ hne))
      unfold eucNorm eucNormSq; simp [h0]
    obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (fun y => eucNorm (fun i => fderiv ℝ ζ y (Pi.single i 1)))
    · have := hM0 x hx; rw [rnn (eN_nn _)] at this
      exact this.trans (le_max_left _ _)
    · have h0 : eucNorm (fun i => fderiv ℝ ζ x (Pi.single i 1)) = 0 := by
        by_contra hne; exact hx (subTs _ hne)
      rw [h0]; exact le_max_right _ _
  obtain ⟨Mζ, hMζ_nn, hMζ_bd⟩ := hMζ_ex
  have hu_conj : MemLp u (ENNReal.ofReal (m / (m - 1))) (volume.restrict (ball (n + 2) r2)) := weakSol_memLp_conj hm1 hm2 (by linarith) hr2 hsol
  let U_norm : ℝ := (∫ x in ball (n + 2) r2, |u x| ^ (m / (m - 1))) ^ ((m - 1) / m)
  have hUnorm_nn : 0 ≤ U_norm := rpn (intnn fun _ => rpn (abnn _) _) _
  obtain ⟨ηo, hηo_cd, hηo_cs, _, hηo_bd, hηo_one, hηo_out⟩ := bCut (n := n + 2) (by linarith : 0 < r_mid) hrmid_lt
  have hηo_u_mem : MemLp (fun x => ηo x * u x) (ENNReal.ofReal m) volume := by
    have hu_m := (memLp_indicator_iff_restrict (uBMeas (n + 2))).mpr hsol.1.1
    have hmeas : AEStronglyMeasurable (fun x => ηo x * u x) volume := by
      have : (fun x => ηo x * u x) = fun x => ηo x * (unitBall (n + 2)).indicator u x := by
        ext x; by_cases hx : x ∈ ball (n + 2) r2
        · rw [indM (by rw [← b1Eq]; exact bMono (by linarith) hr2.le hx)]
        · simp [hηo_out x hx]
      rw [this]; exact hηo_cd.continuous.aestronglyMeasurable.mul hu_m.aestronglyMeasurable
    refine hu_m.mono hmeas (aeAll _ fun x => ?_)
    by_cases hx : x ∈ ball (n + 2) r2
    · rw [indM (by rw [← b1Eq]; exact bMono (by linarith) hr2.le hx), rnabs, rnabs, abs_mul, abOfNn (hηo_bd x).1]
      nlinarith [(hηo_bd x).2, abnn (u x)]
    · rw [hηo_out x hx]; simp
  let dηo_u : RN (n + 2) → ℝ := fun x => fderiv ℝ ηo x (Pi.single k 1) * u x + ηo x * g k x
  have hdηo_u_mem : MemLp dηo_u (ENNReal.ofReal m) volume := by
    have hcd_k := cdFd1 hηo_cd k
    have hcs_k : HasCompactSupport (fun x => fderiv ℝ ηo x (Pi.single k 1)) := hcsSub hηo_cs ((subTs _).trans (tsFd1Sub ηo k))
    obtain ⟨Mo0, hMo0⟩ := hcs_k.exists_bound_of_continuousOn hcd_k.continuous.continuousOn
    let Mo := max Mo0 0
    have hMo_bd : ∀ x, |fderiv ℝ ηo x (Pi.single k 1)| ≤ Mo := fun x => by
      by_cases hx : x ∈ tsupport (fun y => fderiv ℝ ηo y (Pi.single k 1))
      · exact (rnabs _ ▸ hMo0 x hx).trans (le_max_left _ _)
      · have h0 : fderiv ℝ ηo x (Pi.single k 1) = 0 := by by_contra hne; exact hx (subTs _ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    have hts_sub : tsupport ηo ⊆ unitBall (n + 2) := by
      refine (closure_minimal (fun x hx => le_of_lt (show eucNormSq x < r2 ^ 2 from by by_contra hnot; exact hx (hηo_out x hnot)))
        (isClosed_le eSqCd.continuous contC)).trans fun x hx => ?_
      rw [← b1Eq, memB zero_le_one]
      have hle : eucNorm x ≤ r2 := by have := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_sq (by linarith)] at this
      linarith
    have hu_m := (memLp_indicator_iff_restrict (uBMeas (n + 2))).mpr hsol.1.1
    have hgk_m := (memLp_indicator_iff_restrict (uBMeas (n + 2))).mpr (hsol.1.2.1 k)
    have h1 : MemLp (fun x => fderiv ℝ ηo x (Pi.single k 1) * u x) (ENNReal.ofReal m) volume := by
      have hm1' : AEStronglyMeasurable (fun x => fderiv ℝ ηo x (Pi.single k 1) * u x) volume := by
        have : (fun x => fderiv ℝ ηo x (Pi.single k 1) * u x) =
            fun x => fderiv ℝ ηo x (Pi.single k 1) * (unitBall (n + 2)).indicator u x := by
          ext x; by_cases hx : x ∈ unitBall (n + 2)
          · rw [indM hx]
          · have h0 : fderiv ℝ ηo x (Pi.single k 1) = 0 := by
              by_contra hne; exact hx (hts_sub (tsFd1Sub ηo k (subTs _ hne)))
            simp [h0]
        rw [this]; exact hcd_k.continuous.aestronglyMeasurable.mul hu_m.aestronglyMeasurable
      refine (hu_m.const_mul Mo).mono hm1' (aeAll _ fun x => ?_)
      by_cases hx : x ∈ unitBall (n + 2)
      · rw [indM hx, rnabs, rnabs, abs_mul, abs_mul, abOfNn (le_max_right Mo0 0)]
        exact mlmr (hMo_bd x) (abnn _)
      · have h0 : fderiv ℝ ηo x (Pi.single k 1) = 0 := by
          by_contra hne; exact hx (hts_sub (tsFd1Sub ηo k (subTs _ hne)))
        simp [h0]; positivity
    have h2 : MemLp (fun x => ηo x * g k x) (ENNReal.ofReal m) volume := by
      have hm2' : AEStronglyMeasurable (fun x => ηo x * g k x) volume := by
        have : (fun x => ηo x * g k x) = fun x => ηo x * (unitBall (n + 2)).indicator (g k) x := by
          ext x; by_cases hx : x ∈ ball (n + 2) r2
          · rw [indM (by rw [← b1Eq]; exact bMono (by linarith) hr2.le hx)]
          · simp [hηo_out x hx]
        rw [this]; exact hηo_cd.continuous.aestronglyMeasurable.mul hgk_m.aestronglyMeasurable
      refine hgk_m.mono hm2' (aeAll _ fun x => ?_)
      by_cases hx : x ∈ ball (n + 2) r2
      · rw [indM (by rw [← b1Eq]; exact bMono (by linarith) hr2.le hx), rnabs, rnabs, abs_mul, abOfNn (hηo_bd x).1]
        nlinarith [(hηo_bd x).2, abnn (g k x)]
      · rw [hηo_out x hx]; simp
    exact h1.add h2
  have hdηo_u_out : ∀ x, x ∉ ball (n + 2) ((r2 + 1) / 2) → dηo_u x = 0 := fun x hx => by
    have hnot2 : x ∉ ball (n + 2) r2 := fun hm => hx (bMono (by linarith) (by linarith) hm)
    have h0 : ηo x = 0 := hηo_out x hnot2
    have hd0 : fderiv ℝ ηo x (Pi.single k 1) = 0 := by
      have hts_sub : tsupport ηo ⊆ { y : RN (n + 2) | eucNormSq y ≤ r2 ^ 2 } := closure_minimal (fun y hy => le_of_lt (show eucNormSq y < r2 ^ 2 from by by_contra hnot; exact hy (hηo_out y hnot)))
          (isClosed_le eSqCd.continuous contC)
      by_contra hne
      have hle : eucNormSq x ≤ r2 ^ 2 := hts_sub (tsFd1Sub ηo k (subTs _ hne))
      have hlt : r2 ^ 2 < ((r2 + 1) / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      exact hx (lt_of_le_of_lt hle hlt)
    simp [dηo_u, h0, hd0]
  have hηo_u_out : ∀ x, x ∉ ball (n + 2) ((r2 + 1) / 2) → ηo x * u x = 0 := fun x hx => by
    rw [hηo_out x (fun hm => hx (bMono (by linarith) (by linarith) hm)), zero_mul]
  have hηo_u_wd : HasWeakPartialBall (fun x => ηo x * u x) dηo_u k := by
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    exact wpMulSm hηo_cd (hsol.1.1.integrable hm_one) ((hsol.1.2.1 k).integrable hm_one) (hsol.1.2.2 k)
  let C_u : ℝ := (∫ x : RN (n + 2), |dηo_u x| ^ m) ^ (1 / m)
  have hCu_nn : 0 ≤ C_u := rpn (intnn fun _ => rpn (abnn _) _) _
  let C_W : ℝ := (2 * d + 1) ^ (m / 2) * ((volume (unitBall (n + 2))).toReal + 2 * ∑ i : Fin (n + 2), ∫ x in unitBall (n + 2), |g i x| ^ m)
  have hCW_nn : 0 ≤ C_W := by
    dsimp [C_W]
    refine mnn (by positivity) (add_nonneg ENNReal.toReal_nonneg (mnn (by norm_num)
      (Finset.sum_nonneg fun _ _ => intnn fun _ => rpn (abnn _) _)))
  let C_A : ℝ := (32 * Mζ) ^ 2 / (m - 1) ^ 2
  have hCA_nn : 0 ≤ C_A := by positivity
  let C_5 : ℝ := C_A * U_norm * 2 * C_W ^ ((2 - m) / (2 * m))
  let C_6 : ℝ := C_A * U_norm * 2 * (2 * Mζ * C_u)
  have hC5_nn : 0 ≤ C_5 := by positivity
  have hC6_nn : 0 ≤ C_6 := by positivity
  refine ⟨(C_5 + Real.sqrt C_6) ^ 2, sqnn _, fun h hh hh_lt => ?_⟩
  let e : RN (n + 2) := h • Pi.single k (1 : ℝ)
  have he_norm : eucNorm e = |h| := by dsimp [e]; rw [eN_smul, eN_single, mul_one]
  have hr1_h : r1 + |h| < r_mid := by dsimp [r_mid]; linarith
  have hrmid_h : r_mid + |h| < r2 := by dsimp [r_mid]; linarith
  have hr1_2h : r1 + |h| < 1 := by linarith
  have hr1_sub_unit : ball (n + 2) r1 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono hr1.le (by linarith)
  have hr1_sub_rmid : ball (n + 2) r1 ⊆ ball (n + 2) r_mid := bMono hr1.le hrmid_gt.le
  have hrmid_sub_r2 : ball (n + 2) r_mid ⊆ ball (n + 2) r2 := bMono (by linarith) hrmid_lt.le
  have hr2_sub_unit : ball (n + 2) r2 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono (by linarith) hr2.le
  have hshift_in_unit : ∀ x ∈ ball (n + 2) r_mid, x + e ∈ unitBall (n + 2) := fun x hx => by
    rw [← b1Eq, memB zero_le_one]
    have h1 : eucNorm x < r_mid := (memB (by linarith)).mp hx
    calc
      eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
      _ < r_mid + |h| := by rw [he_norm]; linarith
      _ < 1 := by linarith
  let Wh : RN (n + 2) → ℝ := fun x => Wp (fun i => g i x) (fun i => g i (x + e))
  let Dsq : RN (n + 2) → ℝ := fun x => ∑ i : Fin (n + 2), (dQ k h (g i) x) ^ 2
  obtain ⟨hgi_shift_mem, hWh_int, hWh_le, hIh_int_r1, hIh_int⟩ := dQWhBd hm1 hm2 hr1 hr12 hr2 hh hh_lt hsol hζ_cd hζ_bd hζ_out k
  have hWh_m_int : IntegrableOn (fun x => (Wh x) ^ m) (ball (n + 2) r1) volume ∧ ∫ x in ball (n + 2) r1, (Wh x) ^ m ≤ C_W := ⟨hWh_int, hWh_le⟩
  refine ⟨hIh_int, ?_⟩
  let Ih : ℝ := ∫ x in unitBall (n + 2), (ζ x) ^ 4 * (Wh x) ^ (m - 2) * Dsq x
  have hIh_nn : 0 ≤ Ih := intnn fun _ =>
    mnn (mnn (pow_nonneg (hζ_bd _).1 4) (rpn (Wp_pos _ _).le _))
      (Finset.sum_nonneg fun _ _ => sqnn _)
  have hIh_le_CA : Ih ≤ C_A * ∫ x in unitBall (n + 2), (ζ x) ^ 2 * (dQ k h u x) ^ 2 := dQCoerc hm1 hm2 hr1 hr12 hr2 hh hh_lt hMζ_nn hsol hu_conj hζ_cd hζ_bd hζ_out hMζ_bd k hgi_shift_mem hIh_int
  have hq_conj : (m / (m - 1)).HolderConjugate m := (Real.holderConjugate_iff.mpr ⟨hm1, by
    field_simp [show m - 1 ≠ 0 by linarith, hm_pos.ne']; ring⟩).symm
  have hm_Wh_r1 : AEStronglyMeasurable Wh (volume.restrict (ball (n + 2) r1)) := by
    have h1 : AEStronglyMeasurable (fun x => eucNormSq (fun i => g i x)) (volume.restrict (ball (n + 2) r1)) := aesmFsum _ fun i _ =>
        ((hsol.1.2.1 i).aestronglyMeasurable.mono_measure (resMono hr1_sub_unit le_rfl)).pow 2
    have h2 : AEStronglyMeasurable (fun x => eucNormSq (fun i => g i (x + e))) (volume.restrict (ball (n + 2) r1)) := aesmFsum _ fun i _ =>
        ((hgi_shift_mem i).aestronglyMeasurable.mono_measure (resMono hr1_sub_rmid le_rfl)).pow 2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable ((aesmC.add h1).add h2)
  have hu_shift_mem : MemLp (fun x => u (x + e)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r_mid)) := by
    have hu_all : MemLp ((unitBall (n + 2)).indicator u) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr hsol.1.1
    have hu_tr : MemLp (fun x => (unitBall (n + 2)).indicator u (x + e)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hu_all.aestronglyMeasurable.comp_add_right e, (((mlpIff hm_pos).mp hu_all).2).comp_add_right e⟩
    refine (hu_tr.restrict (ball (n + 2) r_mid)).congr_ae ?_
    filter_upwards [ae_restrict_mem (bMeas r_mid)] with x hx
    exact indM (hshift_in_unit x hx) u
  have hdqu_mem_r1 : MemLp (dQ k h u) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) := ((hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl)).sub
      (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))).div_const h
  have hdqg_mem_r1 : ∀ i, MemLp (dQ k h (g i)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) := fun i =>
    ((hgi_shift_mem i).mono_measure (resMono hr1_sub_rmid le_rfl) |>.sub
      ((hsol.1.2.1 i).mono_measure (resMono hr1_sub_unit le_rfl))).div_const h
  have hmul_r1_mem : ∀ {q f : RN (n + 2) → ℝ}, Continuous q → (∀ x, x ∉ ball (n + 2) r1 → q x = 0) → (∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ x, |q x| ≤ Mq) → MemLp f (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r1)) →
      MemLp (fun x => q x * f x) (ENNReal.ofReal m) volume := fun hq_c hq_out ⟨_, hMq_nn, hMq⟩ hf =>
    mulCutMlp hq_c hq_out hMq_nn hMq hf
  have hζ_pow_bd : ∀ (p_nat : ℕ), ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ x, |(ζ x) ^ p_nat| ≤ Mq := fun p_nat =>
    ⟨1, zero_le_one, fun x => by
      rw [abOfNn (pow_nonneg (hζ_bd x).1 _)]
      exact pow_le_one₀ (hζ_bd x).1 (hζ_bd x).2⟩
  have hdζ_bd_i : ∀ i : Fin (n + 2), ∀ x, |fderiv ℝ ζ x (Pi.single i 1)| ≤ Mζ := fun i x =>
    (abs_le_eN (fun j => fderiv ℝ ζ x (Pi.single j 1)) i).trans (hMζ_bd x)
  let w : RN (n + 2) → ℝ := fun x => (ζ x) ^ 2 * dQ k h u x
  let dw : RN (n + 2) → ℝ := fun x => 2 * ζ x * fderiv ℝ ζ x (Pi.single k 1) * dQ k h u x + (ζ x) ^ 2 * dQ k h (g k) x
  have hw_out : ∀ x, x ∉ ball (n + 2) r1 → w x = 0 := fun x hx => by simp [w, hζ_out x hx]
  have hdw_out : ∀ x, x ∉ ball (n + 2) r1 → dw x = 0 := fun x hx => by simp [dw, hζ_out x hx]
  have hw_mem : MemLp w (ENNReal.ofReal m) volume := hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [hζ_out x hx]) (hζ_pow_bd 2) hdqu_mem_r1
  have hdw_mem : MemLp dw (ENNReal.ofReal m) volume := by
    have h1 : MemLp (fun x => (2 * ζ x * fderiv ℝ ζ x (Pi.single k 1)) * dQ k h u x) (ENNReal.ofReal m) volume := hmul_r1_mem ((contC.mul hζ_cd.continuous).mul (cdFd1 hζ_cd k).continuous)
        (fun x hx => by simp [hζ_out x hx])
        ⟨2 * Mζ, by positivity, fun x => by
          rw [abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hζ_bd x).1]
          have := (hζ_bd x).2; have := hdζ_bd_i k x; nlinarith [(hζ_bd x).1, hMζ_nn]⟩
        hdqu_mem_r1
    have h2 : MemLp (fun x => (ζ x) ^ 2 * dQ k h (g k) x) (ENNReal.ofReal m) volume := hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [hζ_out x hx]) (hζ_pow_bd 2) (hdqg_mem_r1 k)
    exact h1.add h2
  have hw_wd : HasWeakPartialBall w dw k := by
    let ζ2 : RN (n + 2) → ℝ := fun x => (ζ x) ^ 2
    have hζ2_cd : ContDiff ℝ (⊤ : ℕ∞) ζ2 := hζ_cd.pow 2
    have hζ2_fd : ∀ x, fderiv ℝ ζ2 x (Pi.single k 1) = 2 * ζ x * fderiv ℝ ζ x (Pi.single k 1) := fun x => by
      have hd := (hζ_cd.differentiable (by simp) x).hasFDerivAt.pow 2
      have hval := congrArg (fun L : RN (n + 2) →L[ℝ] ℝ => L (Pi.single k 1)) hd.fderiv
      simpa [ζ2] using hval
    have : IsFiniteMeasure (volume.restrict (unitBall (n + 2))) := uBFin _
    have hu1 := hsol.1.1.integrable hm_one
    have hgk1 := (hsol.1.2.1 k).integrable hm_one
    have h1 := wpTrCut (r := r1) (h := h) hr1 hr1_2h (k := k) hζ2_cd
      (fun x hx => by simp [ζ2, hζ_out x hx]) hu1 hgk1 (hsol.1.2.2 k)
    have h2 := wpMulSm hζ2_cd hu1 hgk1 (hsol.1.2.2 k)
    intro ψ hψ
    have hbdd_int : ∀ (q f : RN (n + 2) → ℝ), IntegrableOn q (unitBall (n + 2)) volume → Continuous f → HasCompactSupport f → IntegrableOn (fun x => q x * f x) (unitBall (n + 2)) volume := by
      intro q f hq hf_c hf_cs
      obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuousOn hf_c.continuousOn
      refine (hq.norm.const_mul (max M0 0)).mono' (hq.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
        (aeAll _ fun x => ?_)
      rw [norm_mul, mul_comm]; refine mlmr ?_ (nrmNn _)
      by_cases hx : x ∈ tsupport f
      · exact (hM0 x hx).trans (le_max_left _ _)
      · have h0 : f x = 0 := by by_contra hne; exact hx (subTs f hne)
        rw [h0, norm_zero]; exact le_max_right _ _
    have hψ'_cd := cdFd1 hψ.1 k
    have hψ'_cs : HasCompactSupport (fun x => fderiv ℝ ψ x (Pi.single k 1)) := hcsSub hψ.2.1 ((subTs _).trans (tsFd1Sub ψ k))
    have hm_su : IntegrableOn (fun x => ζ2 x * u (x + e)) (unitBall (n + 2)) volume := ((hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [hζ_out x hx]) (hζ_pow_bd 2)
        (hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl))).restrict (unitBall (n + 2))).integrable hm_one
    have hm_u : IntegrableOn (fun x => ζ2 x * u x) (unitBall (n + 2)) volume := ((hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [hζ_out x hx]) (hζ_pow_bd 2)
        (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))).restrict (unitBall (n + 2))).integrable hm_one
    have hm_ds : IntegrableOn (fun x => fderiv ℝ ζ2 x (Pi.single k 1) * u (x + e) + ζ2 x * g k (x + e))
        (unitBall (n + 2)) volume := by
      have ha : MemLp (fun x => fderiv ℝ ζ2 x (Pi.single k 1) * u (x + e)) (ENNReal.ofReal m) volume := hmul_r1_mem (cdFd1 hζ2_cd k).continuous (fun x hx => by simp [hζ2_fd x, hζ_out x hx])
          ⟨2 * Mζ, by positivity, fun x => by
            rw [hζ2_fd x, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hζ_bd x).1]
            have := (hζ_bd x).2; have := hdζ_bd_i k x; nlinarith [(hζ_bd x).1, hMζ_nn]⟩
          (hu_shift_mem.mono_measure (resMono hr1_sub_rmid le_rfl))
      have hb : MemLp (fun x => ζ2 x * g k (x + e)) (ENNReal.ofReal m) volume := hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [ζ2, hζ_out x hx]) (hζ_pow_bd 2)
          ((hgi_shift_mem k).mono_measure (resMono hr1_sub_rmid le_rfl))
      exact ((ha.add hb).restrict (unitBall (n + 2))).integrable hm_one
    have hm_d : IntegrableOn (fun x => fderiv ℝ ζ2 x (Pi.single k 1) * u x + ζ2 x * g k x)
        (unitBall (n + 2)) volume := by
      have ha : MemLp (fun x => fderiv ℝ ζ2 x (Pi.single k 1) * u x) (ENNReal.ofReal m) volume := hmul_r1_mem (cdFd1 hζ2_cd k).continuous (fun x hx => by simp [hζ2_fd x, hζ_out x hx])
          ⟨2 * Mζ, by positivity, fun x => by
            rw [hζ2_fd x, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hζ_bd x).1]
            have := (hζ_bd x).2; have := hdζ_bd_i k x; nlinarith [(hζ_bd x).1, hMζ_nn]⟩
          (hsol.1.1.mono_measure (resMono hr1_sub_unit le_rfl))
      have hb : MemLp (fun x => ζ2 x * g k x) (ENNReal.ofReal m) volume := hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [ζ2, hζ_out x hx]) (hζ_pow_bd 2)
          ((hsol.1.2.1 k).mono_measure (resMono hr1_sub_unit le_rfl))
      exact ((ha.add hb).restrict (unitBall (n + 2))).integrable hm_one
    have hL_rew : (fun x => dw x * ψ x) =
        fun x => ((fderiv ℝ ζ2 x (Pi.single k 1) * u (x + e) + ζ2 x * g k (x + e)) * ψ x -
          (fderiv ℝ ζ2 x (Pi.single k 1) * u x + ζ2 x * g k x) * ψ x) / h := by
      ext x; dsimp [dw, dQ, ζ2, e]; rw [hζ2_fd x]; ring
    have hR_rew : (fun x => w x * fderiv ℝ ψ x (Pi.single k 1)) =
        fun x => (ζ2 x * u (x + e) * fderiv ℝ ψ x (Pi.single k 1) -
          ζ2 x * u x * fderiv ℝ ψ x (Pi.single k 1)) / h := by
      ext x; dsimp [w, dQ, ζ2, e]; ring
    rw [hL_rew, integral_div, intSub (hbdd_int _ ψ hm_ds hψ.1.continuous hψ.2.1) (hbdd_int _ ψ hm_d hψ.1.continuous hψ.2.1), h1 ψ hψ, h2 ψ hψ, hR_rew, integral_div, intSub (hbdd_int _ _ hm_su hψ'_cd.continuous hψ'_cs) (hbdd_int _ _ hm_u hψ'_cd.continuous hψ'_cs)]
    ring
  have hdqu2_bd : ∫ x in unitBall (n + 2), (ζ x) ^ 2 * (dQ k h u x) ^ 2 ≤ U_norm * (∫ x : RN (n + 2), |dw x| ^ m) ^ (1 / m) := by
    have hrew : (fun x => (ζ x) ^ 2 * (dQ k h u x) ^ 2) = fun x => dQ k h u x * w x := by
      ext x; dsimp [w]; ring
    rw [hrew]
    have hu_s_conj_r1 : MemLp (fun x => u (x + e)) (ENNReal.ofReal (m / (m - 1))) (volume.restrict (ball (n + 2) r1)) := by
      have hu_all : MemLp ((ball (n + 2) r2).indicator u) (ENNReal.ofReal (m / (m - 1))) volume := (memLp_indicator_iff_restrict (bMeas r2)).mpr hu_conj
      have hu_tr : MemLp (fun x => (ball (n + 2) r2).indicator u (x + e)) (ENNReal.ofReal (m / (m - 1))) volume := (mlpIff (by positivity)).mpr ⟨hu_all.aestronglyMeasurable.comp_add_right e, (((mlpIff (by positivity)).mp hu_all).2).comp_add_right e⟩
      refine (hu_tr.restrict (ball (n + 2) r1)).congr_ae ?_
      filter_upwards [ae_restrict_mem (bMeas r1)] with x hx
      have hx_r2 : x + e ∈ ball (n + 2) r2 := by
        rw [memB (by linarith)]
        have hlt : eucNorm x < r1 := (memB hr1.le).mp hx
        calc
          eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
          _ < r1 + |h| := by rw [he_norm]; linarith
          _ < r2 := by linarith
      exact indM hx_r2 u
    have hi1_w : IntegrableOn (fun x => u (x + e) * w x) (unitBall (n + 2)) volume := by
      have h1 := (intHolder hq_conj hu_s_conj_r1.aestronglyMeasurable
        (hw_mem.aestronglyMeasurable.restrict) (((mlpIff (by positivity)).mp hu_s_conj_r1).2)
        (((mlpIff hm_pos).mp hw_mem).2.integrableOn)).1
      have heq : (fun x => u (x + e) * w x) = (ball (n + 2) r1).indicator (fun x => u (x + e) * w x) := by
        ext x; by_cases hx : x ∈ ball (n + 2) r1
        · rw [indM hx]
        · rw [indNM hx, hw_out x hx, mul_zero]
      rw [heq]; exact (h1.integrable_indicator (bMeas r1)).integrableOn
    have hi2_w : IntegrableOn (fun x => u x * w x) (unitBall (n + 2)) volume := by
      have hu_r1 := hu_conj.mono_measure (resMono (hr1_sub_rmid.trans hrmid_sub_r2) le_rfl)
      have h1 := (intHolder hq_conj hu_r1.aestronglyMeasurable
        (hw_mem.aestronglyMeasurable.restrict) (((mlpIff (by positivity)).mp hu_r1).2)
        (((mlpIff hm_pos).mp hw_mem).2.integrableOn)).1
      have heq : (fun x => u x * w x) = (ball (n + 2) r1).indicator (fun x => u x * w x) := by
        ext x; by_cases hx : x ∈ ball (n + 2) r1
        · rw [indM hx]
        · rw [indNM hx, hw_out x hx, mul_zero]
      rw [heq]; exact (h1.integrable_indicator (bMeas r1)).integrableOn
    rw [← intDIbp hr1 hr1_2h k hw_out hi1_w hi2_w]
    have hdw_out_r2 : ∀ x, x ∉ ball (n + 2) r2 → dQ k (-h) w x = 0 := fun x hx => by
      have h1 : x ∉ ball (n + 2) r1 := fun hm => hx ((hr1_sub_rmid.trans hrmid_sub_r2) hm)
      have h2 : x + (-h) • Pi.single k 1 ∉ ball (n + 2) r1 := fun hm => hx (by
        rw [memB (by linarith)]
        have hlt : eucNorm (x + (-h) • Pi.single k 1) < r1 := (memB hr1.le).mp hm
        have he' : eucNorm ((-h) • Pi.single k (1 : ℝ)) = |h| := by
          rw [eN_smul, abs_neg, eN_single, mul_one]
        have hxeq : x = (x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1 := by abel
        calc
          eucNorm x = eucNorm ((x + (-h) • Pi.single k 1) - (-h) • Pi.single k 1) := by rw [← hxeq]
          _ ≤ eucNorm (x + (-h) • Pi.single k 1) + eucNorm ((-h) • Pi.single k 1) := eN_sub _ _
          _ < r1 + |h| := by rw [he']; linarith
          _ < r2 := by linarith)
      dsimp only [dQ]
      rw [hw_out _ h1, hw_out _ h2]; simp
    have hrestrict : (∫ x in unitBall (n + 2), u x * (- dQ k (-h) w x)) =
        ∫ x in ball (n + 2) r2, u x * (- dQ k (-h) w x) := by
      rw [← intInd (uBMeas _), ← intInd (bMeas r2)]
      congr 1; ext x; by_cases hx : x ∈ ball (n + 2) r2
      · rw [indM hx, indM (hr2_sub_unit hx)]
      · rw [indNM hx]
        by_cases hx1 : x ∈ unitBall (n + 2)
        · rw [indM hx1, hdw_out_r2 x hx]; simp
        · rw [indNM hx1]
    rw [hrestrict]
    have hdqw_mem : MemLp (fun x => - dQ k (-h) w x) (ENNReal.ofReal m) volume := by
      have ht : MemLp (fun x => w (x + (-h) • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hw_mem.aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp hw_mem).2).comp_add_right _⟩
      exact ((ht.sub hw_mem).div_const (-h)).neg
    have hhold := intHolder hq_conj hu_conj.aestronglyMeasurable
      hdqw_mem.aestronglyMeasurable.restrict (((mlpIff (by positivity)).mp hu_conj).2)
      (((mlpIff hm_pos).mp hdqw_mem).2.integrableOn)
    have hexp_inv : 1 / (m / (m - 1)) = (m - 1) / m := by field_simp [hm_pos.ne', show m - 1 ≠ 0 by linarith]
    have h1 : (∫ x in ball (n + 2) r2, u x * (- dQ k (-h) w x)) ≤ ∫ x in ball (n + 2) r2, |u x * (- dQ k (-h) w x)| := (le_abs_self _).trans (by
        simpa [rnabs] using norm_integral_le_integral_norm (fun x => u x * (- dQ k (-h) w x)))
    have h2 : (∫ x in ball (n + 2) r2, |- dQ k (-h) w x| ^ m) ≤ ∫ x : RN (n + 2), |dw x| ^ m := by
      have hneg_abs : (fun x => |- dQ k (-h) w x| ^ m) = fun x => |dQ k (-h) w x| ^ m := by
        ext x; rw [abs_neg]
      rw [hneg_abs]
      have hle_all : ∫ x in ball (n + 2) r2, |dQ k (-h) w x| ^ m ≤ ∫ x : RN (n + 2), |dQ k (-h) w x| ^ m := setIntegral_le_integral ((((mlpIff hm_pos).mp hdqw_mem).2).congr
          (aeAll _ fun x => by dsimp only; rw [abs_neg]))
          (aeAll _ fun _ => rpn (abnn _) _)
      exact hle_all.trans (dQLpLe hm1.le hr1 (by linarith) (neg_ne_zero.mpr hh) k hw_mem hdw_mem hw_out hdw_out hw_wd)
    calc
      ∫ x in ball (n + 2) r2, u x * (- dQ k (-h) w x)
        ≤ ∫ x in ball (n + 2) r2, |u x * (- dQ k (-h) w x)| := h1
      _ ≤ U_norm * (∫ x in ball (n + 2) r2, |- dQ k (-h) w x| ^ m) ^ (1 / m) := by
          have := hhold.2; rwa [hexp_inv] at this
      _ ≤ U_norm * (∫ x : RN (n + 2), |dw x| ^ m) ^ (1 / m) := mlml (rple (intnn fun _ => rpn (abnn _) _) h2 (by positivity)) hUnorm_nn
  have hdw_norm_bd : (∫ x : RN (n + 2), |dw x| ^ m) ^ (1 / m) ≤ 2 * (2 * Mζ * C_u + Real.sqrt Ih * C_W ^ ((2 - m) / (2 * m))) := by
    let T1 : RN (n + 2) → ℝ := fun x => 2 * ζ x * fderiv ℝ ζ x (Pi.single k 1) * dQ k h u x
    let T2 : RN (n + 2) → ℝ := fun x => (ζ x) ^ 2 * dQ k h (g k) x
    have hT1_mem : MemLp T1 (ENNReal.ofReal m) volume := hmul_r1_mem ((contC.mul hζ_cd.continuous).mul (cdFd1 hζ_cd k).continuous)
        (fun x hx => by simp [hζ_out x hx])
        ⟨2 * Mζ, by positivity, fun x => by
          rw [abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hζ_bd x).1]
          have := (hζ_bd x).2; have := hdζ_bd_i k x; nlinarith [(hζ_bd x).1, hMζ_nn]⟩
        hdqu_mem_r1
    have hT2_mem : MemLp T2 (ENNReal.ofReal m) volume := hmul_r1_mem (hζ_cd.continuous.pow 2) (fun x hx => by simp [hζ_out x hx]) (hζ_pow_bd 2) (hdqg_mem_r1 k)
    have hT1_int : Integrable (fun x => |T1 x| ^ m) volume := ((mlpIff hm_pos).mp hT1_mem).2
    have hT2_int : Integrable (fun x => |T2 x| ^ m) volume := ((mlpIff hm_pos).mp hT2_mem).2
    have hdw_int : Integrable (fun x => |dw x| ^ m) volume := ((mlpIff hm_pos).mp hdw_mem).2
    have hsplit : (∫ x : RN (n + 2), |dw x| ^ m) ^ (1 / m) ≤ 2 * ((∫ x : RN (n + 2), |T1 x| ^ m) ^ (1 / m) + (∫ x : RN (n + 2), |T2 x| ^ m) ^ (1 / m)) := by
      have hpt : ∀ x, |dw x| ^ m ≤ 2 ^ m * (|T1 x| ^ m + |T2 x| ^ m) := fun x =>
        absAddRpow hm_pos
      have hsum_int : Integrable (fun x : RN (n + 2) => 2 ^ m * (|T1 x| ^ m + |T2 x| ^ m)) volume := (hT1_int.add hT2_int).const_mul (2 ^ m)
      have hle := intMono hdw_int hsum_int hpt
      rw [intCMul, intAdd hT1_int hT2_int] at hle
      have hA_nn : 0 ≤ ∫ x : RN (n + 2), |T1 x| ^ m := intnn fun _ => rpn (abnn _) _
      have hB_nn : 0 ≤ ∫ x : RN (n + 2), |T2 x| ^ m := intnn fun _ => rpn (abnn _) _
      have hrp := rple (intnn fun _ => rpn (abnn _) _) hle (by positivity : 0 ≤ 1 / m)
      rw [mulRp (by positivity) (add_nonneg hA_nn hB_nn), ← rpMul (by norm_num), mul_one_div_cancel hm_pos.ne', rp1] at hrp
      have hsub : ((∫ x : RN (n + 2), |T1 x| ^ m) + ∫ x : RN (n + 2), |T2 x| ^ m) ^ (1 / m) ≤ (∫ x : RN (n + 2), |T1 x| ^ m) ^ (1 / m) + (∫ x : RN (n + 2), |T2 x| ^ m) ^ (1 / m) := rpowAddLe hm1.le hA_nn hB_nn
      exact hrp.trans (mlml hsub (by norm_num))
    have hT1_bd : (∫ x : RN (n + 2), |T1 x| ^ m) ^ (1 / m) ≤ 2 * Mζ * C_u := by
      have hdq_o_int : Integrable (fun x : RN (n + 2) => |dQ k h (fun y => ηo y * u y) x| ^ m) volume := by
        have ht : MemLp (fun x => ηo (x + e) * u (x + e)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨hηo_u_mem.aestronglyMeasurable.comp_add_right e, (((mlpIff hm_pos).mp hηo_u_mem).2).comp_add_right e⟩
        exact ((mlpIff hm_pos).mp ((ht.sub hηo_u_mem).div_const h)).2
      have hpt1 : ∀ x : RN (n + 2), |T1 x| ^ m ≤ (2 * Mζ) ^ m * |dQ k h (fun y => ηo y * u y) x| ^ m := by
        intro x
        by_cases hx : x ∈ ball (n + 2) r1
        · have hx_mid : x ∈ ball (n + 2) r_mid := hr1_sub_rmid hx
          have hxe_mid : x + e ∈ ball (n + 2) r_mid := by
            rw [memB (by linarith only [hr1, hrmid_gt])]
            have hlt : eucNorm x < r1 := (memB hr1.le).mp hx
            calc
              eucNorm (x + e) ≤ eucNorm x + eucNorm e := eN_add _ _
              _ < r1 + |h| := by rw [he_norm]; linarith only [hlt]
              _ < r_mid := hr1_h
          have hdq_eq : dQ k h (fun y => ηo y * u y) x = dQ k h u x := by
            dsimp [dQ]; rw [hηo_one _ hxe_mid, hηo_one _ hx_mid, one_mul, one_mul]
          rw [hdq_eq]; dsimp [T1]
          rw [abs_mul, abs_mul, abs_mul, abOfNn (by norm_num : (0 : ℝ) ≤ 2), abOfNn (hζ_bd x).1]
          have hA1 : 2 * ζ x * |fderiv ℝ ζ x (Pi.single k 1)| ≤ 2 * Mζ := by
            have hζ1 := (hζ_bd x).2
            have hdζ := hdζ_bd_i k x
            nlinarith only [(hζ_bd x).1, hζ1, hdζ, hMζ_nn]
          have h1 : 2 * ζ x * |fderiv ℝ ζ x (Pi.single k 1)| * |dQ k h u x| ≤ (2 * Mζ) * |dQ k h u x| := mlmr hA1 (abnn _)
          have hnn1 : 0 ≤ 2 * ζ x * |fderiv ℝ ζ x (Pi.single k 1)| * |dQ k h u x| := mnn (mnn (mnn (by norm_num) (hζ_bd x).1) (abnn _)) (abnn _)
          calc
            (2 * ζ x * |fderiv ℝ ζ x (Pi.single k 1)| * |dQ k h u x|) ^ m
              ≤ ((2 * Mζ) * |dQ k h u x|) ^ m := rple hnn1 h1 hm_pos.le
            _ = (2 * Mζ) ^ m * |dQ k h u x| ^ m := mulRp (mnn (by norm_num) hMζ_nn) (abnn _)
        · have h0 : T1 x = 0 := by simp [T1, hζ_out x hx]
          rw [h0, abs_zero, rp0 hm_pos.ne']; positivity
      have hint1 := intMono hT1_int (hdq_o_int.const_mul _) hpt1
      rw [intCMul] at hint1
      have hdq_le := dQLpLe hm1.le (by linarith only [hr1, hr12, hr2] : 0 < (r2 + 1) / 2)
        (by linarith only [hr2]) hh k hηo_u_mem hdηo_u_mem hηo_u_out hdηo_u_out hηo_u_wd
      have htot : ∫ x : RN (n + 2), |T1 x| ^ m ≤ (2 * Mζ) ^ m * ∫ x : RN (n + 2), |dηo_u x| ^ m := hint1.trans (mlml hdq_le (by positivity))
      have hrp := rple (intnn fun _ => rpn (abnn _) _) htot (by positivity : 0 ≤ 1 / m)
      rw [mulRp (by positivity) (intnn fun _ => rpn (abnn _) _), ← rpMul (by positivity), mul_one_div_cancel hm_pos.ne', rp1] at hrp
      exact hrp
    have hT2_bd : (∫ x : RN (n + 2), |T2 x| ^ m) ^ (1 / m) ≤ Real.sqrt Ih * C_W ^ ((2 - m) / (2 * m)) := dQT2Bd hm1 hm2 hr1 hr12 hr2 hCW_nn hζ_cd hζ_bd hζ_out k hm_Wh_r1 (hdqg_mem_r1 k)
        hWh_int hWh_le hIh_int_r1 hIh_int
    exact hsplit.trans (mlml (add_le_add hT1_bd hT2_bd) (by norm_num))
  have hquad : Ih ≤ C_5 * Real.sqrt Ih + C_6 := by
    have h1 : Ih ≤ C_A * (U_norm * (2 * (2 * Mζ * C_u + Real.sqrt Ih * C_W ^ ((2 - m) / (2 * m))))) := hIh_le_CA.trans (mlml
        (hdqu2_bd.trans (mlml hdw_norm_bd hUnorm_nn)) hCA_nn)
    have heq : C_A * (U_norm * (2 * (2 * Mζ * C_u + Real.sqrt Ih * C_W ^ ((2 - m) / (2 * m))))) =
        C_5 * Real.sqrt Ih + C_6 := by dsimp [C_5, C_6]; ring
    exact h1.trans_eq heq
  have hsqrt_le : Real.sqrt Ih ≤ C_5 + Real.sqrt C_6 := by
    by_contra hgt; push Not at hgt
    have hsq : Ih = Real.sqrt Ih * Real.sqrt Ih := (Real.mul_self_sqrt hIh_nn).symm
    have hsq6 : C_6 = Real.sqrt C_6 * Real.sqrt C_6 := (Real.mul_self_sqrt hC6_nn).symm
    nlinarith only [hquad, hgt, hsq, hsq6, hC5_nn, Real.sqrt_nonneg Ih, Real.sqrt_nonneg C_6]
  have hpow := sq_le_sq' (by linarith only [hC5_nn, Real.sqrt_nonneg Ih, Real.sqrt_nonneg C_6]) hsqrt_le
  rwa [Real.sq_sqrt hIh_nn] at hpow


/-! ### Section 5: Hilbert Weak Compactness, Generalized DCT, Local & Global Weak Hessian -/

private lemma hilbWkCpt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ℕ → H} {B : ℝ} (hB : 0 ≤ B) (hv_bd : ∀ k, ‖v k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧ ∀ z : H, Tendsto (fun k => @inner ℝ H _ (v (φ k)) z) atTop (𝓝 (@inner ℝ H _ w z)) := by
  let D : ℕ → H := v
  have hsub : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (z : H), ∃ (σ : ℕ → ℕ) (c : ℝ), StrictMono σ ∧ Tendsto (fun k => @inner ℝ H _ (v (s (σ k))) z) atTop (𝓝 c) := by
    intro s _ z
    have hmem : ∀ k : ℕ, @inner ℝ H _ (v (s k)) z ∈ Set.Icc (-(B * ‖z‖)) (B * ‖z‖) := fun k => by
      have h1 : |@inner ℝ H _ (v (s k)) z| ≤ B * ‖z‖ := (abs_real_inner_le_norm (v (s k)) z).trans (mlmr (hv_bd (s k)) (nrmNn z))
      exact abs_le.mp h1
    obtain ⟨c, _, σ, hσ_mono, hσ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨σ, c, hσ_mono, hσ_lim⟩
  let step : ℕ → { s : ℕ → ℕ // StrictMono s } → { s : ℕ → ℕ // StrictMono s } := fun m s =>
    let σ := Classical.choose (hsub s.1 s.2 (D m))
    ⟨s.1 ∘ σ, s.2.comp (Classical.choose_spec (Classical.choose_spec (hsub s.1 s.2 (D m)))).1⟩
  let ψ : ℕ → { s : ℕ → ℕ // StrictMono s } := fun m => Nat.rec ⟨id, strictMono_id⟩ step m
  have hψ_conv : ∀ m : ℕ, ∃ c : ℝ, Tendsto (fun k => @inner ℝ H _ (v ((ψ (m + 1)).1 k)) (D m)) atTop (𝓝 c) := fun m => by
    let h := Classical.choose_spec (hsub (ψ m).1 (ψ m).2 (D m))
    exact ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hψ_tail : ∀ (a r k : ℕ), ∃ l : ℕ, k ≤ l ∧ (ψ (a + r)).1 k = (ψ a).1 l := by
    intro a r
    induction r with
    | zero => intro k; exact ⟨k, le_rfl, rfl⟩
    | succ r ih =>
      intro k
      let σ := Classical.choose (hsub (ψ (a + r)).1 (ψ (a + r)).2 (D (a + r)))
      have hσ_mono : StrictMono σ := (Classical.choose_spec (Classical.choose_spec (hsub (ψ (a + r)).1 (ψ (a + r)).2 (D (a + r))))).1
      have hstep_eq : (ψ (a + (r + 1))).1 k = (ψ (a + r)).1 (σ k) := rfl
      obtain ⟨l, hl_ge, hl_eq⟩ := ih (σ k)
      exact ⟨l, le_trans (hσ_mono.id_le k) hl_ge, hstep_eq.trans hl_eq⟩
  let φ : ℕ → ℕ := fun k => (ψ k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    dsimp [φ]
    let σ := Classical.choose (hsub (ψ k).1 (ψ k).2 (D k))
    have hσ_mono : StrictMono σ := (Classical.choose_spec (Classical.choose_spec (hsub (ψ k).1 (ψ k).2 (D k)))).1
    change (ψ k).1 k < (ψ k).1 (σ (k + 1))
    exact (ψ k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ_mono.id_le (k + 1)))
  have hconv_D : ∀ m : ℕ, ∃ c : ℝ, Tendsto (fun k => @inner ℝ H _ (v (φ k)) (D m)) atTop (𝓝 c) := by
    intro m
    obtain ⟨c, hc⟩ := hψ_conv m
    refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc ε hε
    refine ⟨max N (m + 1), fun k hk => ?_⟩
    have hm_le : m + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hN_le : N ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm_le
    obtain ⟨l, hl_ge, hl_eq⟩ := hψ_tail (m + 1) r (m + 1 + r)
    have hφk : φ (m + 1 + r) = (ψ (m + 1)).1 l := hl_eq
    rw [hφk]
    exact hN l (le_trans hN_le hl_ge)
  let S0 : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hconv_span : ∀ y ∈ S0, ∃ c : ℝ, Tendsto (fun k => @inner ℝ H _ (v (φ k)) y) atTop (𝓝 c) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, rfl⟩; exact hconv_D m
    · exact ⟨0, by simp [inner_zero_right]⟩
    · rintro x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩
      exact ⟨cx + cy, by simpa [inner_add_right] using hx.add hy⟩
    · rintro a x _ ⟨cx, hx⟩
      exact ⟨a * cx, by simpa [inner_smul_right] using hx.const_mul a⟩
  let S : Submodule ℝ H := S0.topologicalClosure
  have hconv_S : ∀ z ∈ S, ∃ c : ℝ, Tendsto (fun k => @inner ℝ H _ (v (φ k)) z) atTop (𝓝 c) := by
    intro z hz
    have hcauchy : CauchySeq (fun k => @inner ℝ H _ (v (φ k)) z) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hB1 : 0 < B + 1 := by linarith
      have hrad : 0 < ε / (3 * (B + 1)) := div_pos hε (mul_pos (by norm_num) hB1)
      obtain ⟨y, hy_S0, hy_dist⟩ := Metric.mem_closure_iff.mp hz (ε / (3 * (B + 1))) hrad
      have hm : ‖z - y‖ < ε / (3 * (B + 1)) := by simpa [dist_eq_norm] using hy_dist
      obtain ⟨c, hc⟩ := hconv_span y hy_S0
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by linarith)
      refine ⟨N, fun j hj k hk => ?_⟩
      rw [Real.dist_eq]
      have hsplit : @inner ℝ H _ (v (φ j)) z - @inner ℝ H _ (v (φ k)) z =
          @inner ℝ H _ (v (φ j)) (z - y) +
          (@inner ℝ H _ (v (φ j)) y - @inner ℝ H _ (v (φ k)) y) +
          @inner ℝ H _ (v (φ k)) (y - z) := by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [hsplit]
      have h1 : |@inner ℝ H _ (v (φ j)) (z - y)| < ε / 3 := by
        have hle := (abs_real_inner_le_norm (v (φ j)) (z - y)).trans
          (mlmr (hv_bd (φ j)) (nrmNn _))
        have hlt : B * ‖z - y‖ < (B + 1) * (ε / (3 * (B + 1))) := by
          have h0 : B * ‖z - y‖ ≤ (B + 1) * ‖z - y‖ := by nlinarith [nrmNn (z - y)]
          exact lt_of_le_of_lt h0 (mul_lt_mul_of_pos_left hm hB1)
        have hsimp : (B + 1) * (ε / (3 * (B + 1))) = ε / 3 := by field_simp [hB1.ne']
        linarith
      have h2 : |@inner ℝ H _ (v (φ k)) (y - z)| < ε / 3 := by
        have hle := (abs_real_inner_le_norm (v (φ k)) (y - z)).trans
          (mlmr (hv_bd (φ k)) (nrmNn _))
        rw [norm_sub_rev] at hle
        have hlt : B * ‖z - y‖ < (B + 1) * (ε / (3 * (B + 1))) := by
          have h0 : B * ‖z - y‖ ≤ (B + 1) * ‖z - y‖ := by nlinarith [nrmNn (z - y)]
          exact lt_of_le_of_lt h0 (mul_lt_mul_of_pos_left hm hB1)
        have hsimp : (B + 1) * (ε / (3 * (B + 1))) = ε / 3 := by field_simp [hB1.ne']
        linarith
      have h3 : |@inner ℝ H _ (v (φ j)) y - @inner ℝ H _ (v (φ k)) y| < ε / 3 := by
        simpa [Real.dist_eq] using hN j hj k hk
      have htri := abs_add_le (@inner ℝ H _ (v (φ j)) (z - y) + (@inner ℝ H _ (v (φ j)) y - @inner ℝ H _ (v (φ k)) y)) (@inner ℝ H _ (v (φ k)) (y - z))
      have htri2 := abs_add_le (@inner ℝ H _ (v (φ j)) (z - y))
        (@inner ℝ H _ (v (φ j)) y - @inner ℝ H _ (v (φ k)) y)
      linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  have : CompleteSpace S := (S0.isClosed_topologicalClosure).completeSpace_coe
  have hconv_all : ∀ z : H, ∃ c : ℝ, Tendsto (fun k => @inner ℝ H _ (v (φ k)) z) atTop (𝓝 c) := by
    intro z
    obtain ⟨y, hy, w_orth, hw_orth, rfl⟩ := S.exists_add_mem_mem_orthogonal z
    obtain ⟨c, hc⟩ := hconv_S y hy
    refine ⟨c, hc.congr fun k => ?_⟩
    have hvk_S : v (φ k) ∈ S := S0.le_topologicalClosure (Submodule.subset_span ⟨φ k, rfl⟩)
    have h0 : @inner ℝ H _ (v (φ k)) w_orth = 0 := Submodule.inner_right_of_mem_orthogonal hvk_S hw_orth
    rw [inner_add_right, h0, add_zero]
  choose L hL using hconv_all
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun x y => by
        have h1 : Tendsto (fun k => @inner ℝ H _ (v (φ k)) (x + y)) atTop (𝓝 (L x + L y)) := by
          simpa [inner_add_right] using (hL x).add (hL y)
        exact tendsto_nhds_unique (hL (x + y)) h1
      map_smul' := fun r x => by
        have h1 : Tendsto (fun k => @inner ℝ H _ (v (φ k)) (r • x)) atTop (𝓝 (r * L x)) := by
          simpa [inner_smul_right] using (hL x).const_mul r
        exact tendsto_nhds_unique (hL (r • x)) h1 }
  let Lclm : H →L[ℝ] ℝ := Llin.mkContinuous B fun z => by
    rw [rnabs]
    have habs : Tendsto (fun k => |@inner ℝ H _ (v (φ k)) z|) atTop (𝓝 |L z|) := continuous_abs.continuousAt.tendsto.comp (hL z)
    exact le_of_tendsto' habs fun k =>
      (abs_real_inner_le_norm (v (φ k)) z).trans (mlmr (hv_bd (φ k)) (nrmNn z))
  let w : H := (InnerProductSpace.toDual ℝ H).symm Lclm
  refine ⟨φ, w, hφ_mono, fun z => ?_⟩
  have hwz : @inner ℝ H _ w z = L z := by
    change (InnerProductSpace.toDual ℝ H w) z = L z
    simp [w, Lclm, Llin]
  rw [hwz]
  exact hL z

private lemma genDctL2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℕ → α → ℝ} {q0 : α → ℝ} {G : ℕ → α → ℝ} {G0 : α → ℝ}
    (hq_m : ∀ j, AEStronglyMeasurable (q j) μ) (hq0_m : AEStronglyMeasurable q0 μ)
    (hG_int : ∀ j, Integrable (G j) μ) (hG0_int : Integrable G0 μ)
    (_hG_nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ G j x) (hG0_nn : ∀ᵐ x ∂μ, 0 ≤ G0 x)
    (hq_dom : ∀ j, ∀ᵐ x ∂μ, (q j x) ^ 2 ≤ G j x)
    (hq_ae : ∀ᵐ x ∂μ, Tendsto (fun j => q j x) atTop (𝓝 (q0 x)))
    (hG_ae : ∀ᵐ x ∂μ, Tendsto (fun j => G j x) atTop (𝓝 (G0 x)))
    (hG_lim : Tendsto (fun j => ∫ x, G j x ∂μ) atTop (𝓝 (∫ x, G0 x ∂μ))) :
    Integrable (fun x => (q0 x) ^ 2) μ ∧
    Tendsto (fun j => ∫ x, (q j x - q0 x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hq0_dom : ∀ᵐ x ∂μ, (q0 x) ^ 2 ≤ G0 x := by
    filter_upwards [ae_all_iff.mpr hq_dom, hq_ae, hG_ae] with x hdom hq hG
    exact le_of_tendsto_of_tendsto' (hq.pow 2) hG hdom
  have hq0_int : Integrable (fun x => (q0 x) ^ 2) μ := hG0_int.mono' (hq0_m.pow 2) (hq0_dom.mono fun x hx => by
      rw [rnn (sqnn _)]; exact hx)
  refine ⟨hq0_int, ?_⟩
  have hdiff_int : ∀ j, Integrable (fun x => (q j x - q0 x) ^ 2) μ := fun j => by
    refine ((hG_int j).add hG0_int |>.const_mul 2).mono' (((hq_m j).sub hq0_m).pow 2) ?_
    filter_upwards [hq_dom j, hq0_dom] with x h1 h2
    rw [rnn (sqnn _)]
    dsimp only [Pi.add_apply]
    nlinarith [sqnn (q j x + q0 x)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ N : ℕ, ∃ j ≥ N, ε ≤ ∫ x, (q j x - q0 x) ^ 2 ∂μ := fun N => by
    obtain ⟨j, hj, hge⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abOfNn (intnn fun _ => sqnn _)] at hge
    exact ⟨j, hj, hge⟩
  choose nxt hnxt_ge hnxt_bd using hex
  let ψ : ℕ → ℕ := Nat.rec (nxt 0) (fun _ prev => nxt (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (hnxt_ge (ψ k + 1))
  have hψ_bd : ∀ k, ε ≤ ∫ x, (q (ψ k) x - q0 x) ^ 2 ∂μ := fun k => by
    cases k with
    | zero => exact hnxt_bd 0
    | succ k => exact hnxt_bd (ψ k + 1)
  let f : ℕ → α → ℝ := fun k x => 2 * (G (ψ k) x + G0 x) - (q (ψ k) x - q0 x) ^ 2
  have hf_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ f k x := fun k => by
    filter_upwards [hq_dom (ψ k), hq0_dom] with x h1 h2
    dsimp [f]; nlinarith [sqnn (q (ψ k) x + q0 x)]
  have hf_int : ∀ k, Integrable (f k) μ := fun k =>
    (((hG_int (ψ k)).add hG0_int).const_mul 2).sub (hdiff_int (ψ k))
  have hf_ae : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (4 * G0 x)) := by
    filter_upwards [hq_ae, hG_ae] with x hq hG
    have h1 : Tendsto (fun k => 2 * (G (ψ k) x + G0 x)) atTop (𝓝 (2 * (G0 x + G0 x))) := ((hG.comp hψ_mono.tendsto_atTop).add tConst).const_mul 2
    have h2 : Tendsto (fun k => (q (ψ k) x - q0 x) ^ 2) atTop (𝓝 0) := by
      have h2' : Tendsto (fun k => (q (ψ k) x - q0 x) ^ 2) atTop (𝓝 ((q0 x - q0 x) ^ 2)) := ((hq.comp hψ_mono.tendsto_atTop).sub tConst).pow 2
      simpa using h2'
    have h3 := h1.sub h2
    have heq : 2 * (G0 x + G0 x) - 0 = 4 * G0 x := by ring
    rwa [heq] at h3
  have hf_int_val : ∀ k, ∫ x, f k x ∂μ =
      2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ∫ x, (q (ψ k) x - q0 x) ^ 2 ∂μ := fun k => by
    dsimp [f]
    have hsum_int : Integrable (fun x => 2 * (G (ψ k) x + G0 x)) μ := ((hG_int (ψ k)).add hG0_int).const_mul 2
    rw [intSub hsum_int (hdiff_int (ψ k)), intCMul, intAdd (hG_int (ψ k)) hG0_int]
  have hI0_nn : 0 ≤ ∫ x, G0 x ∂μ := integral_nonneg_of_ae hG0_nn
  have hfatou : ENNReal.ofReal (4 * ∫ x, G0 x ∂μ) ≤ ENNReal.ofReal (4 * ∫ x, G0 x ∂μ - ε) := by
    have h1 : ENNReal.ofReal (4 * ∫ x, G0 x ∂μ) = ∫⁻ x, ENNReal.ofReal (4 * G0 x) ∂μ := by
      rw [← intCMul]
      exact ofReal_integral_eq_lintegral_ofReal (hG0_int.const_mul 4) (hG0_nn.mono fun x hx => by change 0 ≤ 4 * G0 x; linarith)
    have h2 : ∀ᵐ x ∂μ, ENNReal.ofReal (4 * G0 x) ≤ liminf (fun k => ENNReal.ofReal (f k x)) atTop := by
      filter_upwards [hf_ae] with x hx
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      exact ht.liminf_eq.ge
    have h3 : ∀ k, ∫⁻ x, ENNReal.ofReal (f k x) ∂μ = ENNReal.ofReal (∫ x, f k x ∂μ) := fun k =>
      (ofReal_integral_eq_lintegral_ofReal (hf_int k) (hf_nn k)).symm
    have h4 : ∀ k, ENNReal.ofReal (∫ x, f k x ∂μ) ≤ ENNReal.ofReal (2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε) := fun k => by
      refine ofRLe ?_
      rw [hf_int_val k]; linarith [hψ_bd k]
    have h5 : Tendsto (fun k => ENNReal.ofReal (2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε)) atTop
        (𝓝 (ENNReal.ofReal (4 * ∫ x, G0 x ∂μ - ε))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hlim : Tendsto (fun k => 2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε) atTop
          (𝓝 (2 * (∫ x, G0 x ∂μ + ∫ x, G0 x ∂μ) - ε)) :=
        (((hG_lim.comp hψ_mono.tendsto_atTop).add tConst).const_mul 2).sub tConst
      have heq : 2 * (∫ x, G0 x ∂μ + ∫ x, G0 x ∂μ) - ε = 4 * ∫ x, G0 x ∂μ - ε := by ring
      rwa [heq] at hlim
    calc
      ENNReal.ofReal (4 * ∫ x, G0 x ∂μ)
        = ∫⁻ x, ENNReal.ofReal (4 * G0 x) ∂μ := h1
      _ ≤ ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := lintegral_mono_ae h2
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop := lintegral_liminf_le' fun k => ENNReal.measurable_ofReal.comp_aemeasurable (hf_int k).aestronglyMeasurable.aemeasurable
      _ ≤ liminf (fun k => ENNReal.ofReal (2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε)) atTop := by
          simp_rw [h3]; exact liminf_le_liminf (Eventually.of_forall h4)
      _ = ENNReal.ofReal (4 * ∫ x, G0 x ∂μ - ε) := h5.liminf_eq
  by_cases hsign : 0 ≤ 4 * ∫ x, G0 x ∂μ - ε
  · have hle := (ENNReal.ofReal_le_ofReal_iff hsign).mp hfatou
    linarith
  · push Not at hsign
    have hlim_neg : Tendsto (fun k => 2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε) atTop
        (𝓝 (4 * ∫ x, G0 x ∂μ - ε)) := by
      have hlim : Tendsto (fun k => 2 * (∫ x, G (ψ k) x ∂μ + ∫ x, G0 x ∂μ) - ε) atTop
          (𝓝 (2 * (∫ x, G0 x ∂μ + ∫ x, G0 x ∂μ) - ε)) :=
        (((hG_lim.comp hψ_mono.tendsto_atTop).add tConst).const_mul 2).sub tConst
      have heq : 2 * (∫ x, G0 x ∂μ + ∫ x, G0 x ∂μ) - ε = 4 * ∫ x, G0 x ∂μ - ε := by ring
      rwa [heq] at hlim
    obtain ⟨k, hk⟩ := (hlim_neg.eventually (gt_mem_nhds hsign)).exists
    have hf_int_nn : 0 ≤ ∫ x, f k x ∂μ := integral_nonneg_of_ae (hf_nn k)
    rw [hf_int_val k] at hf_int_nn
    linarith [hψ_bd k]

private lemma exSeqTr {n : ℕ} {m h_max : ℝ} (hm1 : 1 < m) (hh_max : 0 < h_max)
    {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hg_mem : ∀ i : Fin (n + 2), MemLp (g i) (ENNReal.ofReal m) (volume.restrict (unitBall (n + 2))))
    (k : Fin (n + 2)) :
    ∃ hs : ℕ → ℝ, (∀ j, hs j ≠ 0 ∧ |hs j| < h_max) ∧ Tendsto hs atTop (𝓝 0) ∧ (∀ i : Fin (n + 2), ∀ᵐ x ∂(volume.restrict (unitBall (n + 2))), Tendsto (fun j => g i (x + hs j • Pi.single k 1)) atTop (𝓝 (g i x))) ∧ (∀ (i : Fin (n + 2)) (r : ℝ), 0 < r → r < 1 →
        Tendsto (fun j => ∫ x in ball (n + 2) r, |g i (x + hs j • Pi.single k 1)| ^ m)
          atTop (𝓝 (∫ x in ball (n + 2) r, |g i x| ^ m))) := by
  have hm_pos : 0 < m := by linarith
  let gi0 : Fin (n + 2) → RN (n + 2) → ℝ := fun i => (unitBall (n + 2)).indicator (g i)
  have hgi0_mem : ∀ i, MemLp (gi0 i) (ENNReal.ofReal m) volume := fun i =>
    (memLp_indicator_iff_restrict (uBMeas _)).mpr (hg_mem i)
  let h_init : ℕ → ℝ := fun j => h_max / (2 * ((j : ℝ) + 2))
  have hinit_pos : ∀ j, 0 < h_init j := fun j => by dsimp [h_init]; positivity
  have hinit_lt : ∀ j, h_init j < h_max := fun j => by
    dsimp [h_init]; rw [div_lt_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ 2 * ((j : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hinit_lim : Tendsto h_init atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by
        dsimp [Function.comp]; push_cast; ring_nf
    have heq : h_init = fun j : ℕ => (h_max / 2) * (1 / ((j : ℝ) + 2)) := by
      ext j; dsimp [h_init]; rw [div_mul_div_comm, mul_one]
    rw [heq]; simpa using h1.const_mul (h_max / 2)
  have hstep_ae : ∀ l : ℕ, l ≤ n + 2 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin (n + 2), i.1 < l → ∀ᵐ x ∂volume, Tendsto (fun j => gi0 i (x + h_init (φ j) • Pi.single k 1)) atTop (𝓝 (gi0 i x)) := by
    intro l
    induction l with
    | zero =>
      intro _; exact ⟨id, strictMono_id, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := ih (Nat.le_of_succ_le hl)
      let i0 : Fin (n + 2) := ⟨l, hl⟩
      have htr_vec : Tendsto (fun j => (-(h_init (φ j))) • Pi.single k (1 : ℝ)) atTop (𝓝 (0 : RN (n + 2))) := by
        have h1 : Tendsto (fun j => -(h_init (φ j))) atTop (𝓝 0) := by
          simpa using (hinit_lim.comp hφ_mono.tendsto_atTop).neg
        simpa using h1.smul_const (Pi.single k (1 : ℝ))
      have hlp_lim : Tendsto (fun j => ∫ x : RN (n + 2), |gi0 i0 (x + h_init (φ j) • Pi.single k 1) - gi0 i0 x| ^ m)
          atTop (𝓝 0) := by
        have h1 := (lpTrLim hm1.le (hgi0_mem i0)).comp htr_vec
        exact h1.congr fun j => integral_congr_ae (aeAll _ fun x => by simp [sub_eq_add_neg, neg_smul])
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exSubAeLp hm1.le
        (fun j => (hgi0_mem i0).aestronglyMeasurable.comp_add_right _)
        (hgi0_mem i0).aestronglyMeasurable
        (fun j => by
          have hm1' : MemLp (fun x => gi0 i0 (x + h_init (φ j) • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨(hgi0_mem i0).aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp (hgi0_mem i0)).2).comp_add_right _⟩
          exact ((mlpIff hm_pos).mp (hm1'.sub (hgi0_mem i0))).2)
        hlp_lim
      refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · filter_upwards [hφ_ae i hlt] with x hx
        exact hx.comp hψ_mono.tendsto_atTop
      · have hi_eq : i = i0 := Fin.ext heq
        rw [hi_eq]; exact hψ_ae
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hstep_ae (n + 2) le_rfl
  let hs : ℕ → ℝ := fun j => h_init (φ j)
  have hs_props : ∀ j, hs j ≠ 0 ∧ |hs j| < h_max := fun j =>
    ⟨(hinit_pos (φ j)).ne', by rw [abs_of_pos (hinit_pos (φ j))]; exact hinit_lt (φ j)⟩
  have hs_lim : Tendsto hs atTop (𝓝 0) := hinit_lim.comp hφ_mono.tendsto_atTop
  refine ⟨hs, hs_props, hs_lim, ?_, ?_⟩
  · intro i
    have hae_res : ∀ᵐ x ∂(volume.restrict (unitBall (n + 2))), Tendsto (fun j => gi0 i (x + hs j • Pi.single k 1)) atTop (𝓝 (gi0 i x)) := ae_restrict_of_ae (hφ_ae i i.isLt)
    filter_upwards [hae_res, ae_restrict_mem (uBMeas (n + 2))] with x hx hxin
    rw [show gi0 i x = g i x from indM hxin (g i)] at hx
    have hev_in : ∀ᶠ j in atTop, x + hs j • Pi.single k (1 : ℝ) ∈ unitBall (n + 2) := by
      have hcont : Tendsto (fun j => x + hs j • Pi.single k (1 : ℝ)) atTop (𝓝 x) := by
        simpa using tConst.add (hs_lim.smul_const (Pi.single k (1 : ℝ)))
      exact hcont.eventually ((unitBall_isOpen (n + 2)).mem_nhds hxin)
    refine hx.congr' (hev_in.mono fun j hj => indM hj (g i))
  · intro i r hr hr1
    have htr_vec : Tendsto (fun j => (-hs j) • Pi.single k (1 : ℝ)) atTop (𝓝 (0 : RN (n + 2))) := by
      simpa using hs_lim.neg.smul_const (Pi.single k (1 : ℝ))
    have hlp_lim : Tendsto (fun j => ∫ x : RN (n + 2), |gi0 i (x + hs j • Pi.single k 1) - gi0 i x| ^ m)
        atTop (𝓝 0) := by
      have h1 := (lpTrLim hm1.le (hgi0_mem i)).comp htr_vec
      exact h1.congr fun j => integral_congr_ae (aeAll _ fun x => by simp [sub_eq_add_neg, neg_smul])
    have hlp_ball : Tendsto (fun j => ∫ x in ball (n + 2) r, |gi0 i (x + hs j • Pi.single k 1) - gi0 i x| ^ m)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => intnn fun _ => rpn (abnn _) _) (fun j => ?_) hlp_lim
      have hm1' : MemLp (fun x => gi0 i (x + hs j • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨(hgi0_mem i).aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp (hgi0_mem i)).2).comp_add_right _⟩
      exact setIntegral_le_integral (((mlpIff hm_pos).mp (hm1'.sub (hgi0_mem i))).2)
        (aeAll _ fun _ => rpn (abnn _) _)
    have hpow_simp : Tendsto (fun j => ∫ x in ball (n + 2) r, |gi0 i (x + hs j • Pi.single k 1)| ^ m)
        atTop (𝓝 (∫ x in ball (n + 2) r, |gi0 i x| ^ m)) :=
      (tendIntRpow hm1.le
        (fun j => ((mlpIff hm_pos).mpr ⟨(hgi0_mem i).aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp (hgi0_mem i)).2).comp_add_right _⟩).restrict _)
        ((hgi0_mem i).restrict _) hlp_ball).2
    have hlim_eq : (∫ x in ball (n + 2) r, |gi0 i x| ^ m) = ∫ x in ball (n + 2) r, |g i x| ^ m := setIntegral_congr_fun (bMeas r) fun x hx => by
        dsimp [gi0]; rw [indM (by rw [← b1Eq]; exact bMono hr.le hr1.le hx)]
    rw [hlim_eq] at hpow_simp
    refine hpow_simp.congr' ?_
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 0 (by linarith : (0 : ℝ) < 1 - r))] with j hj
    rw [Real.dist_eq, sub_zero] at hj
    refine setIntegral_congr_fun (bMeas r) fun x hx => ?_
    have hx_e : x + hs j • Pi.single k (1 : ℝ) ∈ unitBall (n + 2) := by
      rw [← b1Eq, memB zero_le_one]
      have h1 : eucNorm x < r := (memB hr.le).mp hx
      have he1 : eucNorm (hs j • Pi.single k (1 : ℝ)) = |hs j| := by
        rw [eN_smul, eN_single, mul_one]
      calc
        eucNorm (x + hs j • Pi.single k 1) ≤ eucNorm x + eucNorm (hs j • Pi.single k 1) := eN_add _ _
        _ < r + (1 - r) := by rw [he1]; linarith
        _ = 1 := by ring
    dsimp [gi0]; rw [indM hx_e]

private lemma locWHess {n : ℕ} {m r0 : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hr0 : 0 < r0) (hr01 : r0 < 1)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g) (i k : Fin (n + 2)) :
    ∃ hij : RN (n + 2) → ℝ, IntegrableOn hij (ball (n + 2) r0) volume ∧ IntegrableOn (fun x => (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (hij x) ^ 2)
        (ball (n + 2) r0) volume ∧
      (∀ φ : RN (n + 2) → ℝ, IsBallTestFun (n + 2) φ → tsupport φ ⊆ ball (n + 2) r0 → ∫ x in unitBall (n + 2), hij x * φ x =
          - ∫ x in unitBall (n + 2), g i x * fderiv ℝ φ x (Pi.single k 1)) := by
  have hm_pos : 0 < m := by linarith
  let r1 : ℝ := (2 * r0 + 1) / 3
  let r2 : ℝ := (r0 + 2) / 3
  have hr0_r1 : r0 < r1 := by dsimp [r1]; linarith
  have hr1_r2 : r1 < r2 := by dsimp [r1, r2]; linarith
  have hr2_1 : r2 < 1 := by dsimp [r2]; linarith
  let h_max : ℝ := (r2 - r1) / 2
  have hh_max_pos : 0 < h_max := by dsimp [h_max]; linarith
  obtain ⟨ζ, hζ_cd, hζ_cs, _, hζ_bd, hζ_one, hζ_out⟩ := bCut (n := n + 2) hr0 hr0_r1
  obtain ⟨C, hC_nn, hC_bd⟩ := dQWL2Bd hm1 hm2 (by linarith) hr1_r2 hr2_1
    hsol hζ_cd hζ_cs hζ_bd hζ_out k
  obtain ⟨hs, hs_props, hs_lim, hs_ae, hs_norm⟩ := exSeqTr hm1 hh_max_pos hsol.1.2.1 k
  let μB : Measure (RN (n + 2)) := volume.restrict (unitBall (n + 2))
  have : IsFiniteMeasure μB := uBFin _
  let Vfn : ℕ → RN (n + 2) → ℝ := fun j x =>
    (ζ x) ^ 2 * (Wp (fun l => g l x) (fun l => g l (x + hs j • Pi.single k 1))) ^ ((m - 2) / 2) * dQ k (hs j) (g i) x
  have hV_memLp : ∀ j : ℕ, MemLp (Vfn j) 2 μB ∧ (∫ x in unitBall (n + 2), (Vfn j x) ^ 2) ≤ C := by
    intro j
    obtain ⟨hIh_int, hIh_le⟩ := hC_bd (hs j) (hs_props j).1 (hs_props j).2
    have hVsq_le : ∀ x : RN (n + 2), (Vfn j x) ^ 2 ≤ (ζ x) ^ 4 * (Wp (fun l => g l x) (fun l => g l (x + hs j • Pi.single k 1))) ^ (m - 2) * ∑ l : Fin (n + 2), (dQ k (hs j) (g l) x) ^ 2 := fun x => by
      dsimp [Vfn]
      have hW2 : ((Wp (fun l => g l x) (fun l => g l (x + hs j • Pi.single k 1))) ^ ((m - 2) / 2)) ^ 2 =
          (Wp (fun l => g l x) (fun l => g l (x + hs j • Pi.single k 1))) ^ (m - 2) := by
        rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hW2]
      have hζ4 : ((ζ x) ^ 2) ^ 2 = (ζ x) ^ 4 := by ring
      rw [hζ4]
      exact mlml
        (Finset.single_le_sum (f := fun l => (dQ k (hs j) (g l) x) ^ 2) (fun _ _ => sqnn _) (Finset.mem_univ i))
        (mnn (pow_nonneg (hζ_bd x).1 4) (rpn (Wp_pos _ _).le _))
    have hV_meas : AEStronglyMeasurable (Vfn j) μB := by
      have heq : Vfn j = (ball (n + 2) r1).indicator (Vfn j) := by
        ext x; by_cases hx : x ∈ ball (n + 2) r1
        · rw [indM hx]
        · rw [indNM hx]; simp [Vfn, hζ_out x hx]
      rw [heq]
      have hr1_sub : ball (n + 2) r1 ⊆ unitBall (n + 2) := by
        rw [← b1Eq]; exact bMono (by linarith) (by linarith)
      have hgi_s : ∀ l : Fin (n + 2), AEStronglyMeasurable (fun x => g l (x + hs j • Pi.single k 1))
          (volume.restrict (ball (n + 2) r1)) := fun l => by
        have hi0 := ((memLp_indicator_iff_restrict (uBMeas _)).mpr (hsol.1.2.1 l)).aestronglyMeasurable.comp_add_right
          (hs j • Pi.single k (1 : ℝ))
        refine (hi0.restrict (s := ball (n + 2) r1)).congr ?_
        filter_upwards [ae_restrict_mem (bMeas r1)] with x hx
        have hxe : x + hs j • Pi.single k (1 : ℝ) ∈ unitBall (n + 2) := by
          rw [← b1Eq, memB zero_le_one]
          have h1 : eucNorm x < r1 := (memB (by linarith)).mp hx
          have he1 : eucNorm (hs j • Pi.single k (1 : ℝ)) = |hs j| := by
            rw [eN_smul, eN_single, mul_one]
          calc
            eucNorm (x + hs j • Pi.single k 1) ≤ eucNorm x + eucNorm (hs j • Pi.single k 1) := eN_add _ _
            _ < r1 + h_max := by rw [he1]; linarith [(hs_props j).2]
            _ < 1 := by dsimp [h_max, r1, r2]; linarith
        exact indM hxe (g l)
      have hm_r1 : AEStronglyMeasurable (Vfn j) (volume.restrict (ball (n + 2) r1)) := by
        have hm_W : AEStronglyMeasurable (fun x => Wp (fun l => g l x) (fun l => g l (x + hs j • Pi.single k 1)))
            (volume.restrict (ball (n + 2) r1)) :=
          Real.continuous_sqrt.comp_aestronglyMeasurable
            ((aesmC.add (aesmFsum _ fun l _ =>
              ((hsol.1.2.1 l).aestronglyMeasurable.mono_measure (resMono hr1_sub le_rfl)).pow 2)).add
              (aesmFsum _ fun l _ => (hgi_s l).pow 2))
        exact (((hζ_cd.continuous.pow 2).aestronglyMeasurable.mul (hm_W.pow_const _)).mul
          (((hgi_s i).sub ((hsol.1.2.1 i).aestronglyMeasurable.mono_measure (resMono hr1_sub le_rfl))).div_const (hs j)))
      have h1 : AEStronglyMeasurable ((ball (n + 2) r1).indicator (Vfn j)) volume := (aestronglyMeasurable_indicator_iff (bMeas r1)).mpr hm_r1
      exact h1.restrict
    have hVsq_int : Integrable (fun x => (Vfn j x) ^ 2) μB := hIh_int.mono' (hV_meas.pow 2) (aeAll _ fun x => by
        rw [rnn (sqnn _)]; exact hVsq_le x)
    have hV_lp2 : MemLp (Vfn j) 2 μB := by
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2eq]
      refine (mlpIff (by norm_num : (0 : ℝ) < 2)).mpr ⟨hV_meas, ?_⟩
      simpa [Real.rpow_two, sq_abs] using hVsq_int
    exact ⟨hV_lp2, (intMono hVsq_int hIh_int hVsq_le).trans hIh_le⟩
  let Vlp : ℕ → Lp ℝ 2 μB := fun j => (hV_memLp j).1.toLp (Vfn j)
  have hVlp_bd : ∀ j, ‖Vlp j‖ ≤ Real.sqrt C := fun j => by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hnorm : ‖Vlp j‖ = Real.sqrt (∫ x in unitBall (n + 2), (Vfn j x) ^ 2) := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hV_memLp j).1.coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have h2t : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2t]
      have hsq_int : Integrable (fun x => (Vfn j x) ^ 2) μB := by
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        have h := ((mlpIff h2pos).mp (h2eq ▸ (hV_memLp j).1)).2
        simpa [Real.rpow_two, sq_abs] using h
      have heq : (fun x => ‖Vfn j x‖ₑ ^ (2 : ℝ)) = fun x => ENNReal.ofReal ((Vfn j x) ^ 2) := by
        ext x; rw [← ofReal_norm, rnabs, ENNReal.ofReal_rpow_of_nonneg (abnn _) h2pos.le, Real.rpow_two, sq_abs]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hsq_int (aeAll _ fun _ => sqnn _), ENNReal.ofReal_rpow_of_nonneg (intnn fun _ => sqnn _) (by positivity), ENNReal.toReal_ofReal (rpn (intnn fun _ => sqnn _) _), ← Real.sqrt_eq_rpow]
    rw [hnorm]
    exact Real.sqrt_le_sqrt (hV_memLp j).2
  obtain ⟨φ_sub, Vlim, hφ_mono, hV_weak⟩ := hilbWkCpt (Real.sqrt_nonneg C) hVlp_bd
  let Vrep : RN (n + 2) → ℝ := fun x => (Vlim : RN (n + 2) → ℝ) x
  have hVrep_mem : MemLp Vrep 2 μB := Lp.memLp Vlim
  let hij : RN (n + 2) → ℝ := fun x =>
    (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 4) * Vrep x
  have h12g_ge1 : ∀ x, 1 ≤ 1 + 2 * eucNormSq (fun l => g l x) := fun x => by
    linarith [eSq_nn (fun l => g l x)]
  have hm_12g : AEStronglyMeasurable (fun x => 1 + 2 * eucNormSq (fun l => g l x)) μB := aesmC.add ((aesmFsum _ fun l _ =>
      (hsol.1.2.1 l).aestronglyMeasurable.pow 2).const_mul 2)
  have hVrep_sq_int : Integrable (fun x => (Vrep x) ^ 2) μB := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h := ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp (by rwa [← h2eq] : MemLp Vrep (ENNReal.ofReal 2) μB)).2
    simpa [Real.rpow_two, sq_abs] using h
  have h12g_m_int : Integrable (fun x => (1 + 2 * eucNormSq (fun l => g l x)) ^ (m / 2)) μB := by
    have hgm_int : ∀ l : Fin (n + 2), Integrable (fun x => |g l x| ^ m) μB := fun l =>
      ((mlpIff hm_pos).mp (hsol.1.2.1 l)).2
    have hdom := ((integrable_const (1 : ℝ)).add
      (intFsum Finset.univ fun l _ => hgm_int l)).const_mul (2 ^ (m / 2) * (((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2))
    refine hdom.mono' (hm_12g.pow_const (m / 2)) (aeAll _ fun x => ?_)
    rw [rnn (rpn (by linarith [h12g_ge1 x]) _)]
    have h1 : 1 + 2 * eucNormSq (fun l => g l x) ≤ 2 * (1 + eucNormSq (fun l => g l x)) := by
      linarith [eSq_nn (fun l => g l x)]
    calc
      (1 + 2 * eucNormSq (fun l => g l x)) ^ (m / 2)
        ≤ (2 * (1 + eucNormSq (fun l => g l x))) ^ (m / 2) := rple (by linarith [h12g_ge1 x]) h1 (by positivity)
      _ = 2 ^ (m / 2) * (1 + eucNormSq (fun l => g l x)) ^ (m / 2) := mulRp (by norm_num) (by linarith [eSq_nn (fun l => g l x)])
      _ ≤ 2 ^ (m / 2) * ((((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2) * (1 + ∑ l : Fin (n + 2), |g l x| ^ m)) := mlml (eSqRpowLe hm_pos _) (by positivity)
      _ = 2 ^ (m / 2) * (((n + 2 : ℕ) : ℝ) + 1) ^ (m / 2) * (1 + ∑ l : Fin (n + 2), |g l x| ^ m) := by ring
  have h12g_2m_int : Integrable (fun x => (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2)) μB := h12g_m_int.mono' (hm_12g.pow_const ((2 - m) / 2)) (aeAll _ fun x => by
      rw [rnn (rpn (by linarith [h12g_ge1 x]) _)]
      exact Real.rpow_le_rpow_of_exponent_le (h12g_ge1 x) (by linarith))
  have hr0_sub : ball (n + 2) r0 ⊆ unitBall (n + 2) := by
    rw [← b1Eq]; exact bMono hr0.le hr01.le
  have hhij_L1 : Integrable hij μB := by
    have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hA_int : Integrable (fun x => |(1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 4)| ^ (2 : ℝ)) μB := by
      refine h12g_2m_int.congr (aeAll _ fun x => ?_)
      dsimp only
      rw [abOfNn (rpn (by linarith [h12g_ge1 x]) _), ← rpMul (by linarith [h12g_ge1 x])]
      congr 1; ring
    have hB_int : Integrable (fun x => |Vrep x| ^ (2 : ℝ)) μB := by
      simpa [Real.rpow_two, sq_abs] using hVrep_sq_int
    exact (intHolder h22 (hm_12g.pow_const _) hVrep_mem.aestronglyMeasurable hA_int hB_int).1
  have hhij_wL2 : Integrable (fun x => (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (hij x) ^ 2) μB := by
    have hm_w : AEStronglyMeasurable (fun x => (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (hij x) ^ 2) μB := by
      have hm_e : AEStronglyMeasurable (fun x => eucNorm (fun l => g l x)) μB := Real.continuous_sqrt.comp_aestronglyMeasurable (aesmFsum _ fun l _ =>
          (hsol.1.2.1 l).aestronglyMeasurable.pow 2)
      exact ((aesmC.add hm_e).pow_const (m - 2)).mul
        ((hm_12g.pow_const _).mul hVrep_mem.aestronglyMeasurable |>.pow 2)
    refine (hVrep_sq_int.const_mul (2 ^ ((2 - m) / 2))).mono' hm_w (aeAll _ fun x => ?_)
    have hnn : 0 ≤ (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (hij x) ^ 2 := mnn (rpn (by linarith [eN_nn (fun l => g l x)]) _) (sqnn _)
    rw [rnn hnn]
    have hsq_ge : (1 / 2) * (1 + 2 * eucNormSq (fun l => g l x)) ≤ (1 + eucNorm (fun l => g l x)) ^ 2 := by
      have h1 : (1 + eucNorm (fun l => g l x)) ^ 2 = 1 + 2 * eucNorm (fun l => g l x) + eucNormSq (fun l => g l x) := by
        rw [add_sq, one_pow, mul_one, eN_sq]
      rw [h1]; linarith [eN_nn (fun l => g l x)]
    have hpow_le : (1 + eucNorm (fun l => g l x)) ^ (m - 2) ≤ 2 ^ ((2 - m) / 2) * (1 + 2 * eucNormSq (fun l => g l x)) ^ ((m - 2) / 2) := by
      have h1 : (1 + eucNorm (fun l => g l x)) ^ (m - 2) =
          ((1 + eucNorm (fun l => g l x)) ^ 2) ^ ((m - 2) / 2) := by
        rw [← rpNat, ← rpMul (by linarith [eN_nn (fun l => g l x)])]
        congr 1; push_cast; ring
      rw [h1]
      have h2 := Real.rpow_le_rpow_of_nonpos (by linarith [h12g_ge1 x] : 0 < (1 / 2) * (1 + 2 * eucNormSq (fun l => g l x)))
        hsq_ge (by linarith : (m - 2) / 2 ≤ 0)
      rw [mulRp (by norm_num) (by linarith [h12g_ge1 x])] at h2
      have hhalf : (1 / 2 : ℝ) ^ ((m - 2) / 2) = 2 ^ ((2 - m) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
      rwa [hhalf] at h2
    have hhij_sq : (hij x) ^ 2 = (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2) * (Vrep x) ^ 2 := by
      dsimp [hij]
      rw [mul_pow, ← rpNat, ← rpMul (by linarith [h12g_ge1 x])]
      congr 2; push_cast; ring
    have hcancel : (1 + 2 * eucNormSq (fun l => g l x)) ^ ((m - 2) / 2) * (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2) = 1 := by
      rw [← rpAdd (by linarith [h12g_ge1 x])]
      have : (m - 2) / 2 + (2 - m) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    rw [hhij_sq]
    calc
      (1 + eucNorm (fun l => g l x)) ^ (m - 2) * ((1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2) * (Vrep x) ^ 2)
        ≤ (2 ^ ((2 - m) / 2) * (1 + 2 * eucNormSq (fun l => g l x)) ^ ((m - 2) / 2)) * ((1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2) * (Vrep x) ^ 2) := mlmr hpow_le
            (mnn (rpn (by linarith [h12g_ge1 x]) _) (sqnn _))
      _ = 2 ^ ((2 - m) / 2) * ((1 + 2 * eucNormSq (fun l => g l x)) ^ ((m - 2) / 2) * (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 2)) * (Vrep x) ^ 2 := by ring
      _ = 2 ^ ((2 - m) / 2) * (Vrep x) ^ 2 := by rw [hcancel, mul_one]
  refine ⟨hij, hhij_L1.mono_set hr0_sub, hhij_wL2.mono_set hr0_sub, ?_⟩
  intro φ hφ hφ_r0
  have hφ_out_r0 : ∀ x, x ∉ ball (n + 2) r0 → φ x = 0 := fun x hx => by
    by_contra hne; exact hx (hφ_r0 (subTs φ hne))
  obtain ⟨Mφ0, hMφ0⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  let Mφ : ℝ := max Mφ0 0
  have hMφ_bd : ∀ x, |φ x| ≤ Mφ := fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact (rnabs _ ▸ hMφ0 x hx).trans (le_max_left _ _)
    · have h0 : φ x = 0 := by by_contra hne; exact hx (subTs φ hne)
      rw [h0, abs_zero]; exact le_max_right _ _
  let hseq : ℕ → ℝ := fun j => hs (φ_sub j)
  have hseq_lim : Tendsto hseq atTop (𝓝 0) := hs_lim.comp hφ_mono.tendsto_atTop
  let q_fn : ℕ → RN (n + 2) → ℝ := fun j x =>
    φ x * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2)
  let q0_fn : RN (n + 2) → ℝ := fun x =>
    φ x * (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 4)
  have hlim1 : Tendsto (fun j => ∫ x in unitBall (n + 2), dQ k (hseq j) (g i) x * φ x)
      atTop (𝓝 (∫ x in unitBall (n + 2), hij x * φ x)) := by
    let d : ℝ := (n : ℝ) + 2
    let C_d : ℝ := Mφ ^ 2 * (2 * d + 1) ^ (m / 2)
    let G_fn : ℕ → RN (n + 2) → ℝ := fun j x =>
      (ball (n + 2) r0).indicator (fun y =>
        C_d * (1 + (∑ l : Fin (n + 2), |g l y| ^ m) + (∑ l : Fin (n + 2), |g l (y + hseq j • Pi.single k 1)| ^ m))) x
    let G0_fn : RN (n + 2) → ℝ := fun x =>
      (ball (n + 2) r0).indicator (fun y =>
        C_d * (1 + (∑ l : Fin (n + 2), |g l y| ^ m) + (∑ l : Fin (n + 2), |g l y| ^ m))) x
    have hgi_s_r0 : ∀ j (l : Fin (n + 2)), MemLp (fun x => g l (x + hseq j • Pi.single k 1)) (ENNReal.ofReal m) (volume.restrict (ball (n + 2) r0)) := by
      intro j l
      have h1 : MemLp ((unitBall (n + 2)).indicator (g l)) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr (hsol.1.2.1 l)
      have htr : MemLp (fun x => (unitBall (n + 2)).indicator (g l) (x + hseq j • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨h1.aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp h1).2).comp_add_right _⟩
      refine (htr.restrict (ball (n + 2) r0)).congr_ae ?_
      filter_upwards [ae_restrict_mem (bMeas r0)] with x hx
      have hxe : x + hseq j • Pi.single k (1 : ℝ) ∈ unitBall (n + 2) := by
        rw [← b1Eq, memB zero_le_one]
        have h1' : eucNorm x < r0 := (memB hr0.le).mp hx
        have he1 : eucNorm (hseq j • Pi.single k (1 : ℝ)) = |hseq j| := by
          rw [eN_smul, eN_single, mul_one]
        calc
          eucNorm (x + hseq j • Pi.single k 1) ≤ eucNorm x + eucNorm (hseq j • Pi.single k 1) := eN_add _ _
          _ < r0 + h_max := by rw [he1]; linarith [(hs_props (φ_sub j)).2]
          _ < 1 := by dsimp [h_max, r1, r2]; linarith
      exact indM hxe (g l)
    have hq_meas : ∀ j, AEStronglyMeasurable (q_fn j) μB := fun j => by
      have heq : q_fn j = (ball (n + 2) r0).indicator (q_fn j) := by
        ext x; by_cases hx : x ∈ ball (n + 2) r0
        · rw [indM hx]
        · rw [indNM hx]; simp [q_fn, hφ_out_r0 x hx]
      rw [heq]
      have hm_r0 : AEStronglyMeasurable (q_fn j) (volume.restrict (ball (n + 2) r0)) := by
        have hm_W : AEStronglyMeasurable (fun x => Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1)))
            (volume.restrict (ball (n + 2) r0)) :=
          Real.continuous_sqrt.comp_aestronglyMeasurable
            ((aesmC.add (aesmFsum _ fun l _ =>
              ((hsol.1.2.1 l).aestronglyMeasurable.mono_measure (resMono hr0_sub le_rfl)).pow 2)).add
              (aesmFsum _ fun l _ => (hgi_s_r0 j l).aestronglyMeasurable.pow 2))
        exact hφ.1.continuous.aestronglyMeasurable.mul (hm_W.pow_const _)
      exact ((aestronglyMeasurable_indicator_iff (bMeas r0)).mpr hm_r0).restrict
    have hq0_meas : AEStronglyMeasurable q0_fn μB := hφ.1.continuous.aestronglyMeasurable.mul (hm_12g.pow_const _)
    have hG_int : ∀ j, Integrable (G_fn j) μB := fun j => by
      have : IsFiniteMeasure (volume.restrict (ball (n + 2) r0)) := bFin r0
      have h1 : IntegrableOn (fun y => C_d * (1 + (∑ l : Fin (n + 2), |g l y| ^ m) + (∑ l : Fin (n + 2), |g l (y + hseq j • Pi.single k 1)| ^ m))) (ball (n + 2) r0) volume := (((integrable_const (1 : ℝ)).add
          (intFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub)).add
          (intFsum _ fun l _ => ((mlpIff hm_pos).mp (hgi_s_r0 j l)).2)).const_mul C_d
      exact (h1.integrable_indicator (bMeas r0)).integrableOn
    have hG0_int : Integrable G0_fn μB := by
      have : IsFiniteMeasure (volume.restrict (ball (n + 2) r0)) := bFin r0
      have h1 : IntegrableOn (fun y => C_d * (1 + (∑ l : Fin (n + 2), |g l y| ^ m) + (∑ l : Fin (n + 2), |g l y| ^ m))) (ball (n + 2) r0) volume := (((integrable_const (1 : ℝ)).add
          (intFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub)).add
          (intFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub)).const_mul C_d
      exact (h1.integrable_indicator (bMeas r0)).integrableOn
    have hG_nn : ∀ j, ∀ᵐ x ∂μB, 0 ≤ G_fn j x := fun j => aeAll _ fun x =>
      Set.indicator_nonneg (fun y _ => mnn (by positivity)
        (add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => rpn (abnn _) _))
          (Finset.sum_nonneg fun _ _ => rpn (abnn _) _))) x
    have hG0_nn : ∀ᵐ x ∂μB, 0 ≤ G0_fn x := aeAll _ fun x =>
      Set.indicator_nonneg (fun y _ => mnn (by positivity)
        (add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => rpn (abnn _) _))
          (Finset.sum_nonneg fun _ _ => rpn (abnn _) _))) x
    have hq_dom : ∀ j, ∀ᵐ x ∂μB, (q_fn j x) ^ 2 ≤ G_fn j x := fun j => aeAll _ fun x => by
      by_cases hx : x ∈ ball (n + 2) r0
      · dsimp [q_fn, G_fn]; rw [indM hx, mul_pow]
        have hW_sq : ((Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2)) ^ 2 =
            (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ (2 - m) := by
          rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
        rw [hW_sq]
        have hφ2 : (φ x) ^ 2 ≤ Mφ ^ 2 := by nlinarith [hMφ_bd x, abnn (φ x), sq_abs (φ x)]
        have hW_2m_le_m : (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ (2 - m) ≤ (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ m := Real.rpow_le_rpow_of_exponent_le (Wp_ge1 _ _) (by linarith)
        have hWm_bd : (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ m ≤ (2 * d + 1) ^ (m / 2) * (1 + (∑ l : Fin (n + 2), |g l x| ^ m) + (∑ l : Fin (n + 2), |g l (x + hseq j • Pi.single k 1)| ^ m)) := by
          let v1 : RN (n + 2) := fun l => g l x
          let v2 : RN (n + 2) := fun l => g l (x + hseq j • Pi.single k 1)
          let Mv : ℝ := max (1 : ℝ) (max (‖v1‖ ^ 2) (‖v2‖ ^ 2))
          have hsq1 : eucNormSq v1 ≤ d * ‖v1‖ ^ 2 := by
            calc
              eucNormSq v1 = ∑ l : Fin (n + 2), (v1 l) ^ 2 := rfl
              _ ≤ ∑ _l : Fin (n + 2), ‖v1‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                  have := norm_le_pi_norm v1 l; rw [rnabs] at this
                  nlinarith [abnn (v1 l), sq_abs (v1 l)]
              _ = d * ‖v1‖ ^ 2 := by simp [nsmul_eq_mul, d]
          have hsq2 : eucNormSq v2 ≤ d * ‖v2‖ ^ 2 := by
            calc
              eucNormSq v2 = ∑ l : Fin (n + 2), (v2 l) ^ 2 := rfl
              _ ≤ ∑ _l : Fin (n + 2), ‖v2‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                  have := norm_le_pi_norm v2 l; rw [rnabs] at this
                  nlinarith [abnn (v2 l), sq_abs (v2 l)]
              _ = d * ‖v2‖ ^ 2 := by simp [nsmul_eq_mul, d]
          have h1 : (Wp v1 v2) ^ 2 ≤ (2 * d + 1) * Mv := by
            rw [Wp_sq]
            have : (1 : ℝ) ≤ Mv := le_max_left _ _
            have : ‖v1‖ ^ 2 ≤ Mv := (le_max_left _ _).trans (le_max_right _ _)
            have : ‖v2‖ ^ 2 ≤ Mv := (le_max_right _ _).trans (le_max_right _ _)
            have : 0 ≤ d := by dsimp [d]; positivity
            nlinarith
          have hW_pow : (Wp v1 v2) ^ m = ((Wp v1 v2) ^ 2) ^ (m / 2) := by
            rw [← rpNat, ← rpMul (Wp_pos _ _).le]; congr 1; push_cast; ring
          have h2 : (Wp v1 v2) ^ m ≤ (2 * d + 1) ^ (m / 2) * Mv ^ (m / 2) := by
            rw [hW_pow]
            calc
              ((Wp v1 v2) ^ 2) ^ (m / 2) ≤ ((2 * d + 1) * Mv) ^ (m / 2) := rple (sqnn _) h1 (by positivity)
              _ = (2 * d + 1) ^ (m / 2) * Mv ^ (m / 2) := mulRp (by positivity) (le_trans zero_le_one (le_max_left _ _))
          have hnorm_sum : ∀ v : RN (n + 2), (‖v‖ ^ 2) ^ (m / 2) ≤ ∑ l : Fin (n + 2), |v l| ^ m := fun v => by
            rw [← rpNat ‖v‖ 2, ← rpMul (nrmNn v)]
            have : ((2 : ℕ) : ℝ) * (m / 2) = m := by push_cast; ring
            rw [this]
            obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 2))) (fun l => ‖v l‖₊)
            have hnv : ‖v‖ = |v l₀| := by
              rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hl₀, coe_nnnorm, rnabs]
            rw [hnv]
            exact Finset.single_le_sum (f := fun l => |v l| ^ m) (fun _ _ => rpn (abnn _) _) (Finset.mem_univ l₀)
          have hMv_le : Mv ^ (m / 2) ≤ 1 + (∑ l : Fin (n + 2), |v1 l| ^ m) + (∑ l : Fin (n + 2), |v2 l| ^ m) := by
            dsimp only [Mv]
            rcases max_choice (1 : ℝ) (max (‖v1‖ ^ 2) (‖v2‖ ^ 2)) with hA | hA
            · rw [hA, Real.one_rpow]
              linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ => rpn (abnn (v1 l)) m, Finset.sum_nonneg (s := Finset.univ) fun l _ => rpn (abnn (v2 l)) m]
            · rw [hA]
              rcases max_choice (‖v1‖ ^ 2) (‖v2‖ ^ 2) with hB | hB
              · rw [hB]; linarith [hnorm_sum v1, Finset.sum_nonneg (s := Finset.univ) fun l _ => rpn (abnn (v2 l)) m]
              · rw [hB]; linarith [hnorm_sum v2, Finset.sum_nonneg (s := Finset.univ) fun l _ => rpn (abnn (v1 l)) m]
          exact h2.trans (mlml hMv_le (by positivity))
        calc
          (φ x) ^ 2 * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ (2 - m)
            ≤ Mφ ^ 2 * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ m := mul_le_mul hφ2 hW_2m_le_m (rpn (Wp_pos _ _).le _) (sqnn _)
          _ ≤ Mφ ^ 2 * ((2 * d + 1) ^ (m / 2) * (1 + (∑ l : Fin (n + 2), |g l x| ^ m) + (∑ l : Fin (n + 2), |g l (x + hseq j • Pi.single k 1)| ^ m))) := mlml hWm_bd (sqnn _)
          _ = C_d * (1 + (∑ l : Fin (n + 2), |g l x| ^ m) + (∑ l : Fin (n + 2), |g l (x + hseq j • Pi.single k 1)| ^ m)) := by dsimp [C_d]; ring
      · simp [q_fn, G_fn, hφ_out_r0 x hx, indNM hx]
    have hq_ae : ∀ᵐ x ∂μB, Tendsto (fun j => q_fn j x) atTop (𝓝 (q0_fn x)) := by
      filter_upwards [ae_all_iff.mpr hs_ae] with x hx
      have hsq : Tendsto (fun j => 1 + eucNormSq (fun l => g l x) + eucNormSq (fun l => g l (x + hseq j • Pi.single k 1)))
          atTop (𝓝 (1 + 2 * eucNormSq (fun l => g l x))) := by
        have h1 : Tendsto (fun j => eucNormSq (fun l => g l (x + hseq j • Pi.single k 1)))
            atTop (𝓝 (eucNormSq (fun l => g l x))) :=
          tendFsum _ fun l _ => ((hx l).comp hφ_mono.tendsto_atTop).pow 2
        have h2 : Tendsto (fun j => (1 + eucNormSq (fun l => g l x)) + eucNormSq (fun l => g l (x + hseq j • Pi.single k 1)))
            atTop (𝓝 ((1 + eucNormSq (fun l => g l x)) + eucNormSq (fun l => g l x))) :=
          tConst.add h1
        have heq : 1 + eucNormSq (fun l => g l x) + eucNormSq (fun l => g l x) =
            1 + 2 * eucNormSq (fun l => g l x) := by ring
        rwa [heq] at h2
      have hW_lim : Tendsto (fun j => (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2))
          atTop (𝓝 ((1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 4))) := by
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
        have hrp := ((Real.continuous_rpow_const (by linarith : 0 ≤ (2 - m) / 2)).continuousAt.tendsto).comp hsqrt
        have hpow_eq : (Real.sqrt (1 + 2 * eucNormSq (fun l => g l x))) ^ ((2 - m) / 2) =
            (1 + 2 * eucNormSq (fun l => g l x)) ^ ((2 - m) / 4) := by
          rw [Real.sqrt_eq_rpow, ← rpMul (by linarith [h12g_ge1 x])]; congr 1; ring
        rwa [hpow_eq] at hrp
      exact tConst.mul hW_lim
    have hG_ae : ∀ᵐ x ∂μB, Tendsto (fun j => G_fn j x) atTop (𝓝 (G0_fn x)) := by
      filter_upwards [ae_all_iff.mpr hs_ae] with x hx
      by_cases hx0 : x ∈ ball (n + 2) r0
      · dsimp [G_fn, G0_fn]; simp_rw [indM hx0]
        refine Tendsto.const_mul C_d (tConst.add (tendFsum _ fun l _ => ?_))
        exact (((Real.continuous_rpow_const hm_pos.le).comp continuous_abs).continuousAt.tendsto).comp
          ((hx l).comp hφ_mono.tendsto_atTop)
      · dsimp [G_fn, G0_fn]; simp_rw [indNM hx0]; exact tConst
    have hG_lim : Tendsto (fun j => ∫ x, G_fn j x ∂μB) atTop (𝓝 (∫ x, G0_fn x ∂μB)) := by
      have hGj_eq : ∀ j, ∫ x, G_fn j x ∂μB = C_d * ((volume.real (ball (n + 2) r0)) + (∑ l : Fin (n + 2), ∫ x in ball (n + 2) r0, |g l x| ^ m) + (∑ l : Fin (n + 2), ∫ x in ball (n + 2) r0, |g l (x + hseq j • Pi.single k 1)| ^ m)) := fun j => by
        dsimp [G_fn, μB]
        rw [sIntInd (bMeas r0), Set.inter_eq_self_of_subset_right hr0_sub, intCMul]
        have : IsFiniteMeasure (volume.restrict (ball (n + 2) r0)) := bFin r0
        have hi1 : IntegrableOn (fun _ : RN (n + 2) => (1 : ℝ)) (ball (n + 2) r0) volume := integrable_const (1 : ℝ)
        have hi2 : IntegrableOn (fun y => ∑ l : Fin (n + 2), |g l y| ^ m) (ball (n + 2) r0) volume := intFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub
        have hi3 : IntegrableOn (fun y => ∑ l : Fin (n + 2), |g l (y + hseq j • Pi.single k 1)| ^ m) (ball (n + 2) r0) volume := intFsum _ fun l _ => ((mlpIff hm_pos).mp (hgi_s_r0 j l)).2
        have hi12 : IntegrableOn (fun y => 1 + ∑ l : Fin (n + 2), |g l y| ^ m) (ball (n + 2) r0) volume := hi1.add hi2
        rw [intAdd hi12 hi3, intAdd hi1 hi2, setIntegral_const, smul_eq_mul, mul_one, intgFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub, intgFsum _ fun l _ => ((mlpIff hm_pos).mp (hgi_s_r0 j l)).2]
      have hG0_eq : ∫ x, G0_fn x ∂μB = C_d * ((volume.real (ball (n + 2) r0)) + (∑ l : Fin (n + 2), ∫ x in ball (n + 2) r0, |g l x| ^ m) + (∑ l : Fin (n + 2), ∫ x in ball (n + 2) r0, |g l x| ^ m)) := by
        dsimp [G0_fn, μB]
        rw [sIntInd (bMeas r0), Set.inter_eq_self_of_subset_right hr0_sub, intCMul]
        have : IsFiniteMeasure (volume.restrict (ball (n + 2) r0)) := bFin r0
        have hi1 : IntegrableOn (fun _ : RN (n + 2) => (1 : ℝ)) (ball (n + 2) r0) volume := integrable_const (1 : ℝ)
        have hi2 : IntegrableOn (fun y => ∑ l : Fin (n + 2), |g l y| ^ m) (ball (n + 2) r0) volume := intFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub
        have hi12 : IntegrableOn (fun y => 1 + ∑ l : Fin (n + 2), |g l y| ^ m) (ball (n + 2) r0) volume := hi1.add hi2
        rw [intAdd hi12 hi2, intAdd hi1 hi2, setIntegral_const, smul_eq_mul, mul_one, intgFsum _ fun l _ => (((mlpIff hm_pos).mp (hsol.1.2.1 l)).2).mono_set hr0_sub]
      simp_rw [hGj_eq, hG0_eq]
      exact Tendsto.const_mul C_d (tConst.add (tendFsum _ fun l _ =>
        (hs_norm l r0 hr0 hr01).comp hφ_mono.tendsto_atTop))
    obtain ⟨hq0_sq_int, hq_L2_lim⟩ := genDctL2 hq_meas hq0_meas hG_int hG0_int hG_nn hG0_nn
      hq_dom hq_ae hG_ae hG_lim
    have hq0_lp2 : MemLp q0_fn 2 μB := by
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2eq]; refine (mlpIff (by norm_num : (0 : ℝ) < 2)).mpr ⟨hq0_meas, ?_⟩
      simpa [Real.rpow_two, sq_abs] using hq0_sq_int
    have hqj_lp2 : ∀ j, MemLp (q_fn j) 2 μB := fun j => by
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2eq]; refine (mlpIff (by norm_num : (0 : ℝ) < 2)).mpr ⟨hq_meas j, ?_⟩
      refine (hG_int j).mono' ((hq_meas j).abs.pow_const 2) ((hq_dom j).mono fun x hx => ?_)
      simpa [Real.rpow_two, sq_abs, rnn (sqnn _)] using hx
    have hlhs_eq : ∀ j, (∫ x in unitBall (n + 2), dQ k (hseq j) (g i) x * φ x) =
        ∫ x in unitBall (n + 2), Vfn (φ_sub j) x * q_fn j x := fun j => by
      congr 1; ext x
      by_cases hx : x ∈ ball (n + 2) r0
      · dsimp [Vfn, q_fn]
        rw [hζ_one x hx, one_pow, one_mul]
        have hW_c : (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((m - 2) / 2) * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2) = 1 := by
          rw [← rpAdd (Wp_pos _ _)]
          have : (m - 2) / 2 + (2 - m) / 2 = 0 := by ring
          rw [this, Real.rpow_zero]
        calc
          dQ k (hseq j) (g i) x * φ x
            = dQ k (hseq j) (g i) x * φ x * 1 := (mul_one _).symm
          _ = dQ k (hseq j) (g i) x * φ x * ((Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((m - 2) / 2) * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2)) := by rw [hW_c]
          _ = (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((m - 2) / 2) * dQ k (hseq j) (g i) x * (φ x * (Wp (fun l => g l x) (fun l => g l (x + hseq j • Pi.single k 1))) ^ ((2 - m) / 2)) := by ring
      · simp [q_fn, hφ_out_r0 x hx]
    have hrhs_eq : (∫ x in unitBall (n + 2), hij x * φ x) =
        @inner ℝ (Lp ℝ 2 μB) _ Vlim (hq0_lp2.toLp q0_fn) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hq0_lp2.coeFn_toLp] with x hx
      rw [hx]; simp only [hij, q0_fn, Vrep, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hlhs_eq]
    rw [hrhs_eq]
    have hsplit : ∀ j, (∫ x in unitBall (n + 2), Vfn (φ_sub j) x * q_fn j x) =
        (∫ x in unitBall (n + 2), Vfn (φ_sub j) x * (q_fn j x - q0_fn x)) +
        @inner ℝ (Lp ℝ 2 μB) _ (Vlp (φ_sub j)) (hq0_lp2.toLp q0_fn) := fun j => by
      have hinner_eq : @inner ℝ (Lp ℝ 2 μB) _ (Vlp (φ_sub j)) (hq0_lp2.toLp q0_fn) =
          ∫ x in unitBall (n + 2), Vfn (φ_sub j) x * q0_fn x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hV_memLp (φ_sub j)).1.coeFn_toLp, hq0_lp2.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
      rw [hinner_eq]
      have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hV_sq : Integrable (fun x => |Vfn (φ_sub j) x| ^ (2 : ℝ)) μB := by
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        exact ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp (h2eq ▸ (hV_memLp (φ_sub j)).1)).2
      have hq0_sq' : Integrable (fun x => |q0_fn x| ^ (2 : ℝ)) μB := by
        simpa [Real.rpow_two, sq_abs] using hq0_sq_int
      have hqdiff_sq : Integrable (fun x => |q_fn j x - q0_fn x| ^ (2 : ℝ)) μB := by
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        exact ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp
          (by rw [← h2eq]; exact (hqj_lp2 j).sub hq0_lp2)).2
      have hiA : Integrable (fun x => Vfn (φ_sub j) x * (q_fn j x - q0_fn x)) μB := (intHolder h22 (hV_memLp (φ_sub j)).1.aestronglyMeasurable
          ((hq_meas j).sub hq0_meas) hV_sq hqdiff_sq).1
      have hiB : Integrable (fun x => Vfn (φ_sub j) x * q0_fn x) μB := (intHolder h22 (hV_memLp (φ_sub j)).1.aestronglyMeasurable
          hq0_meas hV_sq hq0_sq').1
      rw [← intAdd hiA hiB]
      congr 1; ext x; ring
    simp_rw [hsplit]
    have hterm1 : Tendsto (fun j => ∫ x in unitBall (n + 2), Vfn (φ_sub j) x * (q_fn j x - q0_fn x)) atTop (𝓝 0) := by
      have hbound_lim : Tendsto (fun j => Real.sqrt C * Real.sqrt (∫ x in unitBall (n + 2), (q_fn j x - q0_fn x) ^ 2))
          atTop (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hq_L2_lim).const_mul (Real.sqrt C)
      refine squeeze_zero_norm (fun j => ?_) hbound_lim
      have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hV_sq : Integrable (fun x => |Vfn (φ_sub j) x| ^ (2 : ℝ)) μB := by
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        exact ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp (h2eq ▸ (hV_memLp (φ_sub j)).1)).2
      have hqdiff_sq : Integrable (fun x => |q_fn j x - q0_fn x| ^ (2 : ℝ)) μB := by
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        exact ((mlpIff (by norm_num : (0 : ℝ) < 2)).mp
          (by rw [← h2eq]; exact (hqj_lp2 j).sub hq0_lp2)).2
      have hh := (intHolder h22 (hV_memLp (φ_sub j)).1.aestronglyMeasurable
        ((hq_meas j).sub hq0_meas) hV_sq hqdiff_sq).2
      have h1 : ‖∫ x in unitBall (n + 2), Vfn (φ_sub j) x * (q_fn j x - q0_fn x)‖ ≤ ∫ x in unitBall (n + 2), |Vfn (φ_sub j) x * (q_fn j x - q0_fn x)| := by
        simpa [rnabs] using norm_integral_le_integral_norm (fun x => Vfn (φ_sub j) x * (q_fn j x - q0_fn x))
      refine h1.trans (hh.trans ?_)
      simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
      exact mlmr (Real.sqrt_le_sqrt (hV_memLp (φ_sub j)).2) (Real.sqrt_nonneg _)
    have hterm2 := hV_weak (hq0_lp2.toLp q0_fn)
    simpa using hterm1.add hterm2
  have hlim2 : Tendsto (fun j => ∫ x in unitBall (n + 2), dQ k (hseq j) (g i) x * φ x)
      atTop (𝓝 (- ∫ x in unitBall (n + 2), g i x * fderiv ℝ φ x (Pi.single k 1))) := by
    have hφ'_cd := cdFd1 hφ.1 k
    have hφ'_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single k 1)) := hcsSub hφ.2.1 ((subTs _).trans (tsFd1Sub φ k))
    obtain ⟨Mφ'0, hMφ'0⟩ := hφ'_cs.exists_bound_of_continuousOn hφ'_cd.continuous.continuousOn
    let Mφ' : ℝ := max Mφ'0 0
    have hMφ'_bd : ∀ x, |fderiv ℝ φ x (Pi.single k 1)| ≤ Mφ' := fun x => by
      by_cases hx : x ∈ tsupport (fun y => fderiv ℝ φ y (Pi.single k 1))
      · exact (rnabs _ ▸ hMφ'0 x hx).trans (le_max_left _ _)
      · have h0 : fderiv ℝ φ x (Pi.single k 1) = 0 := by by_contra hne; exact hx (subTs _ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    have hm_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_one]; exact ofRLe hm1.le
    have hgi_int : Integrable (g i) μB := (hsol.1.2.1 i).integrable hm_one
    have hrew_ibp : ∀ j : ℕ, (∫ x in unitBall (n + 2), dQ k (hseq j) (g i) x * φ x) =
        ∫ x in unitBall (n + 2), g i x * (- dQ k (-hseq j) φ x) := fun j => by
      have hr0_h : r0 + |hseq j| < 1 := by
        have := (hs_props (φ_sub j)).2; dsimp [h_max, r1, r2] at this; linarith
      have hi1 : IntegrableOn (fun x => g i (x + hseq j • Pi.single k 1) * φ x) (unitBall (n + 2)) volume := by
        have h1 : MemLp ((unitBall (n + 2)).indicator (g i)) (ENNReal.ofReal m) volume := (memLp_indicator_iff_restrict (uBMeas _)).mpr (hsol.1.2.1 i)
        have htr : MemLp (fun x => (unitBall (n + 2)).indicator (g i) (x + hseq j • Pi.single k 1)) (ENNReal.ofReal m) volume := (mlpIff hm_pos).mpr ⟨h1.aestronglyMeasurable.comp_add_right _, (((mlpIff hm_pos).mp h1).2).comp_add_right _⟩
        have htr_r0 : IntegrableOn (fun x => g i (x + hseq j • Pi.single k 1)) (ball (n + 2) r0) volume := by
          have : IsFiniteMeasure (volume.restrict (ball (n + 2) r0)) := bFin r0
          refine ((htr.restrict (ball (n + 2) r0)).integrable hm_one).congr_ae ?_
          filter_upwards [ae_restrict_mem (bMeas r0)] with x hx
          have hxe : x + hseq j • Pi.single k (1 : ℝ) ∈ unitBall (n + 2) := by
            rw [← b1Eq, memB zero_le_one]
            have h1' : eucNorm x < r0 := (memB hr0.le).mp hx
            have he1 : eucNorm (hseq j • Pi.single k (1 : ℝ)) = |hseq j| := by
              rw [eN_smul, eN_single, mul_one]
            calc
              eucNorm (x + hseq j • Pi.single k 1) ≤ eucNorm x + eucNorm (hseq j • Pi.single k 1) := eN_add _ _
              _ < r0 + |hseq j| := by rw [he1]; linarith
              _ < 1 := hr0_h
          exact indM hxe (g i)
        have hmul : IntegrableOn (fun x => g i (x + hseq j • Pi.single k 1) * φ x) (ball (n + 2) r0) volume := (htr_r0.norm.const_mul Mφ).mono' (htr_r0.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
            (aeAll _ fun x => by
              rw [rnabs, abs_mul, mul_comm]; exact mlmr (hMφ_bd x) (abnn _))
        have heq : (fun x => g i (x + hseq j • Pi.single k 1) * φ x) =
            (ball (n + 2) r0).indicator (fun x => g i (x + hseq j • Pi.single k 1) * φ x) := by
          ext x; by_cases hx : x ∈ ball (n + 2) r0
          · rw [indM hx]
          · rw [indNM hx, hφ_out_r0 x hx, mul_zero]
        rw [heq]; exact (hmul.integrable_indicator (bMeas r0)).integrableOn
      have hi2 : IntegrableOn (fun x => g i x * φ x) (unitBall (n + 2)) volume := (hgi_int.norm.const_mul Mφ).mono' ((hsol.1.2.1 i).aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
          (aeAll _ fun x => by
            rw [rnabs, abs_mul, mul_comm]; exact mlmr (hMφ_bd x) (abnn _))
      exact (intDIbp hr0 hr0_h k hφ_out_r0 hi1 hi2).symm
    simp_rw [hrew_ibp]
    rw [← integral_neg]
    refine tendsto_integral_of_dominated_convergence (fun x => Mφ' * |g i x|)
      (fun j => (hsol.1.2.1 i).aestronglyMeasurable.mul
        ((((hφ.1.continuous.comp (contId.add contC)).sub hφ.1.continuous).div_const (-hseq j)).neg).aestronglyMeasurable)
      (hgi_int.abs.const_mul Mφ') (fun j => aeAll _ fun x => ?_) (aeAll _ fun x => ?_)
    · rw [rnabs, abs_mul, abs_neg]
      have hlip : |dQ k (-hseq j) φ x| ≤ Mφ' := by
        let γ : ℝ → ℝ := fun t => φ (x + t • Pi.single k 1)
        have hγ_d : ∀ t : ℝ, HasDerivAt γ (fderiv ℝ φ (x + t • Pi.single k 1) (Pi.single k 1)) t := fun t => by
          have h1 : HasDerivAt (fun s : ℝ => x + s • Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) t := by
            simpa using ((hasDerivAt_id t).smul_const (Pi.single k (1 : ℝ))).const_add x
          exact (hφ.1.differentiable (by simp) (x + t • Pi.single k 1)).hasFDerivAt.comp_hasDerivAt t h1
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun t _ => (hγ_d t).differentiableAt)
          (fun t _ => by rw [(hγ_d t).deriv, rnabs]; exact hMφ'_bd _)
          convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-hseq j))
        simp only [γ, zero_smul, add_zero, sub_zero, rnabs, abs_neg] at hmvt
        dsimp [dQ]
        rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr (hs_props (φ_sub j)).1)]
        exact hmvt
      calc
        |g i x| * |dQ k (-hseq j) φ x| ≤ |g i x| * Mφ' := mlml hlip (abnn _)
        _ = Mφ' * |g i x| := mul_comm _ _
    · have hderiv : HasDerivAt (fun t : ℝ => φ (x + t • Pi.single k 1)) (fderiv ℝ φ x (Pi.single k 1)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x
        have h0 : x + (0 : ℝ) • Pi.single k (1 : ℝ) = x := by simp
        have h2 := (hφ.1.differentiable (by simp) (x + (0 : ℝ) • Pi.single k 1)).hasFDerivAt.comp_hasDerivAt 0 h1
        rwa [h0] at h2
      have hslope : Tendsto (fun t : ℝ => (φ (x + t • Pi.single k 1) - φ x) / t) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ φ x (Pi.single k 1))) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun t => by simp [slope_def_field]
      have hseq_ne : Tendsto (fun j => -hseq j) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨by simpa using hseq_lim.neg, Eventually.of_forall fun j => neg_ne_zero.mpr (hs_props (φ_sub j)).1⟩
      have hdq_lim : Tendsto (fun j => - dQ k (-hseq j) φ x) atTop (𝓝 (- fderiv ℝ φ x (Pi.single k 1))) := (hslope.comp hseq_ne).neg
      simpa [mul_neg] using tConst.mul hdq_lim
  exact tendsto_nhds_unique hlim1 hlim2

private lemma globWHess {n : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    {u : RN (n + 2) → ℝ} {g : Fin (n + 2) → RN (n + 2) → ℝ}
    (hsol : IsWeakSol (n + 2) m u g) :
    ∃ (h : Fin (n + 2) → Fin (n + 2) → RN (n + 2) → ℝ), (∀ (i j : Fin (n + 2)) (K : Set (RN (n + 2))), IsCompact K → K ⊆ unitBall (n + 2) → IntegrableOn (h i j) K volume) ∧ (∀ i j : Fin (n + 2), HasWeakPartialBall (g i) (h i j) j) ∧
      (∀ (K : Set (RN (n + 2))), IsCompact K → K ⊆ unitBall (n + 2) → IntegrableOn
          (fun x =>
            (1 + eucNorm (fun i => g i x)) ^ (m - 2) * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (h i j x) ^ 2)
          K volume) := by
  let R : ℕ → ℝ := fun N => 1 - 1 / ((N : ℝ) + 2)
  have hR_pos : ∀ N, 0 < R N := fun N => by
    dsimp [R]; have : 1 / ((N : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    linarith
  have hR_lt1 : ∀ N, R N < 1 := fun N => by dsimp [R]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  have hR_mono : Monotone R := fun a b hab => by
    dsimp [R]
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    linarith
  have hR_exhaust : ∀ r : ℝ, r < 1 → ∃ N : ℕ, r < R N := fun r hr => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    refine ⟨N, ?_⟩
    dsimp [R]
    have h1 : 1 / ((N : ℝ) + 2) < 1 - r := by
      rw [div_lt_iff₀ (by positivity)]
      have hpos : 0 < 1 - r := by linarith
      have h2 := (div_lt_iff₀ hpos).mp hN
      nlinarith
    linarith
  have hex_loc : ∀ (N : ℕ) (i j : Fin (n + 2)), ∃ hij : RN (n + 2) → ℝ, IntegrableOn hij (ball (n + 2) (R N)) volume ∧ IntegrableOn (fun x => (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (hij x) ^ 2)
          (ball (n + 2) (R N)) volume ∧
        (∀ φ : RN (n + 2) → ℝ, IsBallTestFun (n + 2) φ → tsupport φ ⊆ ball (n + 2) (R N) → ∫ x in unitBall (n + 2), hij x * φ x =
            - ∫ x in unitBall (n + 2), g i x * fderiv ℝ φ x (Pi.single j 1)) :=
    fun N i j => locWHess hm1 hm2 (hR_pos N) (hR_lt1 N) hsol i j
  choose h_loc h_loc_L1 h_loc_wL2 h_loc_wd using hex_loc
  have hcompat : ∀ (i j : Fin (n + 2)) (N1 N2 : ℕ), N1 ≤ N2 → ∀ᵐ x ∂(volume.restrict (ball (n + 2) (R N1))), h_loc N1 i j x = h_loc N2 i j x := by
    intro i j N1 N2 hle
    have hsub : ball (n + 2) (R N1) ⊆ ball (n + 2) (R N2) := bMono (hR_pos N1).le (hR_mono hle)
    have hsub1 : ball (n + 2) (R N1) ⊆ unitBall (n + 2) := by
      rw [← b1Eq]; exact bMono (hR_pos N1).le (hR_lt1 N1).le
    have hdiff_int : IntegrableOn (fun x => h_loc N1 i j x - h_loc N2 i j x) (ball (n + 2) (R N1)) volume := (h_loc_L1 N1 i j).sub ((h_loc_L1 N2 i j).mono_set hsub)
    have hzero : ∀ᵐ x ∂(volume.restrict (ball (n + 2) (R N1))), h_loc N1 i j x - h_loc N2 i j x = 0 := by
      refine aeZeroBall hdiff_int fun φ hφ_cd hφ_cs hφ_ts => ?_
      have hφ_ball : IsBallTestFun (n + 2) φ := ⟨hφ_cd, hφ_cs, hφ_ts.trans hsub1⟩
      have h1 := h_loc_wd N1 i j φ hφ_ball hφ_ts
      have h2 := h_loc_wd N2 i j φ hφ_ball (hφ_ts.trans hsub)
      have hφ_out : ∀ x, x ∉ ball (n + 2) (R N1) → φ x = 0 := fun x hx => by
        by_contra hne; exact hx (hφ_ts (subTs φ hne))
      have hres_eq : ∀ f : RN (n + 2) → ℝ, (∫ x in ball (n + 2) (R N1), f x * φ x) = ∫ x in unitBall (n + 2), f x * φ x := fun f => by
        rw [← intInd (bMeas (R N1)), ← intInd (uBMeas _)]
        congr 1; ext x; by_cases hx : x ∈ ball (n + 2) (R N1)
        · rw [indM hx, indM (hsub1 hx)]
        · by_cases hx1 : x ∈ unitBall (n + 2) <;> simp [hx, hx1, hφ_out x hx]
      obtain ⟨M0, hM0⟩ := hφ_cs.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      have hmul_int : ∀ f : RN (n + 2) → ℝ, IntegrableOn f (ball (n + 2) (R N1)) volume → IntegrableOn (fun x => f x * φ x) (ball (n + 2) (R N1)) volume := fun f hf =>
        (hf.norm.const_mul (max M0 0)).mono' (hf.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
          (aeAll _ fun x => by
            rw [rnabs, abs_mul, mul_comm]; refine mlmr ?_ (abnn _)
            by_cases hx : x ∈ tsupport φ
            · exact (rnabs _ ▸ hM0 x hx).trans (le_max_left _ _)
            · have h0 : φ x = 0 := by by_contra hne; exact hx (subTs φ hne)
              rw [h0, abs_zero]; exact le_max_right _ _)
      have hrew : (fun x => (h_loc N1 i j x - h_loc N2 i j x) * φ x) =
          fun x => h_loc N1 i j x * φ x - h_loc N2 i j x * φ x := by ext x; ring
      rw [hrew, intSub (hmul_int _ (h_loc_L1 N1 i j)) (hmul_int _ ((h_loc_L1 N2 i j).mono_set hsub)), hres_eq, hres_eq, h1, h2, sub_self]
    filter_upwards [hzero] with x hx
    linarith
  have hex_N : ∀ x ∈ unitBall (n + 2), ∃ N : ℕ, x ∈ ball (n + 2) (R N) := fun x hx => by
    rw [← b1Eq, memB zero_le_one] at hx
    obtain ⟨N, hN⟩ := hR_exhaust (eucNorm x) hx
    exact ⟨N, (memB (hR_pos N).le).mpr hN⟩
  classical
  let h : Fin (n + 2) → Fin (n + 2) → RN (n + 2) → ℝ := fun i j x =>
    if hx : x ∈ unitBall (n + 2) then h_loc (Nat.find (hex_N x hx)) i j x else 0
  have hh_ae_eq : ∀ (i j : Fin (n + 2)) (M : ℕ), ∀ᵐ x ∂(volume.restrict (ball (n + 2) (R M))), h i j x = h_loc M i j x := by
    intro i j M
    have hall : ∀ᵐ x ∂(volume.restrict (ball (n + 2) (R M))), ∀ N : ℕ, N ≤ M → x ∈ ball (n + 2) (R N) → h_loc N i j x = h_loc M i j x := by
      rw [ae_all_iff]
      intro N
      by_cases hNM : N ≤ M
      · have hcompat_N := hcompat i j N M hNM
        have hsub : ball (n + 2) (R N) ⊆ ball (n + 2) (R M) := bMono (hR_pos N).le (hR_mono hNM)
        rw [ae_restrict_iff' (bMeas (R M))]
        rw [ae_restrict_iff' (bMeas (R N))] at hcompat_N
        filter_upwards [hcompat_N] with x hx _ _ hxN
        exact hx hxN
      · exact aeAll _ fun _ hle => absurd hle hNM
    have hM_sub : ball (n + 2) (R M) ⊆ unitBall (n + 2) := by
      rw [← b1Eq]; exact bMono (hR_pos M).le (hR_lt1 M).le
    filter_upwards [hall, ae_restrict_mem (bMeas (R M))] with x hx hxM
    have hx1 : x ∈ unitBall (n + 2) := hM_sub hxM
    dsimp [h]; rw [dif_pos hx1]
    exact hx (Nat.find (hex_N x hx1)) (Nat.find_min' (hex_N x hx1) hxM) (Nat.find_spec (hex_N x hx1))
  refine ⟨h, ?_, ?_, ?_⟩
  · -- 1. IntegrableOn (h i j) K volume for every compact K ⊆ unitBall
    intro i j K hK hK_sub
    obtain ⟨r, hr0, hr1, hKr⟩ := compact_subset_ball hK hK_sub
    obtain ⟨M, hM⟩ := hR_exhaust r hr1
    have hK_M : K ⊆ ball (n + 2) (R M) := hKr.trans (bMono hr0.le hM.le)
    exact ((h_loc_L1 M i j).congr (Filter.EventuallyEq.symm (hh_ae_eq i j M))).mono_set hK_M
  · -- 2. HasWeakPartialBall (g i) (h i j) j
    intro i j φ hφ
    obtain ⟨r, hr0, hr1, hφ_r⟩ := compact_subset_ball hφ.2.1 hφ.2.2
    obtain ⟨M, hM⟩ := hR_exhaust r hr1
    have hφ_M : tsupport φ ⊆ ball (n + 2) (R M) := hφ_r.trans (bMono hr0.le hM.le)
    have hM_sub : ball (n + 2) (R M) ⊆ unitBall (n + 2) := by
      rw [← b1Eq]; exact bMono (hR_pos M).le (hR_lt1 M).le
    have hφ_out : ∀ x, x ∉ ball (n + 2) (R M) → φ x = 0 := fun x hx => by
      by_contra hne; exact hx (hφ_M (subTs φ hne))
    have hres_eq : ∀ f : RN (n + 2) → ℝ, (∫ x in unitBall (n + 2), f x * φ x) = ∫ x in ball (n + 2) (R M), f x * φ x := fun f => by
      rw [← intInd (uBMeas _), ← intInd (bMeas (R M))]
      congr 1; ext x; by_cases hx : x ∈ ball (n + 2) (R M)
      · rw [indM hx, indM (hM_sub hx)]
      · by_cases hx1 : x ∈ unitBall (n + 2) <;> simp [hx, hx1, hφ_out x hx]
    rw [hres_eq (h i j)]
    have hcongr : (∫ x in ball (n + 2) (R M), h i j x * φ x) = ∫ x in ball (n + 2) (R M), h_loc M i j x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hh_ae_eq i j M] with x hx; rw [hx]
    rw [hcongr, ← hres_eq (h_loc M i j), h_loc_wd M i j φ hφ hφ_M]
  · -- 3. Weighted Hessian integrability on every compact K ⊆ unitBall
    intro K hK hK_sub
    obtain ⟨r, hr0, hr1, hKr⟩ := compact_subset_ball hK hK_sub
    obtain ⟨M, hM⟩ := hR_exhaust r hr1
    have hK_M : K ⊆ ball (n + 2) (R M) := hKr.trans (bMono hr0.le hM.le)
    have hsum_int : IntegrableOn
        (fun x => ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (h i j x) ^ 2)
        (ball (n + 2) (R M)) volume := by
      refine intFsum _ fun i _ => intFsum _ fun j _ => ?_
      refine (h_loc_wL2 M i j).congr ?_
      filter_upwards [hh_ae_eq i j M] with x hx; rw [hx]
    have hrew : (fun x => (1 + eucNorm (fun i => g i x)) ^ (m - 2) * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (h i j x) ^ 2) =
        fun x => ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (1 + eucNorm (fun l => g l x)) ^ (m - 2) * (h i j x) ^ 2 := by
      ext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hrew]
    exact hsum_int.mono_set hK_M

end OMA.P_mo_346838

/-! ### Section 6: Final Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_346838.main := by
  intro n hn m hm1 hm2 u g hsol
  match n with
  | 0 => omega
  | 1 => exact OMA.P_mo_346838.caseN1 hm1 hm2 hsol
  | n' + 2 => exact OMA.P_mo_346838.globWHess hm1 hm2 hsol
