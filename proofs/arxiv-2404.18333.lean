import OMAStatements.S_arxiv_2404_18333
import Mathlib

-- Credit: @ywb10150011
/-!
# Global H² regularity of stationary full-gradient Bingham flow under perfect slip

Fukao and Kashiwabara, arXiv 2404.18333, constant yield stress.
Lean problem statement by @samuelmichelich.

A linear resolvent preserves the divergence constraint and supplies admissible
competitors. Its metric has large tangential eigenvalues and normal eigenvalue one.
The second derivative estimate comes from testing the original variational
inequality, with a normalized stress in the convexity estimate.

The main boundary term is treated by an alternating differential form. The two
tangential corrections in this form allow us to estimate its exterior
derivative with coefficient one on the normal dissipation. We work with all
projected coordinate directions, so no choice of a global tangent basis is needed.
The boundary calculations use thin layers and weak derivatives throughout.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
noncomputable section

namespace Bingham
open OMA.S_arxiv_2404_18333
variable {d : ℕ} {Ω : Set (Space d)}

/-! ## Transposition, strong approximation and the variational comparison -/

abbrev vol (Ω : Set (Space d)) : Measure (Space d) := volume.restrict Ω
abbrev Sq (Ω : Set (Space d)) := Lp ℝ 2 (vol Ω)
abbrev Tests (op : IsOpen Ω) := TestFunction (⟨Ω,op⟩ : TopologicalSpace.Opens (Space d)) ℝ ⊤

def diffT (op : IsOpen Ω) (i : Fin d) : Tests op →L[ℝ] Tests op :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)

lemma diffT_eq (op : IsOpen Ω) (i : Fin d) (φ : Tests op) :
    ⇑(diffT op i φ) = coordinateDerivative i φ := by
  funext x
  rw [diffT, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ le_top]
  rfl

lemma test_mem {op : IsOpen Ω} (φ : Tests op) : MemLp φ 2 (vol Ω) :=
  (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
     MemLp φ 2 volume).restrict Ω

def testL (op : IsOpen Ω) : Tests op →ₗ[ℝ] Sq Ω where
  toFun φ := (test_mem φ).toLp φ
  map_add' φ ψ := by
    change _ = (test_mem φ).toLp φ + (test_mem ψ).toLp ψ
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c φ := by
    change _ = c • (test_mem φ).toLp φ
    rw [← MemLp.toLp_const_smul]
    rfl

lemma pair_test {op : IsOpen Ω} (v : Sq Ω) (φ : Tests op) :
    ⟪v, testL op φ⟫ = ∫ x in Ω, v x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_mem φ).coeFn_toLp] with x hx
  rw [Real.inner_apply]
  exact congrArg (fun a => v x * a) hx

lemma pair_mem {op : IsOpen Ω} {f : Space d → ℝ} (hf : MemLp f 2 (vol Ω)) (φ : Tests op) :
    ⟪hf.toLp f, testL op φ⟫ = ∫ x in Ω, f x * φ x := by
  rw [pair_test]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Quantitative Hahn–Banach factorization on the range of a test operator. -/
lemma extend_range {V Y : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : V →ₗ[ℝ] Y) (b : V →ₗ[ℝ] ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ v, ‖b v‖ ≤ C * ‖A v‖) :
    ∃ T : Y →L[ℝ] ℝ, ‖T‖ ≤ C ∧ ∀ v, T (A v) = b v := by
  obtain ⟨i, hi⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hi' (y : LinearMap.range A) : A (i y) = (y : Y) :=
    congrArg Subtype.val (show A.rangeRestrict (i y) = y from LinearMap.congr_fun hi y)
  have hbi (y : LinearMap.range A) : ‖b.comp i y‖ ≤ C * ‖y‖ := by
    simpa only [LinearMap.comp_apply, hi', Submodule.coe_norm] using hb (i y)
  let S := (b.comp i).mkContinuous C hbi
  obtain ⟨T, hT, hnorm⟩ := exists_extension_norm_eq (LinearMap.range A) S
  refine ⟨T, hnorm.trans_le (S.opNorm_le_bound hc hbi), ?_⟩
  intro v
  let y := A.rangeRestrict v
  change T (y : Y) = b v
  rw [hT y]
  change b (i y) = b v
  have h := hb (i y - v)
  rw [map_sub, map_sub, hi', show (y : Y) = A v from rfl, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Riesz representation applied only on compactly supported tests. -/
theorem derivative_of_bound {v : Space d → ℝ} (op : IsOpen Ω)
    (hv : MemLp v 2 (vol Ω)) (i : Fin d) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ φ : Tests op, ‖⟪hv.toLp v, testL op (diffT op i φ)⟫‖ ≤ C * ‖testL op φ‖) :
    ∃ w : Space d → ℝ, MemLp w 2 (vol Ω) ∧ IsWeakPartial Ω i v w := by
  let b : Tests op →ₗ[ℝ] ℝ :=
    (innerSL ℝ (hv.toLp v)).toLinearMap.comp ((testL op).comp (diffT op i).toLinearMap)
  obtain ⟨T,_,hT⟩ := extend_range (testL op) (-b) hc
    (fun φ => by rw [LinearMap.neg_apply, norm_neg]; exact hb φ)
  let w := (InnerProductSpace.toDual ℝ (Sq Ω)).symm T
  refine ⟨w, Lp.memLp w, ?_⟩
  intro φ hφ hφc hφs
  let ψ : Tests op := ⟨φ,hφ,hφc,hφs⟩
  have he : ⟪w, testL op ψ⟫ = -⟪hv.toLp v, testL op (diffT op i ψ)⟫ :=
    InnerProductSpace.toDual_symm_apply.trans (hT ψ)
  rw [pair_test, pair_mem, diffT_eq] at he
  exact (neg_eq_iff_eq_neg.mpr he).symm

lemma sq_integral {f : Space d → ℝ} (hf : MemLp f 2 (vol Ω)) :
    (∫ x in Ω, f x ^ 2) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, sq]

lemma weakPair {v w : Space d → ℝ} (op : IsOpen Ω)
    (hv : MemLp v 2 (vol Ω)) (hw : MemLp w 2 (vol Ω))
    {i : Fin d} (h : IsWeakPartial Ω i v w) (φ : Tests op) :
    ⟪hv.toLp v, testL op (diffT op i φ)⟫ = - ⟪hw.toLp w, testL op φ⟫ := by
  rw [pair_mem,pair_mem,diffT_eq]
  exact h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

/-- Derivatives survive a strong L² approximation with bounded derivatives.
The limit and every approximation are explicitly required to lie in L². -/
theorem weakLimit {v : Space d → ℝ} (op : IsOpen Ω)
    (hv : MemLp v 2 (vol Ω)) (i : Fin d) {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ a b : Space d → ℝ,
      MemLp a 2 (vol Ω) ∧ MemLp b 2 (vol Ω) ∧ IsWeakPartial Ω i a b ∧
      (∫ x in Ω, (v x - a x)^2) ≤ δ ∧ (∫ x in Ω, (b x)^2) ≤ C) :
    ∃ w : Space d → ℝ, MemLp w 2 (vol Ω) ∧ IsWeakPartial Ω i v w := by
  refine derivative_of_bound op hv i (Real.sqrt_nonneg C) fun φ => ?_
  let t := testL op (diffT op i φ)
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := ε / (1 + ‖t‖)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a,b,a2,b2,ab,h1,h2⟩ := ha (r^2) (by positivity)
  have h3 : ‖hv.toLp v - a2.toLp a‖ ≤ r := by
    rw [← MemLp.toLp_sub]
    change (∫ x in Ω, ((v-a) x)^2) ≤ _ at h1
    rw [sq_integral (hv.sub a2)] at h1
    nlinarith [norm_nonneg ((hv.sub a2).toLp (v-a))]
  rw [sq_integral b2] at h2
  have h4 := (Real.le_sqrt (norm_nonneg _) hc).2 h2
  have et : r * ‖t‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (show ‖t‖ ≤ 1 + ‖t‖ by linarith) hr.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  calc
    _ = ‖⟪a2.toLp a,t⟫ + ⟪hv.toLp v - a2.toLp a,t⟫‖ := by
      rw [inner_sub_left,add_sub_cancel]
    _ ≤ ‖⟪a2.toLp a,t⟫‖ + ‖⟪hv.toLp v - a2.toLp a,t⟫‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · unfold t
        rw [weakPair op a2 b2 ab, norm_neg]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      · exact (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans et)

def SecondBound (Ω : Set (Space d)) (A : Gradient d) (C : ℝ) : Prop :=
  ∀ i j k : Fin d, ∃ b : Space d → ℝ, MemLp b 2 (vol Ω) ∧
    IsWeakPartial Ω k (fun x => A x i j) b ∧ (∫ x in Ω, (b x)^2) ≤ C

def Regular (Ω : Set (Space d)) (D : Gradient d) : Prop :=
  ∀ i j k : Fin d, ∃ w : Space d → ℝ, MemLp w 2 (vol Ω) ∧
    IsWeakPartial Ω k (fun x => D x i j) w

lemma close_approx (op : IsOpen Ω) {u : Field d} {D : Gradient d}
    (hu : IsH1WithGradient Ω u D)
    {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ (v : Field d) (A : Gradient d),
       IsH1WithGradient Ω v A ∧ SecondBound Ω A C ∧
       ∀ i j, (∫ x in Ω, (D x i j - A x i j)^2) ≤ δ) :
    Regular Ω D := by
  intro i j k
  refine weakLimit op (hu.2 i j).1 k hc fun δ hδ => ?_
  obtain ⟨v,A,hv,H,he⟩ := ha δ hδ
  obtain ⟨b,b2,db,hb⟩ := H i j k
  exact ⟨_,b,(hv.2 i j).1,b2,db,he i j,hb⟩

abbrev Mat (d : ℕ) := Fin d → Fin d → ℝ
def pair (A B : Mat d) : ℝ := ∑ i, ∑ j, A i j * B i j
def rad (ε : ℝ) (A : Mat d) := Real.sqrt (pair A A + ε^2)
def stress (ε : ℝ) (A : Mat d) : Mat d := fun i j => A i j / rad ε A
def SqMat (Ω : Set (Space d)) (A : Gradient d) : Prop :=
  ∀ i j, MemLp (fun x => A x i j) 2 (vol Ω)

lemma sqMat_H1 {v : Field d} {A : Gradient d} (h : IsH1WithGradient Ω v A) :
    SqMat Ω A := fun i j => (h.2 i j).1

lemma pair_pos (A : Mat d) : 0 ≤ pair A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma norm_sq (A : Mat d) : frobeniusNorm A ^ 2 = pair A A := by
  unfold frobeniusNorm
  rw [Real.sq_sqrt (by positivity)]
  simp only [pair, sq]

lemma entry_bound (A : Mat d) (i j : Fin d) : |A i j| ≤ frobeniusNorm A := by
  have e : A i j ^ 2 ≤ ∑ l, ∑ k, A l k ^ 2 := by
    calc
      _ ≤ ∑ k, A i k ^ 2 := Finset.single_le_sum
        (f := fun k => A i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun l => ∑ k, A l k ^ 2)
        (fun l _ => by positivity) (Finset.mem_univ i)
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt e)

lemma frob_le_rad (ε : ℝ) (A : Mat d) : frobeniusNorm A ≤ rad ε A := by
  apply (Real.le_sqrt (show 0 ≤ frobeniusNorm A from Real.sqrt_nonneg _) (add_nonneg (pair_pos A) (sq_nonneg ε))).2
  rw [norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma eps_le_rad {ε : ℝ} (h : 0 ≤ ε) (A : Mat d) : ε ≤ rad ε A :=
  (Real.le_sqrt h (add_nonneg (pair_pos A) (sq_nonneg ε))).2 (le_add_of_nonneg_left (pair_pos A))

lemma pair_le (A B : Mat d) : pair A B ≤ frobeniusNorm A * frobeniusNorm B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun v => A v.1 v.2) (fun v => B v.1 v.2)
  simpa only [Fintype.sum_prod_type, pair, frobeniusNorm] using h

lemma pair_stress (ε : ℝ) (A B : Mat d) :
    pair (stress ε A) B = pair A B / rad ε A := by
  simp only [pair, stress, div_mul_eq_mul_div, Finset.sum_div]

lemma stress_le {ε : ℝ} (h : 0 < ε) (A B : Mat d) :
    pair (stress ε A) B ≤ frobeniusNorm B := by
  rw [pair_stress, div_le_iff₀ (h.trans_le (eps_le_rad h.le A)),mul_comm]
  exact (pair_le A B).trans
    (mul_le_mul_of_nonneg_right (frob_le_rad ε A) (Real.sqrt_nonneg _))

lemma stress_lower {ε : ℝ} (h : 0 < ε) (A : Mat d) :
    frobeniusNorm A ≤ pair (stress ε A) A + ε := by
  have he := eps_le_rad h.le A
  have eq : rad ε A ^ 2 = pair A A + ε^2 := Real.sq_sqrt (add_nonneg (pair_pos _) (sq_nonneg _))
  refine (frob_le_rad ε A).trans ?_
  rw [pair_stress,← sub_le_iff_le_add, le_div_iff₀ (h.trans_le he)]
  nlinarith

lemma stress_compare {ε : ℝ} (h : 0 < ε) (A D B : Mat d)
    (he : ∀ i j, D i j - A i j = ε * B i j) :
    ε * pair (stress ε A) B - ε ≤ frobeniusNorm D - frobeniusNorm A := by
  have eq : pair (stress ε A) D - pair (stress ε A) A = ε * pair (stress ε A) B := by
    simp only [pair, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub, he]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [stress_lower h A, stress_le h A D]

lemma int_pair {A B : Gradient d} (ha : SqMat Ω A) (hb : SqMat Ω B) :
    Integrable (fun x => pair (A x) (B x)) (vol Ω) := by
  unfold pair
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (ha i j).integrable_mul (hb i j)

lemma int_frob [IsFiniteMeasure (vol Ω)] {A : Gradient d} (h : SqMat Ω A) :
    Integrable (fun x => frobeniusNorm (A x)) (vol Ω) := by
  have hh := int_pair h h
  have hs : AEStronglyMeasurable (fun x => frobeniusNorm (A x)) (vol Ω) := by
    have H := Real.continuous_sqrt.comp_aestronglyMeasurable hh.aestronglyMeasurable
    simpa only [Function.comp_def, pair, frobeniusNorm, sq] using H
  refine ((integrable_const (1 : ℝ)).add hh).mono' hs (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ frobeniusNorm (A x) from Real.sqrt_nonneg _),Pi.add_apply,← norm_sq]
  nlinarith [sq_nonneg (frobeniusNorm (A x) - 1)]

lemma sq_stress [IsFiniteMeasure (vol Ω)] {A : Gradient d} (h : SqMat Ω A)
    {ε : ℝ} (he : 0 < ε) : SqMat Ω (fun x => stress ε (A x)) := by
  have hr : AEStronglyMeasurable (fun x => rad ε (A x)) (vol Ω) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((int_pair h h).aestronglyMeasurable.add aestronglyMeasurable_const)
  intro i j
  refine MemLp.of_bound ((h i j).aestronglyMeasurable.div₀ hr) 1 (ae_of_all _ fun x => ?_)
  have hh := he.trans_le (eps_le_rad he.le (A x))
  change ‖(A x i j)/(rad ε (A x))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hh,div_le_one hh]
  exact (entry_bound _ _ _).trans (frob_le_rad _ _)

def work (f H : Field d) (x : Space d) := ∑ i, f x i * H x i

def prod (A B : Gradient d) (x : Space d) := pair (A x) (B x)
def hdiss (A : Gradient d) (x : Space d) := pair (A x) (A x)

lemma matrix_entry_sq (B : Mat d) (i j : Fin d) : B i j ^ 2 ≤ pair B B := by
  rw [← norm_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (entry_bound _ _ _) _

lemma compare_linear {A B D : Mat d} {t : ℝ}
    (he : ∀ i j, D i j - A i j = t * B i j) :
    (∑ i, ∑ j, D i j * (A i j - D i j)) =
      -(t * (pair A B + t * pair B B)) := by
  simp only [pair,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show D i j = A i j + t * B i j from by linarith [he i j]]
  ring

/-- The resolvent step is used as a competitor in the original variational inequality. -/
theorem comparison [IsFiniteMeasure (vol Ω)] {g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t)
    {f u v H : Field d} {D A B : Gradient d}
    (hu : SolvesStationaryInequality Ω g f u D)
    (hv : IsH1WithGradient Ω v A) (hc : HasZeroDivergenceAndNormalTrace Ω v)
    (hb : SqMat Ω B)
    (he : ∀ᵐ x ∂vol Ω, ∀ i, u x i - v x i = t * H x i)
    (ha : ∀ᵐ x ∂vol Ω, ∀ i j, D x i j - A x i j = t * B x i j) :
    (∫ x in Ω, prod A B x) + t * (∫ x in Ω, hdiss B x) +
      g * ((∫ x in Ω, prod (fun x => stress t (A x)) B x) - (vol Ω).real univ)
      ≤ ∫ x in Ω, work f H x := by
  have vi := hu.2.2 v A hv hc
  let μ := vol Ω
  have hin := sqMat_H1 hv
  have el : (∫ x in Ω, ∑ i, f x i * (v x i - u x i)) =
      -(t * ∫ x in Ω, work f H x) := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [work,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show v x i - u x i = -(t * H x i) from by linarith [hx i]]
    ring
  have er : (∫ x in Ω, ∑ i, ∑ j, D x i j * (A x i j - D x i j)) =
      -(t * ((∫ x in Ω, prod A B x) + t * (∫ x in Ω, hdiss B x))) := by
    unfold prod hdiss
    erw [← integral_const_mul, ← integral_add (int_pair hin hb) ((int_pair hb hb).const_mul t),
      ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    exact compare_linear hx
  have ec : (∫ x in Ω, g * (frobeniusNorm (A x) - frobeniusNorm (D x))) ≤
      -(t * (g * ((∫ x in Ω, prod (fun x => stress t (A x)) B x) - μ.real univ))) := by
    have hs := int_pair (sq_stress hin ht) hb
    have et : μ.real univ = ∫ _x, (1 : ℝ) ∂μ := by simp
    unfold prod
    erw [et, ← integral_sub hs (integrable_const (1:ℝ)), ← integral_const_mul,
      ← integral_const_mul, ← integral_neg]
    refine integral_mono_ae (((int_frob hin).sub (int_frob (sqMat_H1 hu.1))).const_mul g)
      ((((hs.sub (integrable_const (1:ℝ))).const_mul g).const_mul t).neg) ?_
    filter_upwards [ha] with x hx
    have e := mul_le_mul_of_nonneg_left (stress_compare ht (A x) (D x) (B x) hx) hg
    linarith
  rw [el,er] at vi
  apply le_of_mul_le_mul_left _ ht
  unfold μ at ec
  linarith

/-- A linear regularization criterion. The constants and flux estimate here concern
arbitrary solenoidal inputs, without reference to the variational inequality. -/
def ResolventEstimates (Ω : Set (Space d)) : Prop :=
  ∀ (u : Field d) (D : Gradient d) (f : Field d),
    IsH1WithGradient Ω u D → HasZeroDivergenceAndNormalTrace Ω u →
    (∀ i, MemLp (fun x => f x i) 2 (vol Ω)) →
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ (v H : Field d) (A B : Gradient d) (Y : ℝ),
        IsH1WithGradient Ω v A ∧ HasZeroDivergenceAndNormalTrace Ω v ∧
        (∀ i, MemLp (fun x => H x i) 2 (vol Ω)) ∧ SqMat Ω B ∧
        (∀ᵐ x ∂vol Ω, ∀ i, u x i - v x i = t * H x i) ∧
        (∀ᵐ x ∂vol Ω, ∀ i j, D x i j - A x i j = t * B x i j) ∧
        SecondBound Ω A (Y^2) ∧
        Y^2 - C * (1+Y) ≤ (∫ x in Ω, prod A B x) ∧
        -(C * (1+Y)) ≤ (∫ x in Ω, prod (fun x => stress t (A x)) B x) ∧
        (∫ x in Ω, work f H x) ≤ C * (1+Y)

lemma grad_error {D A B : Gradient d} (hd : SqMat Ω D) (ha : SqMat Ω A)
    (hb : SqMat Ω B) {t : ℝ}
    (he : ∀ᵐ x ∂vol Ω, ∀ i j, D x i j - A x i j = t * B x i j) (i j : Fin d) :
    (∫ x in Ω, (D x i j - A x i j)^2) ≤ t^2 * ∫ x in Ω, hdiss B x := by
  rw [← integral_const_mul]
  apply integral_mono_ae (((hd i j).sub (ha i j)).integrable_sq)
    ((int_pair hb hb).const_mul (t^2))
  filter_upwards [he] with x hx
  change (D x i j - A x i j) ^ 2 ≤ t ^ 2 * pair (B x) (B x)
  rw [hx,mul_pow]
  exact mul_le_mul_of_nonneg_left (matrix_entry_sq _ _ _) (sq_nonneg _)

lemma second_mono {A : Gradient d} {a b : ℝ} (h : SecondBound Ω A a) (hle : a ≤ b) :
    SecondBound Ω A b := by
  intro i j k
  obtain ⟨w,wm,dw,hb⟩ := h i j k
  exact ⟨w,wm,dw,hb.trans hle⟩

/- For A = Dv, put B = (D − A)/t and let Y control the second derivatives of v.
The three estimates and the original inequality give Y² + t‖B‖² ≤ C(1+Y).
This bounds Y uniformly and forces A to approach D strongly in L². -/
lemma viaResolvent (op : IsOpen Ω) [IsFiniteMeasure (vol Ω)]
    (a : ResolventEstimates Ω) {g : ℝ} (hg : 0 ≤ g)
    {f u : Field d} {D : Gradient d}
    (hf : ∀ i, MemLp (fun x => f x i) 2 (vol Ω))
    (hu : SolvesStationaryInequality Ω g f u D) :
    Regular Ω D := by
  obtain ⟨C,t₀,hc,h0,ha⟩ := a u D f hu.1 hu.2.1 hf
  let M := (2+g)*C
  let R := 2*M + M^2 + 2*g*(vol Ω).real univ + 1
  have hm : 0 ≤ M := by unfold M; positivity
  have hr : 0 < R := by unfold R; positivity
  refine close_approx op hu.1 hr.le fun δ hδ => ?_
  let t := min t₀ (δ / R)
  have ht : 0 < t := lt_min h0 (by positivity)
  have htr : t * R ≤ δ := (le_div_iff₀ hr).mp (min_le_right _ _)
  obtain ⟨v,H,A,B,Y,hv,hn,_,hb,he,ed,h2,l,s,r⟩ := ha t ht (min_le_left _ _)
  have h := comparison hg ht hu hv hn hb he ed
  have sqb : 0 ≤ ∫ x in Ω, hdiss B x := integral_nonneg (fun _ => pair_pos _)
  have hq : Y^2 + t * (∫ x in Ω, hdiss B x) ≤ M * (1+Y) + g*(vol Ω).real univ := by
    unfold M
    linarith only [l, mul_le_mul_of_nonneg_left s hg, r, h]
  have hbd : Y^2 + 2*t * (∫ x in Ω, hdiss B x) ≤ R := by
    unfold R
    linarith only [sq_nonneg (Y-M), hq]
  refine ⟨v,A,hv,second_mono h2 (by linarith [mul_nonneg ht.le sqb]),fun i j => ?_⟩
  apply (grad_error (sqMat_H1 hu.1) (sqMat_H1 hv) hb ed i j).trans
  have hb' : t * (∫ x in Ω, hdiss B x) ≤ R := by
    linarith [sq_nonneg Y, mul_nonneg ht.le sqb]
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb' ht.le).trans htr

theorem complete_of_estimates
    (est : ∀ (d : ℕ), d = 2 ∨ d = 3 → ∀ Ω : Set (Space d), IsC31Domain Ω → ResolventEstimates Ω) :

    ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin d, ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w := by
  intro d hd Ω hΩ g hg f u D hf hu
  let : IsFiniteMeasure (vol Ω) := isFiniteMeasure_restrict.mpr
    (hΩ.2.2.1.measure_lt_top.ne)
  exact viaResolvent hΩ.1 (est d hd Ω hΩ) hg hf hu

end Bingham

namespace Bingham.Flux
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type} [Fintype I]

/-! ## Algebra of the boundary flux and the angular minors -/

abbrev Vec (I : Type) := EuclideanSpace ℝ I

def cross (P X : E) (b c : ℝ) := b • X - c • P
def area (P N : E) := ‖P‖^2 * ‖N‖^2 - ⟪P,N⟫^2

lemma area_nonneg (P N : E) : 0 ≤ area P N := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm P N) 2
  rw [sq_abs,mul_pow] at h
  exact sub_nonneg.mpr h

lemma cross_norm (P X : E) (b c : ℝ) :
    ‖cross P X b c‖^2 = b^2 * ‖X‖^2 + c^2 * ‖P‖^2 - 2 * b * c * ⟪P,X⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [cross,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm P X]
  ring

lemma area_coord (P N e : E) (he : ‖e‖ = 1) :
    ‖cross P N ⟪P,e⟫ ⟪N,e⟫‖^2 ≤ area P N := by
  have hp (x : E) : ‖x - ⟪x,e⟫ • e‖^2 = ‖x‖^2 - ⟪x,e⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm x e,he]
    ring
  have hx : ⟪P - ⟪P,e⟫ • e,N - ⟪N,e⟫ • e⟫ = ⟪P,N⟫ - ⟪P,e⟫*⟪N,e⟫ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm N e,he]
    ring
  have h := area_nonneg (P - ⟪P,e⟫ • e) (N - ⟪N,e⟫ • e)
  unfold area at *
  rw [hp,hp,hx] at h
  rw [cross_norm]
  linarith only [h]

lemma ip (b c : Vec I) : ⟪b,c⟫ = ∑ i, b i * c i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]

lemma euc_sq (b : Vec I) : ‖b‖ ^ 2 = ∑ i, (b i)^2 := by
  rw [← real_inner_self_eq_norm_sq, ip]
  simp only [sq]

lemma cross_sum (P N : E) (b a : Vec I)
    (hu : ‖P‖^2 + ‖b‖^2 = 1) (hn : ⟪P,N⟫ + ⟪b,a⟫ = 0) :
    (∑ i, ‖cross P N (b i) (a i)‖^2) + area P N + area b a =
    ‖N‖^2 + ‖a‖^2 := by
  have e : (∑ i, ‖cross P N (b i) (a i)‖^2) =
      ‖b‖^2 * ‖N‖^2 + ‖a‖^2 * ‖P‖^2 - 2 * ⟪b,a⟫ * ⟪P,N⟫ := by
    rw [euc_sq b,euc_sq a,ip b a]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cross_norm]
    ring
  rw [e,area,area,show ⟪b,a⟫ = -⟪P,N⟫ from by linarith only [hn]]
  linear_combination (‖N‖^2 + ‖a‖^2) * hu

def jac (P N K U U₁ U₀ : E) (b a l : ℝ) : ℝ :=
  ⟪U₁, cross P N b a⟫ - ⟪U₀, cross P K b l⟫
    + 2 * ⟪U,l • N - a • K⟫

/-- Separate out the exact square and the angular minors in the boundary flux. -/
lemma jac_eq (P N K V E₁ E₀ : E) (b a l q z : ℝ) :
    jac P N K (V - q • P) (cross P N b a + E₁ - q • K) (E₀ - z • P) b a l =
     ‖cross P N b a‖^2 + ⟪E₁, cross P N b a⟫ - ⟪E₀, cross P K b l⟫
     + 2 * ⟪V,l • N - a • K⟫ - ⟪cross P N q z, cross P K b l⟫
     + 3*q*(a*⟪P,K⟫ - l*⟪P,N⟫) := by
  rw [jac,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq]
  simp only [cross,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm P K, real_inner_comm P N, real_inner_comm N K]
  ring

def skew (b α : Vec I) (l : I → Vec I) : ℝ :=
  ∑ i, ∑ j, α i * (b i * l j j - b j * l j i)
def rot (b α : Vec I) (i j : I) := α i * b j - α j * b i

lemma sum_switch (u v : I → I → ℝ) :
    (∑ i, ∑ j, (u i j - v i j)) = ∑ i, ∑ j, (u i j - v j i) := by
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := v)]

lemma curl_sym (b α : Vec I) :
    (∑ i, ∑ j, α i * b j * rot b α i j) =
    (∑ i, ∑ j, (rot b α i j)^2) / 2 := by
  have e : (∑ i, ∑ j, (rot b α i j)^2) =
      ∑ i, ∑ j, (α i * b j * rot b α i j + α j * b i * rot b α j i) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold rot
    ring
  rw [e]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => α j * b i * rot b α j i)]
  ring

lemma skew_expand (b α : Vec I) (l : I → Vec I)
    (curl : ∀ i j, rot b α i j = l j i - l i j) :
    (∑ i, (l i i * ⟪b,α⟫ - α i * ⟪b,l i⟫)) =
    skew b α l + (∑ i, ∑ j, (rot b α i j)^2) / 2 := by
  rw [← curl_sym]
  simp only [skew, ip, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  conv_lhs => simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => l i i * (b j * α j))]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [curl]
  ring

lemma skew_step (b α c : Vec I) (l : I → Vec I) (h : ℝ)
    (curl : ∀ i j, rot b α i j = l j i - l i j) :
    (∑ i, (l i i * ⟪b,c⟫ - c i * ⟪b,l i⟫)) =
      h * skew b α l + h * ((∑ i, ∑ j, (rot b α i j)^2) / 2) +
      ∑ i, (l i i * ⟪b,c-h • α⟫ - (c i - h*α i) * ⟪b,l i⟫) := by
  rw [← mul_add, ← skew_expand b α l curl, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right,real_inner_smul_right]
  ring

/-- The skew gradient errors pair against a curl instead of a radial derivative. -/
lemma skew_cross (b α : Vec I) (L : I → I → E) (U : E) :
    (∑ i, ⟪(∑ j, (b j • L j i - b i • L j j)), α i • U⟫) =
      (∑ i, ∑ j, (rot b α i j) * ⟪L j i,U⟫) +
      ∑ i, ∑ j, α i * (b j * ⟪L i j,U⟫ - b i * ⟪L j j,U⟫) := by
  simp only [sum_inner,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    rot, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => α j * b i * ⟪L j i,U⟫)]
  simp only [mul_assoc]
  ring

def twist (b α : Vec I) (L : I → I → E) (U : E) :=
  ∑ i, ∑ j, α i * (b j * ⟪L i j,U⟫ - b i * ⟪L j j,U⟫)

def minorMix (b : Vec I) (L : I → I → E) (i : I) :=
  ∑ j, (b j • L j i - b i • L j j)

def Jsum (P N U : E) (b a : Vec I) (K : I → E) (l : I → Vec I)
    (U₁ : I → E) (U₀ : E) :=
  ∑ i, jac P N (K i) U (U₁ i) U₀ (b i) (a i) (l i i)

/-- The exact error left after taking out both tangential alternating forms. -/
def remainder (P N V U R₀ : E) (R₁ K : I → E) (b a α : Vec I)
    (l : I → Vec I) (L : I → I → E) (q z h : ℝ) (i : I) :=
  ⟪R₁ i, cross P N (b i) (a i)⟫ - ⟪R₀, cross P (K i) (b i) (l i i)⟫
  + 2 * ⟪V,l i i • N - a i • K i⟫
  - ⟪cross P N q z, cross P (K i) (b i) (l i i)⟫
  + ⟪minorMix b L i, cross P N (b i) (a i) - α i • U⟫
  + 3*q*(l i i * ⟪b,a-h • α⟫ - (a i - h*α i) * ⟪b,l i⟫)
  + ∑ j, (rot b α i j * ⟪L j i,U⟫ + 3*q*h/2*(rot b α i j)^2)

set_option maxHeartbeats 800000 in
theorem flux_eq (P N V U R₀ : E) (R₁ K : I → E) (b a α : Vec I)
    (l : I → Vec I) (L : I → I → E) (q z h : ℝ) (U₁ : I → E) (U₀ : E)
    (unit : ‖P‖^2 + ‖b‖^2 = 1)
    (normal : ⟪P,N⟫ + ⟪b,a⟫ = 0)
    (tangent : ∀ i, ⟪P,K i⟫ + ⟪b,l i⟫ = 0)
    (curl : ∀ i j, rot b α i j = l j i - l i j)
    (hu : U = V - q • P)
    (hu₁ : ∀ i, U₁ i = cross P N (b i) (a i) +
      (R₁ i + minorMix b L i) - q • K i)
    (hu₀ : U₀ = R₀ - z • P) :
    Jsum P N U b a K l U₁ U₀ - twist b α L U - 3*q*h*skew b α l =
      ‖N‖^2 + ‖a‖^2 - area P N - area b a +
      ∑ i, remainder P N V U R₀ R₁ K b a α l L q z h i := by
  have eq (i : I) :
      jac P N (K i) U (U₁ i) U₀ (b i) (a i) (l i i) =
      ‖cross P N (b i) (a i)‖^2 + (remainder P N V U R₀ R₁ K b a α l L q z h i
        - (∑ j, (rot b α i j * ⟪L j i,U⟫ + 3*q*h/2*(rot b α i j)^2)))
      + ⟪minorMix b L i, α i • U⟫
      + 3*q*((l i i*⟪b,a⟫ - a i*⟪b,l i⟫)
        - (l i i * ⟪b,a-h • α⟫ - (a i - h*α i) * ⟪b,l i⟫)) := by
    rw [hu₁ i,hu₀]
    unfold remainder
    conv_lhs => rw [hu,jac_eq]
    rw [inner_add_left,inner_sub_right (minorMix b L i)]
    rw [show ⟪P,K i⟫ = -⟪b,l i⟫ by linarith only [tangent i],
      show ⟪P,N⟫ = -⟪b,a⟫ by linarith only [normal]]
    ring
  have hm := skew_cross b α L U
  change (∑ i, ⟪minorMix b L i, α i • U⟫) =
    (∑ i, ∑ j, rot b α i j * ⟪L j i,U⟫) + twist b α L U at hm
  have hp := skew_step b α a l h curl
  unfold Jsum
  simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib] at hp
  rw [hm,hp]
  linear_combination cross_sum P N b a unit normal

lemma leCoord (x : Vec I) (i : I) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma sum3 (dim : Fintype.card I ≤ 3) {a : I → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, a i ≤ t) : (∑ i, a i) ≤ 3*t := by
  have hc : (Fintype.card I : ℝ) ≤ 3 := by exact_mod_cast dim
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right hc ht

lemma sumb3 {F : Type} [NormedAddCommGroup F] (dim : Fintype.card I ≤ 3) {a : I → F} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, ‖a i‖ ≤ t) : ‖∑ i, a i‖ ≤ 3*t :=
  (norm_sum_le _ _).trans (sum3 dim ht h)

lemma absum3 (dim : Fintype.card I ≤ 3) {a : I → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, |a i| ≤ t) : |∑ i, a i| ≤ 3*t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum3 dim ht h)

lemma smulB {r R t : ℝ} {v : E} (hr : |r| ≤ R) (hv : ‖v‖ ≤ t) :
    ‖r • v‖ ≤ R * t := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hr hv (norm_nonneg _) ((abs_nonneg _).trans hr)

lemma addB {F : Type} [NormedAddCommGroup F] {x y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hx hy)

lemma subB {F : Type} [NormedAddCommGroup F] {x y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x-y‖ ≤ a+b := (norm_sub_le _ _).trans (add_le_add hx hy)

lemma crossB {P N : E} {b a u v : ℝ}
    (hb : |b| ≤ 1) (hn : ‖N‖ ≤ u) (ha : |a| ≤ v) (hp : ‖P‖ ≤ 1) :
    ‖cross P N b a‖ ≤ u+v := by
  simpa only [cross,one_mul,mul_one] using subB (smulB hb hn) (smulB ha hp)

lemma ipB {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |⟪x,y⟫| ≤ a*b :=
  (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx))

lemma mulB {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

lemma plusB {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le _ _).trans (add_le_add hx hy)

lemma minusB {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := (abs_sub _ _).trans (add_le_add hx hy)

lemma mix_bound (dim : Fintype.card I ≤ 3) {b : Vec I} {L : I → I → E}
    {t : ℝ} (ht : 0 ≤ t) (hb : ‖b‖ ≤ 1) (hl : ∀ i j, ‖L i j‖ ≤ 2*t) (i : I) :
    ‖minorMix b L i‖ ≤ 12*t := by
  have h (j : I) := (leCoord b j).trans hb
  refine (sumb3 dim (by positivity : 0 ≤ 1*(2*t)+1*(2*t)) (a:=fun j =>
    b j • L j i - b i • L j j)
    (fun j => subB (smulB (h j) (hl j i)) (smulB (h i) (hl j j)))).trans_eq ?_
  ring

set_option maxHeartbeats 1400000 in
lemma remainder_bound (dim : Fintype.card I ≤ 3)
    (P N V U R₀ : E) (R₁ K : I → E) (b a α : Vec I)
    (l : I → Vec I) (L : I → I → E) (q z h : ℝ) (i : I)
    (t w s : ℝ) (ht : 0 ≤ t) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hp : ‖P‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hq : |q| ≤ 1) (hv : ‖V‖ ≤ 2*w) (hu : ‖U‖ ≤ 5)
    (hh : |h| ≤ 5) (hz : ‖cross P N q z‖ ≤ Real.sqrt (area P N))
    (hm : ‖K i‖ ≤ t) (hl : ∀ j, ‖l j‖ ≤ t) (hL : ∀ i j, ‖L i j‖ ≤ 2*t)
    (h0 : ‖R₀‖ ≤ 16*(t+s)) (h1 : ‖R₁ i‖ ≤ 16*w*t)
    (h2 : ‖cross P N (b i) (a i) - α i • U‖ ≤ 32*t)
    (h3 : ‖a-h • α‖ ≤ 256*t) (hr : ∀ j, |rot b α i j| ≤ 2*t) :
    remainder P N V U R₀ R₁ K b a α l L q z h i ≤
      4096*t*(t+s+w*(‖N‖+‖a‖)+Real.sqrt (area P N)) := by
  have hc := crossB ((leCoord b i).trans hb) (le_refl ‖N‖) (leCoord a i) hp
  have k := crossB ((leCoord b i).trans hb) hm ((leCoord (l i) i).trans (hl i)) hp
  have d := subB (smulB ((leCoord (l i) i).trans (hl i)) (le_refl ‖N‖))
                  (smulB (leCoord a i) hm)
  have e : |a i - h * α i| ≤ 256*t := (leCoord (a-h • α) i).trans h3
  have tri : |3*q| ≤ 3*1 := mulB (by norm_num) hq
  have hh2 : |3*q*h/2| ≤ 15 := by
    rw [abs_div]
    linarith only [mulB tri hh, show |(2:ℝ)| = 2 from by norm_num, abs_nonneg (3*q*h)]
  have jbound : ∀ j, |rot b α i j * ⟪L j i,U⟫ + 3*q*h/2*(rot b α i j)^2| ≤
      2*t*(2*t*5) + 15*(2*t*(2*t)) := by
    intro j
    rw [sq]
    exact plusB (mulB (hr j) (ipB (hL j i) hu)) (mulB hh2 (mulB (hr j) (hr j)))
  have est := plusB (plusB (plusB (minusB (plusB
    (minusB (ipB h1 hc) (ipB h0 k))
    (mulB (show |(2:ℝ)| ≤ 2 by norm_num) (ipB hv d)))
    (ipB hz k)) (ipB (mix_bound dim ht hb hL i) h2))
    (mulB tri (minusB (mulB ((leCoord (l i) i).trans (hl i)) (ipB hb h3))
      (mulB e (ipB hb (hl i)))))) (absum3 dim (by positivity) jbound)
  refine (le_abs_self _).trans (est.trans ?_)
  linarith only [sq_nonneg t, mul_nonneg ht hs, mul_nonneg ht (Real.sqrt_nonneg (area P N)),
    mul_nonneg (mul_nonneg ht hw) (norm_nonneg N), mul_nonneg (mul_nonneg ht hw) (norm_nonneg a)]

/-! ## Compatible jets in dimension at most three -/

abbrev Lift (I E : Type) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  I → Vec I →ₗ[ℝ] E

def act (L : Lift I E) (v w : Vec I) := ∑ i, v i • L i w

def diag (L : Lift I E) (W : I → Vec I) := ∑ i, L i (W i)

def col (L : Lift I E) (W : I → Vec I) (i j : I) := L i (W j)

def formU (L : Lift I E) (P : E) (b w : Vec I) (q : ℝ) := act L b w - q • P

def du (L : Lift I E) (P : E) (b w : Vec I) (q : ℝ)
    (K : E) (l W : Vec I) (z : ℝ) :=
  act L l w + act L b W - z • P - q • K

def shift (L : Lift I E) (b α w : Vec I) (i : I) :=
  ∑ j, rot b α i j • L j w

lemma shift_eq (L : Lift I E) (b α w : Vec I) (i : I) :
    shift L b α w i = α i • act L b w - b i • act L α w := by
  simp only [shift, act, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, rot, sub_smul]
  simp only [mul_comm (b i)]

lemma mix_eq (L : Lift I E) (b : Vec I) (W : I → Vec I) (i : I) :
    minorMix b (col L W) i = act L b (W i) - b i • diag L W := by
  simp only [minorMix,act,col,diag,Finset.sum_sub_distrib,Finset.smul_sum]

lemma jet_tangent (L : Lift I E) (P N : E) (b a w α Q : Vec I) (q y : ℝ)
    (K : I → E) (l W : I → Vec I)
    (e : N + y • P = act L α w + diag L W)
    (f : a + y • b = q • α + Q) (i : I) :
    α i • formU L P b w q + du L P b w q (K i) (l i) (W i) (Q i) =
      cross P N (b i) (a i) + ((shift L b α w i + act L (l i) w)
        + minorMix b (col L W) i) - q • K i := by
  have he := congrArg (fun v : Vec I => v i) f
  change a i + y * b i = q * α i + Q i at he
  rw [formU,du,shift_eq,mix_eq,cross,
      show N = _ from eq_sub_of_add_eq e,
      show a i = _ from eq_sub_of_add_eq he]
  module

lemma jet_normal (L : Lift I E) (P N : E) (b a w Z α Q : Vec I) (q y z : ℝ)
    (W : I → Vec I)
    (e : N + y • P = act L α w + diag L W)
    (f : a + y • b = q • α + Q) :
    y • formU L P b w q + du L P b w q N a Z z =
      (act L Q w + act L b Z - q • diag L W) - z • P := by
  have hf : act L a w = q • act L α w + act L Q w - y • act L b w := by
    simp only [act,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he := congrArg (fun v : Vec I => v i) f
    change a i + y * b i = q * α i + Q i at he
    rw [show a i = _ from eq_sub_of_add_eq he]
    module
  rw [formU,du,hf,show N = _ from eq_sub_of_add_eq e]
  module

lemma jet_minor (L : Lift I E) (P N : E) (b a w α Q : Vec I) (q y : ℝ)
    (W : I → Vec I) (e : N + y • P = act L α w + diag L W)
    (f : a + y • b = q • α + Q) (i : I) :
    cross P N (b i) (a i) - α i • formU L P b w q =
      b i • diag L W - Q i • P - shift L b α w i := by
  have he := congrArg (fun v : Vec I => v i) f
  change a i + y * b i = q * α i + Q i at he
  rw [formU,shift_eq,cross,show N = _ from eq_sub_of_add_eq e,
      show a i = _ from eq_sub_of_add_eq he]
  module

lemma two_norm (dim : Fintype.card I ≤ 3) {v : Vec I} {t : ℝ}
    (ht : 0 ≤ t) (hh : ∀ i, |v i| ≤ t) : ‖v‖ ≤ 2*t := by
  have h : ‖v‖^2 ≤ 3*t^2 := by
    rw [euc_sq]
    refine sum3 dim (sq_nonneg _) fun i => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh i) _
  nlinarith [sq_nonneg t]

lemma trans_normal (P N U : E) (b a α Q : Vec I) (q y : ℝ) (i : I)
    (unit : ‖P‖^2 + ‖b‖^2 = 1) (normal : ⟪P,N⟫ + ⟪b,a⟫ = 0)
    (f : a + y • b = q • α + Q) :
    a i - (-⟪P,U⟫) * α i =
      -⟪P, cross P N (b i) (a i) - α i • U⟫ +
      ∑ j, b j * (q * rot b α i j + b j * Q i - b i * Q j) := by
  have de (j : I) : a j = q * α j + Q j - y * b j := by
    have he := congrArg (fun v : Vec I => v j) f
    exact eq_sub_of_add_eq he
  have h : (∑ j, b j * (q * rot b α i j + b j * Q i - b i * Q j)) =
      ‖b‖^2 * a i - b i * ⟪b,a⟫ := by
    rw [euc_sq,ip]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [rot,de i,de j]
    ring
  rw [h,cross,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linear_combination -(a i)*unit + b i * normal

lemma trans_bound (dim : Fintype.card I ≤ 3) (P N U : E)
    (b a α Q : Vec I) (q y t : ℝ)
    (unit : ‖P‖^2 + ‖b‖^2 = 1) (normal : ⟪P,N⟫ + ⟪b,a⟫ = 0)
    (f : a + y • b = q • α + Q) (ht : 0 ≤ t)
    (hp : ‖P‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hq : |q| ≤ 1) (hQ : ∀ i, |Q i| ≤ t)
    (hr : ∀ i j, |rot b α i j| ≤ 2*t)
    (hm : ∀ i, ‖cross P N (b i) (a i) - α i • U‖ ≤ 32*t) :
    ‖a - (-⟪P,U⟫) • α‖ ≤ 256*t := by
  refine (two_norm dim (v:=a-(-⟪P,U⟫) • α) (by positivity : 0 ≤ 128*t) ?_).trans_eq (by ring)
  intro i
  change |a i - (-⟪P,U⟫) * α i| ≤ _
  rw [trans_normal P N U b a α Q q y i unit normal f]
  have hb' (i : I) := (leCoord b i).trans hb
  refine (plusB (le_of_eq_of_le (abs_neg _) (ipB hp (hm i)))
    (absum3 dim (by positivity : 0 ≤ 1*(1*(2*t)+1*t+1*t)) (fun j =>
      mulB (hb' j) (minusB (plusB (mulB hq (hr i j)) (mulB (hb' j) (hQ i)))
        (mulB (hb' i) (hQ j)))))).trans ?_
  linarith

lemma shift_bound (dim : Fintype.card I ≤ 3) (L : Lift I E)
    (hn : ∀ i v, ‖L i v‖ ≤ 2*‖v‖)
    {b α w : Vec I} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i j, |rot b α i j| ≤ 2*t)
    (i : I) : ‖shift L b α w i‖ ≤ 12*‖w‖*t := by
  refine (sumb3 dim (by positivity : 0 ≤ 2*t*(2*‖w‖)) (a:=fun j => rot b α i j • L j w)
    (fun j => smulB (hr i j) (hn j w))).trans_eq ?_
  ring

/- Pointwise estimate before integration by parts in the skew terms.
Only compatibility and normalization are required of the differentiated frame data. -/
set_option maxHeartbeats 1600000 in
theorem pointwise (dim : Fintype.card I ≤ 3) (L : Lift I E)
    (hn : ∀ i v, ‖L i v‖ ≤ 2*‖v‖) (hbL : ∀ b w, ‖act L b w‖ ≤ 2*‖b‖*‖w‖)
    (P N e : E) (b w a Z α Q : Vec I) (y t : ℝ) (K : I → E) (l W : I → Vec I)
    (he : ‖e‖ = 1) (hQ : ∀ i, Q i = ⟪K i,e⟫)
    (hwt : ‖w‖ ≤ 2) (ht : 0 ≤ t)
    (hk : ∀ i, ‖K i‖ ≤ t) (hl : ∀ i, ‖l i‖ ≤ t) (hw : ∀ i, ‖W i‖ ≤ t)
    (unit : ‖P‖^2 + ‖b‖^2 = 1)
    (normal : ⟪P,N⟫ + ⟪b,a⟫ = 0)
    (tangent : ∀ i, ⟪P,K i⟫ + ⟪b,l i⟫ = 0)
    (curl : ∀ i j, rot b α i j = l j i - l i j)
    (mixed : N + y • P = act L α w + diag L W)
    (comp : a + y • b = ⟪P,e⟫ • α + Q) :
    let q := ⟪P,e⟫
    let U := formU L P b w q
    let U₁ := fun i => α i • U + du L P b w q (K i) (l i) (W i) (Q i)
    let U₀ := y • U + du L P b w q N a Z ⟪N,e⟫
    Jsum P N U b a K l U₁ U₀ - twist b α (col L W) U - 3*q*(-⟪P,U⟫)*skew b α l ≤
      ‖N‖^2 + ‖a‖^2 - area P N +
      12288*t*(t+‖Z‖+‖w‖*(‖N‖+‖a‖)+Real.sqrt (area P N)) := by
  intro q U U₁ U₀
  let R₀ := act L Q w + act L b Z - q • diag L W
  let R₁ := fun i => shift L b α w i + act L (l i) w
  rw [flux_eq P N (act L b w) U R₀ R₁ K b a α l (col L W) q ⟪N,e⟫ (-⟪P,U⟫)
      U₁ U₀ unit normal tangent curl rfl
      (jet_tangent L P N b a w α Q q y K l W mixed comp)
      (jet_normal L P N b a w Z α Q q y ⟪N,e⟫ W mixed comp)]
  have hp : ‖P‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have hb : ‖b‖ ≤ 1 := by nlinarith [sq_nonneg ‖P‖]
  have hq : |q| ≤ 1 := by simpa [he, q] using ipB hp (le_refl ‖e‖)
  have hv : ‖act L b w‖ ≤ 2*‖w‖ :=
    (hbL b w).trans (by nlinarith [norm_nonneg w])
  have hu : ‖U‖ ≤ 5 := (subB hv (smulB hq hp)).trans (by linarith)
  have hh : |-⟪P,U⟫| ≤ 5 := by rw [abs_neg]; exact (ipB hp hu).trans (by norm_num)
  have hz := (Real.le_sqrt (norm_nonneg _) (area_nonneg P N)).2 (area_coord P N e he)
  have hL (i j : I) : ‖col L W i j‖ ≤ 2*t :=
    (hn i (W j)).trans (by linarith [hw j])
  have md : ‖diag L W‖ ≤ 6*t :=
    (sumb3 dim (a:=fun i => L i (W i)) (by positivity : 0 ≤ 2*t)
      (fun i => hL i i)).trans_eq (by ring)
  have hQi (i : I) : |Q i| ≤ t := by rw [hQ]; simpa [he] using ipB (hk i) (le_refl ‖e‖)
  have hQN := two_norm dim ht hQi
  have hr (i j : I) : |rot b α i j| ≤ 2*t := by
    rw [curl,two_mul]
    exact minusB ((leCoord (l j) i).trans (hl j)) ((leCoord (l i) j).trans (hl i))
  have h0 : ‖R₀‖ ≤ 16*(t+‖Z‖) := by
    refine (subB (addB (hbL Q w) (hbL b Z)) (smulB hq md)).trans ?_
    nlinarith [norm_nonneg Z, norm_nonneg w, norm_nonneg Q,
      mul_le_mul hQN hwt (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hb (norm_nonneg Z)]
  have h1 (i : I) : ‖R₁ i‖ ≤ 16*‖w‖*t :=
    (addB (shift_bound dim L hn ht hr i) (hbL (l i) w)).trans
      (by nlinarith [norm_nonneg w, hl i])
  have h2 (i : I) : ‖cross P N (b i) (a i) - α i • U‖ ≤ 32*t := by
    unfold U
    rw [jet_minor L P N b a w α Q q y W mixed comp i]
    refine (subB (subB (smulB ((leCoord b i).trans hb) md) (smulB (hQi i) hp))
      (shift_bound dim L hn ht hr i)).trans ?_
    nlinarith
  have h3 := trans_bound dim P N U b a α Q q y t unit normal comp ht hp hb hq hQi hr h2
  have hs := sum3 dim (a:=remainder P N (act L b w) U R₀ R₁ K b a α l (col L W)
      q ⟪N,e⟫ (-⟪P,U⟫)) (by positivity :
      0 ≤ 4096*t*(t+‖Z‖+‖w‖*(‖N‖+‖a‖)+Real.sqrt (area P N)))
    (fun i => remainder_bound dim P N (act L b w) U R₀ R₁ K b a α l (col L W)
      q ⟪N,e⟫ (-⟪P,U⟫) i t ‖w‖ ‖Z‖ ht (norm_nonneg w) (norm_nonneg Z)
      hp hb hq hv hu hh hz (hk i) hl hL h0 (h1 i) (h2 i) h3 (hr i))
  linarith only [hs,area_nonneg b a]

/-! ## Absorption with unit coefficient in the normal direction -/

def cut (w : ℝ) := (max (1-w^2) 0)^2
def beta (w : ℝ) := (Real.sqrt (1+w^2))⁻¹

lemma weights {w : ℝ} (hw : 0 ≤ w) (h : w ≤ 1) :
    0 ≤ cut w ∧ cut w ≤ 1 ∧
    cut w + (w^2)/2 ≤ beta w ∧ 1/8 ≤ beta w ^ 3 := by
  have h2 : w^2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ 1-w^2 := by linarith
  have h4 : 0 < Real.sqrt (1+w^2) := by positivity
  have h5 : Real.sqrt (1+w^2) ≤ 1+w^2/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (w^2)]
  have h6 : 1-w^2/2 ≤ beta w := by
    unfold beta
    rw [le_inv_comm₀ (by nlinarith) h4,le_inv_comm₀ h4 (by nlinarith)]
    rw [← one_div,le_div_iff₀ h4]
    nlinarith [mul_le_mul_of_nonneg_left h5 (by nlinarith : 0 ≤ 1-w^2/2),
      sq_nonneg (w^2)]
  have h7 : 1/2 ≤ beta w := by linarith
  unfold cut
  rw [max_eq_left h3]
  refine ⟨sq_nonneg _,by nlinarith,by nlinarith,?_⟩
  exact le_trans (by norm_num : (1:ℝ)/8 ≤ (1/2)^3)
     (pow_le_pow_left₀ (by norm_num) h7 _)

set_option maxHeartbeats 800000 in
lemma absorb {w t x y s A j k : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (hj : j ≤ x^2+y^2-A + 12288*t*(t+s+w*(x+y)+Real.sqrt A))
    (hk : k ≤ 120*t*(s+w*(x+y))) :
    cut w * j + k ≤ beta w * (x^2+y^2) + beta w ^ 3*s^2 + 1000000000*t^2 := by
  obtain ⟨c0,c1,c2,c3⟩ := weights hw hw1
  have ga : 12288*t*Real.sqrt A ≤ A + 6144^2*t^2 := by
    nlinarith only [sq_nonneg (Real.sqrt A - 6144*t),Real.sq_sqrt ha]
  have g : j ≤ x^2+y^2+(12288+6144^2)*t^2+12288*t*(s+w*(x+y)) := by
    linarith only [hj,ga]
  have p : 0 ≤ (12288+6144^2)*t^2+12288*t*(s+w*(x+y)) := by positivity
  have u : cut w * j ≤ cut w * (x^2+y^2) +
      ((12288+6144^2)*t^2+12288*t*(s+w*(x+y))) := by
    linarith only [mul_le_mul_of_nonneg_left g c0, mul_le_mul_of_nonneg_right c1 p]
  linarith only [u,hk,mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ x^2+y^2),
    mul_le_mul_of_nonneg_right c3 (sq_nonneg s),sq_nonneg (w*x-12408*t),
    sq_nonneg (w*y-12408*t),sq_nonneg (s-49632*t),sq_nonneg t]

def diffcut (w Z : Vec I) := -(4 * max (1-‖w‖^2) 0 * ⟪w,Z⟫)
def form (P U N : E) (b c : ℝ) := ⟪U,cross P N b c⟫

def cutterms (P U N : E) (b a w Z : Vec I) (K : I → E) (l W : I → Vec I) :=
  ∑ i, (diffcut w (W i) * form P U N (b i) (a i) -
    diffcut w Z * form P U (K i) (b i) (l i i))

lemma diffcut_bound (w Z : Vec I) : |diffcut w Z| ≤ 4*(‖w‖*‖Z‖) := by
  unfold diffcut
  rw [abs_neg]
  apply mulB _ (abs_real_inner_le_norm _ _)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by norm_num) (max_le (by nlinarith [sq_nonneg ‖w‖]) (by norm_num))

lemma cut_bound (dim : Fintype.card I ≤ 3) (P U N : E) (b a w Z : Vec I) (K : I → E)
    (l W : I → Vec I) (t : ℝ) (ht : 0 ≤ t) (htw : ‖w‖ ≤ 1)
    (hp : ‖P‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hu : ‖U‖ ≤ 5)
    (hk : ∀ i, ‖K i‖ ≤ t) (hl : ∀ i, ‖l i‖ ≤ t) (hw : ∀ i, ‖W i‖ ≤ t) :
    cutterms P U N b a w Z K l W ≤ 120*t*(‖Z‖+‖w‖*(‖N‖+‖a‖)) := by
  refine (sum3 dim (by positivity : 0 ≤ 40*t*(‖Z‖+‖w‖*(‖N‖+‖a‖))) ?_).trans_eq (by ring)
  intro i
  have k := ipB hu (crossB ((leCoord b i).trans hb) (hk i) ((leCoord (l i) i).trans (hl i)) hp)
  have a₁ := mulB (diffcut_bound w (W i))
    (ipB hu (crossB ((leCoord b i).trans hb) (le_refl ‖N‖) (leCoord a i) hp))
  have a₂ := mulB (diffcut_bound w Z) k
  refine (le_abs_self _).trans ((minusB a₁ a₂).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (hw i) (by positivity : 0 ≤ ‖w‖*(‖N‖+‖a‖)),
    mul_le_mul_of_nonneg_right htw (by positivity : 0 ≤ ‖Z‖*t),
    show 0 ≤ ‖w‖*(‖N‖+‖a‖)*t by positivity]

def loss (w Z : Vec I) (D : E) (a : Vec I) :=
  beta ‖w‖ * (‖D‖^2 + ‖a‖^2 + ‖Z‖^2) - beta ‖w‖^3 * ⟪w,Z⟫^2

lemma loss_lower {F : Type} [NormedAddCommGroup F] (w Z : Vec I) (D : F) (a : Vec I) :
    beta ‖w‖ * (‖D‖^2 + ‖a‖^2) + beta ‖w‖^3 * ‖Z‖^2 ≤ loss w Z D a := by
  have h : 0 < beta ‖w‖ := by unfold beta; positivity
  have hi : beta ‖w‖^2 * (1+‖w‖^2) = 1 := by
    unfold beta
    rw [inv_pow,Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hi' : beta ‖w‖^3 * (1+‖w‖^2) = beta ‖w‖ := by
    linear_combination beta ‖w‖ * hi
  have hc := area_nonneg w Z
  unfold area at hc
  unfold loss
  linarith only [mul_nonneg (pow_nonneg h.le 3) hc, congrArg (fun x => x * ‖Z‖^2) hi']

lemma loss_nonneg {F : Type} [NormedAddCommGroup F] (w Z : Vec I) (D : F) (a : Vec I) : 0 ≤ loss w Z D a := by
  have h : 0 < beta ‖w‖ := by unfold beta; positivity
  exact le_trans (by positivity) (loss_lower w Z D a)

lemma loss_control {F : Type} [NormedAddCommGroup F] (w Z : Vec I) (K : F) (l : Vec I) (hw : ‖w‖ ≤ 1) :
    ‖K‖^2 + ‖l‖^2 + ‖Z‖^2 ≤ 8 * loss w Z K l := by
  have hw' := norm_nonneg w
  obtain ⟨_,_,_,h⟩ := weights hw' hw
  have hb : 1/2 ≤ beta ‖w‖ := by
    unfold beta
    rw [one_div,inv_le_inv₀ (by norm_num) (by positivity),Real.sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith⟩
  linarith only [loss_lower w Z K l,
    mul_le_mul_of_nonneg_right h (sq_nonneg ‖Z‖),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖K‖^2 + ‖l‖^2),
    sq_nonneg ‖K‖,sq_nonneg ‖l‖]

/- P and b constitute a unit vector. K and l differentiate it tangentially,
while N and a differentiate it normally. The mixed derivative relations
determine the potentially unbounded radial terms. The two alternating sums
twist and skew are retained, then realized by bm below. Only tangential
losses receive a large constant. -/
set_option maxHeartbeats 1200000 in
theorem corrected_flux (dim : Fintype.card I ≤ 3) (L : Lift I E)
    (hn : ∀ i v, ‖L i v‖ ≤ 2*‖v‖) (hbL : ∀ b w, ‖act L b w‖ ≤ 2*‖b‖*‖w‖)
    (P N e : E) (b w a Z α Q : Vec I) (y : ℝ) (K : I → E) (l W : I → Vec I)
    (he : ‖e‖ = 1) (hQ : ∀ i, Q i = ⟪K i,e⟫)
    (unit : ‖P‖^2 + ‖b‖^2 = 1)
    (normal : ⟪P,N⟫ + ⟪b,a⟫ = 0)
    (tangent : ∀ i, ⟪P,K i⟫ + ⟪b,l i⟫ = 0)
    (curl : ∀ i j, rot b α i j = l j i - l i j)
    (mixed : N + y • P = act L α w + diag L W)
    (comp : a + y • b = ⟪P,e⟫ • α + Q) :
    let q := ⟪P,e⟫
    let U := formU L P b w q
    let U₁ := fun i => α i • U + du L P b w q (K i) (l i) (W i) (Q i)
    let U₀ := y • U + du L P b w q N a Z ⟪N,e⟫
    cut ‖w‖ * (Jsum P N U b a K l U₁ U₀ - twist b α (col L W) U - 3*q*(-⟪P,U⟫)*skew b α l) +
       cutterms P U N b a w Z K l W ≤
       loss w Z N a + 8000000000 * ∑ i, loss w (W i) (K i) (l i) := by
  intro q U U₁ U₀
  by_cases hwt : ‖w‖ ≤ 1
  · let c := ∑ i, loss w (W i) (K i) (l i)
    let t := Real.sqrt (8*c)
    have c0 : 0 ≤ c := Finset.sum_nonneg (fun _ _ => loss_nonneg _ _ _ _)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t^2 = 8*c := Real.sq_sqrt (by positivity)
    have bound (i : I) : ‖K i‖^2 + ‖l i‖^2 + ‖W i‖^2 ≤ 8*c :=
      (loss_control w (W i) (K i) (l i) hwt).trans (mul_le_mul_of_nonneg_left
       (Finset.single_le_sum (f:=fun j => loss w (W j) (K j) (l j))
          (fun j _ => loss_nonneg _ _ _ _) (Finset.mem_univ i)) (by norm_num))
    have hk (i : I) : ‖K i‖ ≤ t := by
      nlinarith only [ht,ht2,bound i,sq_nonneg ‖l i‖,sq_nonneg ‖W i‖]
    have hl (i : I) : ‖l i‖ ≤ t := by
      nlinarith only [ht,ht2,bound i,sq_nonneg ‖K i‖,sq_nonneg ‖W i‖]
    have hw (i : I) : ‖W i‖ ≤ t := by
      nlinarith only [ht,ht2,bound i,sq_nonneg ‖K i‖,sq_nonneg ‖l i‖]
    have hp : ‖P‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
    have hb : ‖b‖ ≤ 1 := by nlinarith [sq_nonneg ‖P‖]
    have hq : |q| ≤ 1 := by simpa [he,q] using ipB hp (le_refl ‖e‖)
    have hu : ‖U‖ ≤ 5 := (subB (hbL b w) (smulB hq hp)).trans
      (by nlinarith [norm_nonneg w])
    refine (absorb (norm_nonneg w) hwt ht (norm_nonneg N) (norm_nonneg a)
      (norm_nonneg Z) (area_nonneg P N)
      (pointwise dim L hn hbL P N e b w a Z α Q y t K l W he hQ (by linarith)
        ht hk hl hw unit normal tangent curl mixed comp)
      (cut_bound dim P U N b a w Z K l W t ht hwt hp hb hu hk hl hw)).trans ?_
    rw [ht2]
    change _ ≤ loss w Z N a + 8000000000 * c
    linarith only [loss_lower w Z N a]
  · have hx : max (1 - ‖w‖^2) 0 = 0 := max_eq_right (by nlinarith)
    simp only [cut, cutterms, diffcut, hx, zero_pow (by decide : 2 ≠ 0),
      zero_mul, mul_zero, neg_zero, sub_zero, Finset.sum_const_zero, zero_add]
    exact add_nonneg (loss_nonneg _ _ _ _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => loss_nonneg _ _ _ _))

end Bingham.Flux

namespace Bingham
open OMA.S_arxiv_2404_18333
variable {d : ℕ} {Ω : Set (Space d)}

/-! ## Local convolution and translation estimates -/

section
section
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {f g : X → ℝ}

abbrev n2 (μ : Measure X) (f : X → ℝ) := lpNorm f 2 μ
abbrev m2 (μ : Measure X) (f : X → ℝ) := MemLp f 2 μ

lemma n2_nn (μ : Measure X) (f : X → ℝ) : 0 ≤ n2 μ f := by
  unfold n2 lpNorm
  split <;> positivity

lemma n2_to (hf : m2 μ f) : ‖hf.toLp f‖ = n2 μ f :=
  (Lp.norm_toLp _ _).trans (toReal_eLpNorm hf.1)

lemma n2_eq (hf : m2 μ f) : n2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← n2_to hf,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,sq]

lemma n2_ip (hf : m2 μ f) (hg : m2 μ g) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma n2_mul (hf : m2 μ f) (hg : m2 μ g) :
    |∫ x, f x * g x ∂μ| ≤ n2 μ f * n2 μ g := by
  rw [← n2_ip hf hg, ← n2_to hf, ← n2_to hg]
  exact abs_real_inner_le_norm _ _

lemma n2_cg (h : f =ᵐ[μ] g) : n2 μ f = n2 μ g := by
  unfold n2 lpNorm
  by_cases hf : AEStronglyMeasurable f μ
  · simp only [if_pos hf, if_pos (hf.congr h), eLpNorm_congr_ae h]
  · simp only [if_neg hf, if_neg (show ¬ AEStronglyMeasurable g μ from fun hg => hf (hg.congr h.symm))]

lemma n2_le (hf : m2 μ f) (hg : m2 μ g) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    n2 μ f ≤ n2 μ g := by
  unfold n2
  rw [← toReal_eLpNorm hf.1,← toReal_eLpNorm hg.1]
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_mono_ae (by simpa only [Real.norm_eq_abs] using h))

lemma n2_bound (hf : m2 μ f) {C : ℝ}
    (h : ∀ g, m2 μ g → |∫ x, f x * g x ∂μ| ≤ C * n2 μ g) (hc : 0 ≤ C) :
    n2 μ f ≤ C := by
  have e := h f hf
  simp only [← sq,← n2_eq hf,abs_of_nonneg (sq_nonneg (n2 μ f))] at e
  nlinarith [n2_nn μ f]
end
end

abbrev Sc (d : ℕ) := Space d → ℝ

lemma n2_translate {f : Sc d} (hf : m2 volume f) :
    Tendsto (fun z => n2 volume (fun x => f (x-z) - f x)) (𝓝 0) (𝓝 0) := by
  let s := ContinuousMap.curry (⟨fun p : Space d × Space d => p.2-p.1,by fun_prop⟩ :
    C(Space d × Space d,Space d))
  have h (z : Space d) : MeasurePreserving (s z) volume volume :=
    measurePreserving_sub_right volume z
  let a := hf.toLp f
  let b := fun z => Lp.compMeasurePreserving (s z) (h z) a
  have cb : Continuous b := (continuous_const (y:=a)).compMeasurePreservingLp
    s.continuous h (by norm_num)
  have e (z : Space d) : ⇑(b z) =ᵐ[volume] fun x => f (x-z) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans ((h z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have e0 : b 0 = a := by
    apply Lp.ext
    exact (e 0).trans (by simpa using hf.coeFn_toLp.symm)
  have he (z : Space d) : n2 volume (fun x => f (x-z)-f x) = ‖b z - a‖ := by
    have hz : m2 volume (fun x => f (x-z)-f x) :=
      (hf.comp_measurePreserving (h z)).sub hf
    rw [← n2_to hz]
    rfl
  simp_rw [he]
  simpa only [Pi.sub_apply,e0,sub_self,norm_zero] using (cb.sub (continuous_const (y:=a))).norm.tendsto 0

def smoothBy (f κ : Sc d) := MeasureTheory.convolution f κ
  (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma smoothBy_eq (f κ : Sc d) (x : Space d) :
    smoothBy f κ x = ∫ z, f (x-z) * κ z := by
  rw [smoothBy, MeasureTheory.convolution_eq_swap]
  rfl

lemma smoothBy_int {f g κ : Sc d} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous κ) (hs : HasCompactSupport κ) :
    Integrable (Function.uncurry fun x z => f (x-z) * κ z * g x) (volume.prod volume) := by
  obtain ⟨c,hc'⟩ := hs.exists_bound_of_continuous hc
  have hi := hf.comp_neg
  have h := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hg.mul_prod hi)
  have hg' := h.bdd_mul (show AEStronglyMeasurable (fun p : Space d × Space d => κ p.2) _
    from (hc.comp continuous_snd).aestronglyMeasurable) (ae_of_all _ (fun p => hc' p.2))
  refine hg'.congr (ae_of_all _ fun p => ?_)
  change κ p.2 * (g p.1 * f (-(p.2-p.1))) = f (p.1-p.2) * κ p.2 * g p.1
  rw [neg_sub]
  ring

structure Kernel (κ : Sc d) : Prop where
  sm : ContDiff ℝ ∞ κ
  cs : HasCompactSupport κ
  nn : ∀ z, 0 ≤ κ z
  mass : ∫ z, κ z = 1

lemma Kernel.int {κ : Sc d} (k : Kernel κ) : Integrable κ :=
  k.sm.continuous.integrable_of_hasCompactSupport k.cs

lemma Kernel.smooth {κ f : Sc d} (k : Kernel κ) (hf : Integrable f) :
    ContDiff ℝ ∞ (smoothBy f κ) :=
  k.cs.contDiff_convolution_right _ hf.locallyIntegrable k.sm

lemma smoothBy_pair {f g κ : Sc d} (k : Kernel κ)
    (hf : m2 volume f) (hg : m2 volume g) (fi : Integrable f) (gi : Integrable g) :
    (∫ x, (smoothBy f κ x-f x)*g x) =
    ∫ z, (∫ x, (f (x-z)-f x)*g x) * κ z := by
  have hi := (smoothBy_int fi gi k.sm.continuous k.cs).sub
    ((hf.integrable_mul hg).mul_prod k.int)
  let h := fun x z => f (x-z)*κ z*g x - f x*g x*κ z
  have hu : Integrable (Function.uncurry h) (volume.prod volume) := hi
  refine Eq.trans ?_ ((integral_integral_swap hu).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have hix : Integrable (fun z => f (x-z)*κ z) :=
      (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
        (k.sm.continuous.memLp_of_hasCompactSupport k.cs : m2 volume κ)
    unfold h
    rw [integral_sub (hix.mul_const _) (k.int.const_mul _),integral_mul_const,
      integral_const_mul,k.mass,smoothBy_eq]
    ring
  · apply integral_congr_ae
    filter_upwards with z
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold h
    ring

lemma smoothBy_small {f g κ : Sc d} (k : Kernel κ)
    (hf : m2 volume f) (hg : m2 volume g) (fi : Integrable f) (gi : Integrable g)
    {δ : ℝ} (hs : ∀ z ∈ tsupport κ, n2 volume (fun x => f (x-z)-f x) ≤ δ) :
    |∫ x, (smoothBy f κ x-f x)*g x| ≤ δ * n2 volume g := by
  rw [smoothBy_pair k hf hg fi gi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (k.int.const_mul (δ * n2 volume g)) ?_).trans_eq
    (by rw [integral_const_mul,k.mass,mul_one])
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.nn z)]
  by_cases hx : z ∈ tsupport κ
  · refine mul_le_mul_of_nonneg_right ((n2_mul
      (show m2 volume (fun x => f (x-z)-f x) from
        (hf.comp_measurePreserving (measurePreserving_sub_right volume z)).sub hf) hg).trans ?_)
      (k.nn z)
    exact mul_le_mul_of_nonneg_right (hs z hx) (n2_nn _ _)
  · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero,le_refl]

structure Domain (Ω : Set (Space d)) : Prop where
  op : IsOpen Ω
  bd : Bornology.IsBounded Ω

lemma Domain.ms (h : Domain Ω) : MeasurableSet Ω := h.op.measurableSet
lemma Domain.fin (h : Domain Ω) : IsFiniteMeasure (vol Ω) :=
  isFiniteMeasure_restrict.mpr h.bd.measure_lt_top.ne
lemma Domain.ae (h : Domain Ω) : ∀ᵐ x ∂vol Ω, x ∈ Ω := ae_restrict_mem h.ms
lemma Domain.cm (h : Domain Ω) {f : Sc d} (hf : Continuous f) : m2 (vol Ω) f := by
  let := h.fin
  obtain ⟨c,hc⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable c (h.ae.mono fun x hx => hc x (subset_closure hx))

lemma Domain.zm (h : Domain Ω) {f : Sc d} (hf : m2 (vol Ω) f) :
    m2 volume (Ω.indicator f) := (memLp_indicator_iff_restrict h.ms).2 hf

lemma Domain.zi (h : Domain Ω) {f : Sc d} (hf : m2 (vol Ω) f) :
    Integrable (Ω.indicator f) := by
  let := h.fin
  exact (integrable_indicator_iff h.ms).2 (hf.integrable (by norm_num))

lemma Domain.zn (h : Domain Ω) {f : Sc d} (hf : m2 (vol Ω) f) :
    n2 volume (Ω.indicator f) = n2 (vol Ω) f := by
  unfold n2
  rw [← toReal_eLpNorm (h.zm hf).1,eLpNorm_indicator_eq_eLpNorm_restrict h.ms,
    toReal_eLpNorm hf.1]

def moll (Ω : Set (Space d)) (κ f : Sc d) := smoothBy (Ω.indicator f) κ

lemma moll_small (h : Domain Ω) {f : Sc d} (hf : m2 (vol Ω) f) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ κ : Sc d, Kernel κ → tsupport κ ⊆ Metric.ball 0 r →
      n2 (vol Ω) (moll Ω κ f - f) ≤ δ := by
  obtain ⟨ε,he,hb⟩ := Metric.eventually_nhds_iff.mp ((n2_translate (h.zm hf)).eventually
    (gt_mem_nhds hd))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with r hr
  intro κ hk hs
  have H := hk.smooth (h.zi hf)
  refine n2_bound ((h.cm H.continuous).sub hf) ?_ hd.le
  intro g hg
  have E := smoothBy_small hk (h.zm hf) (h.zm hg) (h.zi hf) (h.zi hg)
    (δ:=δ) (fun z hz => le_of_lt (hb (lt_trans (hs hz) hr)))
  rw [h.zn hg] at E
  refine le_trans (le_of_eq (congrArg abs ?_)) E
  rw [← integral_indicator h.ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω <;> simp [hx]

abbrev pd (j : Fin d) := coordinateDerivative j

lemma moll_exp (h : Domain Ω) (f κ : Sc d) (x : Space d) :
    moll Ω κ f x = ∫ y in Ω, f y * κ (x-y) := by
  rw [← integral_indicator h.ms]
  unfold moll smoothBy
  rw [MeasureTheory.convolution_lsmul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ω <;> simp [hy]

lemma moll_diff (h : Domain Ω) {f κ : Sc d} (hf : m2 (vol Ω) f) (k : Kernel κ)
    (i : Fin d) (x : Space d) :
    pd i (moll Ω κ f) x = moll Ω (pd i κ) f x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := (h.zi hf).locallyIntegrable
  have he := (k.cs.hasFDerivAt_convolution_right L hi (k.sm.of_le (by simp)) x).fderiv
  unfold pd coordinateDerivative moll smoothBy
  rw [he]
  exact MeasureTheory.convolution_precompR_apply L hi (k.cs.fderiv ℝ)
    (k.sm.continuous_fderiv (by simp)) x _

lemma moll_weak (h : Domain Ω) {f w κ : Sc d} (hf : m2 (vol Ω) f) (k : Kernel κ)
    (i : Fin d) (hw : IsWeakPartial Ω i f w) (x : Space d)
    (hs : ∀ z ∈ tsupport κ, x-z ∈ Ω) :
    pd i (moll Ω κ f) x = moll Ω κ w x := by
  let φ := fun y => κ (x-y)
  have hh : HasCompactSupport φ := k.cs.comp_homeomorph (Homeomorph.subLeft x)
  have hs' : tsupport φ ⊆ Ω := by
    intro y hy
    have hxy : x-y ∈ tsupport κ := tsupport_comp_subset_preimage κ
      (show Continuous (fun y => x-y) by fun_prop) hy
    simpa using hs (x-y) hxy
  have hφ : ContDiff ℝ ∞ φ := k.sm.comp (contDiff_const.sub contDiff_id)
  have e := hw φ hφ hh hs'
  have he (y : Space d) : coordinateDerivative i φ y = -pd i κ (x-y) := by
    have hv := ((k.sm.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    unfold coordinateDerivative pd φ
    simp [show fderiv ℝ (fun y => κ (x-y)) y = _ from hv.fderiv,coordinateDerivative]
  simp_rw [he,mul_neg,integral_neg] at e
  rw [moll_diff h hf k,moll_exp h,moll_exp h]
  exact neg_injective e

lemma kernel_in {x : Space d} {s : Set (Space d)} (hs : s ∈ 𝓝 x) :
    ∃ κ : Sc d, Kernel κ ∧ tsupport κ ⊆ s := by
  obtain ⟨r,hr,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed,b.hasCompactSupport_normed,b.nonneg_normed,
    b.integral_normed⟩,?_⟩
  rw [b.tsupport_normed_eq]
  exact hs'

def Inward (Ω U : Set (Space d)) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ κ : Sc d, Kernel κ ∧ tsupport κ ⊆ Metric.ball 0 r ∧
    ∀ y ∈ U, ∀ z ∈ tsupport κ, y-z ∈ Ω

lemma kernel_tube (h : Domain Ω) {U : Set (Space d)} (hc : IsCompact U)
    (hi : ∀ r : ℝ, 0 < r → ∃ z ∈ Metric.ball (0 : Space d) r, ∀ y ∈ U, y-z ∈ Ω) :
    Inward Ω U := by
  intro r hr
  obtain ⟨z,hz,hm⟩ := hi r hr
  obtain ⟨_,W,_,ho,hu,hw,hs⟩ := generalized_tube_lemma hc (isCompact_singleton (x:=z))
    (h.op.preimage (show Continuous (fun p : Space d × Space d => p.1-p.2) by fun_prop))
    (by rintro ⟨y,t⟩ ⟨hy,ht⟩; change t = z at ht; subst t; exact hm y hy)
  obtain ⟨κ,k,e⟩ := kernel_in (inter_mem (Metric.isOpen_ball.mem_nhds hz)
    (ho.mem_nhds (hw (mem_singleton z))))
  exact ⟨κ,k,e.trans inter_subset_left,fun y hy a ha =>
    hs (show (y,a) ∈ _ from ⟨hu hy,(e ha).2⟩)⟩

set_option maxHeartbeats 200000 in
lemma inward_boundary (h : Domain Ω) {ρ : Sc d} (hρ : ContDiff ℝ 3 ρ)
    (e : Ω = {x | ρ x < 0}) {x : Space d} (hx : fderiv ℝ ρ x ≠ 0) :
    ∃ U ∈ 𝓝 x, Inward Ω (U ∩ closure Ω) := by
  have ha : ∃ a, 0 < fderiv ℝ ρ x a := by
    by_contra! hn
    apply hx
    ext a
    have h1 := hn (-a)
    rw [map_neg] at h1
    exact le_antisymm (hn a) (neg_nonpos.mp h1)
  obtain ⟨a,ha⟩ := ha
  have hc : Continuous (fun p : Space d × ℝ => fderiv ℝ ρ (p.1-p.2 • a) a) :=
    ((hρ.continuous_fderiv (by norm_num)).comp (by fun_prop :
      Continuous (fun p : Space d × ℝ => p.1-p.2 • a))).clm_apply continuous_const
  have ho : IsOpen {p : Space d × ℝ | 0 < fderiv ℝ ρ (p.1-p.2 • a) a} :=
    isOpen_lt continuous_const hc
  obtain ⟨V,hv,W,hw,hs⟩ := mem_nhds_prod_iff.mp
    (ho.mem_nhds (x:=(x,(0:ℝ))) (by simpa using ha))
  obtain ⟨ε,he,he'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨Metric.closedBall x ε,Metric.closedBall_mem_nhds _ he,
    kernel_tube h ((isCompact_closedBall _ _).inter_right isClosed_closure) ?_⟩
  intro r hr
  have hh : ∀ᶠ t : ℝ in 𝓝 0, t • a ∈ Metric.ball 0 r :=
    (show Continuous (fun t : ℝ => t • a) by fun_prop).tendsto (0:ℝ)
      (Metric.isOpen_ball.mem_nhds (x:=(0:ℝ) • a) (by simpa using Metric.mem_ball_self (x:=(0:Space d)) hr))
  obtain ⟨δ,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hw hh)
  refine ⟨δ • a,(hd' (by simp [abs_of_pos hd])).2,?_⟩
  rintro y ⟨hy,hy'⟩
  have hy0 : ρ y ≤ 0 := by
    have hsub : closure Ω ⊆ {x | ρ x ≤ 0} := closure_minimal
      (by rw [e]; exact fun p h1 => (show ρ p < 0 from h1).le) (isClosed_le hρ.continuous continuous_const)
    exact hsub hy'
  have H : StrictAntiOn (fun t : ℝ => ρ (y-t • a)) (Icc 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hρ.continuous.comp (by fun_prop :
      Continuous (fun t : ℝ => y-t • a))).continuousOn
    intro t ht
    have hb := interior_subset ht
    have htW : t ∈ W := (hd' (by simp [abs_of_nonneg hb.1,hb.2])).1
    have hpos : 0 < fderiv ℝ ρ (y-t • a) a := hs
      (show (y,t) ∈ _ from ⟨he' hy,htW⟩)
    have hdv := ((hρ.differentiable (by norm_num)) (y-t • a)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const a).const_sub y)
    change deriv (ρ ∘ fun t : ℝ => y-t • a) t < _
    rw [hdv.deriv]
    simpa using hpos
  rw [e]
  exact (H ⟨le_rfl,hd.le⟩ ⟨hd.le,le_rfl⟩ hd).trans_le (by simpa using hy0)

lemma Domain.ofC (hc : IsC31Domain Ω) : Domain Ω := ⟨hc.1,hc.2.2.1⟩

lemma patch_inward (hc : IsC31Domain Ω) {x : Space d} (hx : x ∈ closure Ω) :
    ∃ U ∈ 𝓝 x, Inward Ω (U ∩ closure Ω) := by
  have h := Domain.ofC hc
  by_cases hm : x ∈ Ω
  · obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.op.mem_nhds hm)
    exact ⟨Metric.closedBall x r,Metric.closedBall_mem_nhds _ hr,
      kernel_tube h ((isCompact_closedBall _ _).inter_right isClosed_closure)
        (fun t ht => ⟨0,Metric.mem_ball_self ht,fun y hy => by
          rw [sub_zero]; exact hsub hy.1⟩)⟩
  obtain ⟨ρ,hρ,e,b⟩ := hc.2.2.2
  exact inward_boundary h hρ e (b x ⟨hx,fun h' => hm (interior_subset h')⟩).2.1

lemma glue (s : Set (Space d)) (hc : IsCompact s) (P : Sc d → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (loc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ φ : Sc d, ContDiff ℝ ∞ φ → tsupport φ ⊆ U → P φ) :
    ∃ θ : Sc d, ContDiff ℝ ∞ θ ∧ (∀ x ∈ s, θ =ᶠ[𝓝 x] 1) ∧ P θ := by
  let p := fun t : Set (Space d) => ∃ θ : Sc d,
      ContDiff ℝ ∞ θ ∧ (∀ x ∈ t, θ =ᶠ[𝓝 x] 1) ∧
      ∀ a : Sc d, ContDiff ℝ ∞ a → P (a*θ)
  suffices h : p s by
    obtain ⟨θ,hθ,e,f⟩ := h
    exact ⟨θ,hθ,e,by simpa using f 1 contDiff_const⟩
  refine hc.induction_on (p:=p) ⟨0,contDiff_const,by simp,fun a _ => by simpa using zero⟩ ?_ ?_ ?_
  · rintro t u h ⟨θ,hθ,e,f⟩
    exact ⟨θ,hθ,fun x hx => e x (h hx),f⟩
  · rintro t u ⟨a,ha,ea,fa⟩ ⟨b,hb,eb,fb⟩
    refine ⟨a+(1-a)*b,ha.add ((contDiff_const.sub ha).mul hb),?_,?_⟩
    · rintro x (hx|hx)
      · filter_upwards [ea x hx] with y hy
        simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,hy,sub_self,zero_mul,add_zero]
      · filter_upwards [eb x hx] with y hy
        simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,hy,Pi.one_apply,mul_one,add_sub_cancel]
    intro c h
    rw [mul_add,← mul_assoc]
    exact add _ _ (fa _ h) (fb _ (h.mul (contDiff_const.sub ha)))
  · intro x hx
    obtain ⟨U,hU,H⟩ := loc x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
    exact ⟨Metric.ball x b.rIn,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds _ b.rIn_pos),b,b.contDiff,fun _ h => b.eventuallyEq_one_of_mem_ball h,
      fun a ha => H (a*b) (ha.mul b.contDiff)
        (tsupport_mul_subset_right.trans (by rw [b.tsupport_eq];exact hsub))⟩

section
section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {C : ℝ}

structure Bdd (μ : Measure X) (f : X → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  m : AEStronglyMeasurable f μ
  b : ∀ᵐ x ∂μ, |f x| ≤ C

lemma Bdd.mul (h : Bdd μ f C) (hg : m2 μ g) : m2 μ (f*g) := by
  apply ((hg.norm).const_mul C).mono' (h.m.mul hg.1)
  filter_upwards [h.b] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma Bdd.of_le {D : ℝ} (h : Bdd μ f C) (he : C ≤ D) : Bdd μ f D :=
  ⟨h.nn.trans he,h.m,h.b.mono (fun _ hx => hx.trans he)⟩

lemma Bdd.est (h : Bdd μ f C) (hg : m2 μ g) : n2 μ (f*g) ≤ C*n2 μ g := by
  have le : n2 μ (f*g) ≤ n2 μ (C • g) := by
    refine n2_le (h.mul hg) (hg.const_smul C) ?_
    filter_upwards [h.b] with x hx
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h.nn]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  unfold n2 at *
  simpa [lpNorm_const_smul,Real.norm_eq_abs,abs_of_nonneg h.nn] using le

lemma n2_add (hf : m2 μ f) (g : X → ℝ) :
    n2 μ (f+g) ≤ n2 μ f + n2 μ g :=
  lpNorm_add_le hf (by norm_num)

lemma n2_sum {I : Type} [Fintype I] {a : I → X → ℝ} (hf : ∀ i, m2 μ (a i)) :
    n2 μ (fun x => ∑ i, a i x) ≤ ∑ i, n2 μ (a i) := by
  rw [show (fun x => ∑ i, a i x) = ∑ i, a i by ext x; rw [Finset.sum_apply]]
  exact lpNorm_sum_le (fun i _ => hf i) (by norm_num)

lemma finite_bound {I : Type} [Fintype I] (a : I → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i, a i ≤ C := by
  refine ⟨∑ i, |a i|,by positivity,fun i => (le_abs_self _).trans ?_⟩
  exact Finset.single_le_sum (f:=fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

lemma bdd_family {I : Type} [Fintype I] {a : I → X → ℝ}
    (h : ∀ i, ∃ C, Bdd μ (a i) C) : ∃ C, 0 ≤ C ∧ ∀ i, Bdd μ (a i) C := by
  choose c hc using h
  obtain ⟨C,hC,he⟩ := finite_bound c
  exact ⟨C,hC,fun i => (hc i).of_le (he i)⟩
end

lemma Domain.cb (h : Domain Ω) {f : Sc d} (hf : Continuous f) : ∃ C, Bdd (vol Ω) f C := by
  obtain ⟨c,hc⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|c|,abs_nonneg _,hf.aestronglyMeasurable,h.ae.mono fun x hx =>
    by simpa [Real.norm_eq_abs] using (hc x (subset_closure hx)).trans (le_abs_self c)⟩

lemma Domain.cm_mul (h : Domain Ω) {f g : Sc d} (hf : Continuous f) (hg : m2 (vol Ω) g) :
    m2 (vol Ω) (f*g) := (h.cb hf).choose_spec.mul hg

lemma pd_cont {f : Sc d} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hn : n ≠ 0) (i : Fin d) :
    Continuous (pd i f) :=
  (hf.continuous_fderiv hn).clm_apply continuous_const

lemma pd_add {f g : Sc d} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    pd i (f+g) = pd i f + pd i g := by
  ext x
  simp [pd,coordinateDerivative,fderiv_add (hf x) (hg x)]

lemma pd_mul {f g : Sc d} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    pd i (f*g) = f * pd i g + g * pd i f := by
  ext x
  simp [pd,coordinateDerivative,((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv]
end

/-! ## Weak calculus, density and the zero normal condition -/

section
abbrev Grad (d : ℕ) := Fin d → Sc d

structure Sob (Ω : Set (Space d)) (f : Sc d) (a : Grad d) : Prop where
  m : m2 (vol Ω) f
  dm : ∀ i, m2 (vol Ω) (a i)
  der : ∀ i, IsWeakPartial Ω i f (a i)

def Approx (Ω : Set (Space d)) (f : Sc d) (a : Grad d) :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : Sc d, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    n2 (vol Ω) (φ-f) ≤ ε ∧ ∀ i, n2 (vol Ω) (pd i φ - a i) ≤ ε

variable {f g : Sc d} {a b : Grad d}

lemma Approx.cg (h : Approx Ω f a) (ef : f =ᵐ[vol Ω] g)
    (ea : ∀ i, a i =ᵐ[vol Ω] b i) : Approx Ω g b := by
  intro ε he
  obtain ⟨φ,hφ,hc,e,dv⟩ := h ε he
  exact ⟨φ,hφ,hc,(n2_cg (EventuallyEq.rfl.sub ef.symm)).trans_le e,
     fun i => (n2_cg (EventuallyEq.rfl.sub (ea i).symm)).trans_le (dv i)⟩

lemma Approx.zero (Ω : Set (Space d)) : Approx Ω 0 0 := by
  intro ε he
  refine ⟨0,contDiff_const,by simp [HasCompactSupport],?_,?_⟩
  · simpa [n2] using he.le
  · intro i
    have e : pd i (0 : Sc d) = 0 := by ext; simp [pd,coordinateDerivative]
    simpa [n2,e] using he.le

lemma Approx.add (h : Domain Ω) (hf : Approx Ω f a) (hg : Approx Ω g b)
    (fm : m2 (vol Ω) f) (am : ∀ i, m2 (vol Ω) (a i)) :
    Approx Ω (f+g) (a+b) := by
  intro ε he
  obtain ⟨φ,hφ,hc,e,dv⟩ := hf (ε/2) (by positivity)
  obtain ⟨ψ,hψ,hd,e',dw⟩ := hg (ε/2) (by positivity)
  refine ⟨φ+ψ,hφ.add hψ,hc.add hd,?_,?_⟩
  · rw [add_sub_add_comm]
    exact (n2_add ((h.cm hφ.continuous).sub fm) _).trans (by linarith)
  · intro i
    rw [pd_add (hφ.differentiable (by simp)) (hψ.differentiable (by simp)), Pi.add_apply,
      add_sub_add_comm]
    exact (n2_add ((h.cm (pd_cont hφ (by simp) i)).sub (am i)) _).trans
      (by linarith [dv i,dw i])

def weighted (f : Sc d) (a : Grad d) (θ : Sc d) : Grad d :=
  fun i => θ * a i + pd i θ * f

lemma approx_patch (h : Domain Ω) (hf : Sob Ω f a) {U : Set (Space d)}
    (hi : Inward Ω (U ∩ closure Ω)) {θ : Sc d}
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ U) (hc : HasCompactSupport θ) :
    Approx Ω (θ*f) (weighted f a θ) := by
  intro ε he
  obtain ⟨C,hb⟩ := h.cb hθ.continuous
  obtain ⟨D,hD,hb'⟩ := bdd_family (fun i => h.cb (pd_cont hθ (by simp) i))
  have hC := hb.nn
  let δ := ε/(1+C+D)
  have hd : 0 < δ := by unfold δ; positivity
  have e : δ+C*δ+D*δ = ε := by
    calc
      _ = (1+C+D)*δ := by ring
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨r,hr,H,H'⟩ := (eventually_mem_nhdsWithin.and
    ((moll_small h hf.m hd).and (eventually_all.mpr (fun i => moll_small h (hf.dm i) hd)))).exists
  obtain ⟨κ,k,hk,ht⟩ := hi r hr
  let p := moll Ω κ f
  have hp : ContDiff ℝ ∞ p := k.smooth (h.zi hf.m)
  have mp := (h.cm hp.continuous).sub hf.m
  refine ⟨θ*p,hθ.mul hp,hc.mul_right,?_,?_⟩
  · rw [← mul_sub]
    exact (hb.est mp).trans (by nlinarith [show n2 (vol Ω) (p-f) ≤ δ from H κ k hk])
  intro i
  let q := moll Ω κ (a i)
  have mq : m2 (vol Ω) (q-a i) :=
    (h.cm (k.smooth (h.zi (hf.dm i))).continuous).sub (hf.dm i)
  have eq : pd i (θ*p)-weighted f a θ i =ᵐ[vol Ω] θ*(q-a i)+pd i θ*(p-f) := by
    rw [pd_mul (hθ.differentiable (by simp)) (hp.differentiable (by simp))]
    filter_upwards [h.ae] with x hx
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,weighted]
    by_cases ht' : x ∈ tsupport θ
    · rw [show pd i p x = q x from moll_weak h hf.m k i (hf.der i) x (ht x
        ⟨hs ht',subset_closure hx⟩)]
      ring
    · rw [image_eq_zero_of_notMem_tsupport ht']
      ring
  rw [n2_cg eq]
  refine (n2_add (hb.mul mq) _).trans ((add_le_add (hb.est mq) ((hb' i).est mp)).trans ?_)
  have h1 : n2 (vol Ω) (p-f) ≤ δ := H κ k hk
  have h2 : n2 (vol Ω) (q-a i) ≤ δ := H' i κ k hk
  nlinarith only [h1,h2,e,hd,hC,hD,mul_le_mul_of_nonneg_left h1 hD,
    mul_le_mul_of_nonneg_left h2 hC]
end

section
variable {f : Sc d} {a : Grad d}

theorem Sob.approx (hf : Sob Ω f a) (hc : IsC31Domain Ω) : Approx Ω f a := by
  have h := Domain.ofC hc
  let P := fun θ : Sc d => ContDiff ℝ ∞ θ ∧ Approx Ω (θ*f) (weighted f a θ)
  have zero : P 0 := by
    have h0 (i : Fin d) : pd i (0 : Sc d) = 0 := by ext; simp [pd,coordinateDerivative]
    have e : weighted f a 0 = 0 := by ext i x; simp [weighted,h0]
    exact ⟨contDiff_const,by rw [e,zero_mul];exact Approx.zero Ω⟩
  have plus : ∀ p q, P p → P q → P (p+q) := by
    rintro p q ⟨sp,hp⟩ ⟨sq,hq⟩
    have e : weighted f a (p+q) = weighted f a p + weighted f a q := by
      funext i
      simp only [weighted,Pi.add_apply,pd_add (sp.differentiable (by simp))
        (sq.differentiable (by simp)),add_mul]
      abel
    refine ⟨sp.add sq,?_⟩
    rw [e,add_mul]
    exact hp.add h hq (h.cm_mul sp.continuous hf.m)
      (fun i => (h.cm_mul sp.continuous (hf.dm i)).add (h.cm_mul (pd_cont sp (by simp) i) hf.m))
  have localP (x) (hx : x ∈ closure Ω) :
      ∃ U ∈ 𝓝 x, ∀ θ : Sc d, ContDiff ℝ ∞ θ → tsupport θ ⊆ U → P θ := by
    obtain ⟨U,hU,hi⟩ := patch_inward hc hx
    refine ⟨U ∩ Metric.closedBall x 1,inter_mem hU (Metric.closedBall_mem_nhds _ one_pos),?_⟩
    intro θ hθ hs
    exact ⟨hθ,approx_patch h hf hi hθ (hs.trans inter_subset_left)
      ((isCompact_closedBall x 1).of_isClosed_subset (isClosed_tsupport _)
        (hs.trans inter_subset_right))⟩
  obtain ⟨θ,_,he,_,ha⟩ := glue _ h.bd.isCompact_closure P zero plus localP
  apply ha.cg
  · filter_upwards [h.ae] with x hx
    rw [Pi.mul_apply,(he _ (subset_closure hx)).eq_of_nhds,Pi.one_apply,one_mul]
  · intro i
    filter_upwards [h.ae] with x hx
    have e := he x (subset_closure hx)
    simp [weighted,pd,coordinateDerivative,e.eq_of_nhds,e.fderiv_eq]
end

section
section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {F G : ℕ → X → ℝ} {f g : X → ℝ}

structure Cvg (μ : Measure X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop where
  m : m2 μ f
  seq : ∀ n, m2 μ (F n)
  lim : Tendsto (fun n => n2 μ (F n-f)) atTop (𝓝 0)

lemma Cvg.tends (h : Cvg μ F f) : Tendsto (fun n => (h.seq n).toLp (F n)) atTop
    (𝓝 (h.m.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← MemLp.toLp_sub,n2_to] using h.lim

lemma Cvg.ofLp (u : ∀ n, m2 μ (F n)) (v : m2 μ f)
    (h : Tendsto (fun n => (u n).toLp (F n)) atTop (𝓝 (v.toLp f))) : Cvg μ F f := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  exact ⟨v,u,by simpa only [← MemLp.toLp_sub,n2_to] using h⟩

lemma Cvg.pair (h : Cvg μ F f) (j : Cvg μ G g) :
    Tendsto (fun n => ∫ x, F n x * G n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  simpa only [n2_ip] using h.tends.inner (𝕜:=ℝ) j.tends

lemma Cvg.const (h : m2 μ f) : Cvg μ (fun _ => f) f :=
  ⟨h,fun _ => h,by simp [n2]⟩

lemma Cvg.add (h : Cvg μ F f) (j : Cvg μ G g) :
    Cvg μ (fun n => F n + G n) (f+g) := by
  apply ofLp (fun n => (h.seq n).add (j.seq n)) (h.m.add j.m)
  exact h.tends.add j.tends

lemma Cvg.mul (h : Cvg μ F f) {C : ℝ} (hg : Bdd μ g C) :
    Cvg μ (fun n => g * F n) (g*f) := by
  refine ⟨hg.mul h.m,fun n => hg.mul (h.seq n),?_⟩
  simp_rw [← mul_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.lim.const_mul C : Tendsto (fun n => C*n2 μ (F n-f)) atTop (𝓝 0))
    (fun _ => n2_nn _ _) (fun n => hg.est ((h.seq n).sub h.m))

lemma Cvg.inMeasure (h : Cvg μ F f) : TendstoInMeasure μ F atTop f := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (fun n => (h.seq n).1) h.m.1 ?_
  simpa only [n2,ofReal_lpNorm ((h.seq _).sub h.m),ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal h.lim

lemma Cvg.comp (h : Cvg μ F f) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Cvg μ (fun n => F (s n)) f := ⟨h.m,fun _ => h.seq _,h.lim.comp hs⟩
end

lemma Sob.seq {f : Sc d} {a : Grad d} (hf : Sob Ω f a) (hc : IsC31Domain Ω) :
    ∃ F : ℕ → Sc d, (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, HasCompactSupport (F n)) ∧
      Cvg (vol Ω) F f ∧ ∀ i, Cvg (vol Ω) (fun n => pd i (F n)) (a i) := by
  have h := Domain.ofC hc
  choose F sm cs hv hd using fun n : ℕ => hf.approx hc (1/(n+1 : ℝ)) (by positivity)
  refine ⟨F,sm,cs,⟨hf.m,fun n => h.cm (sm n).continuous,?_⟩,fun i =>
    ⟨hf.dm i,fun n => h.cm (pd_cont (sm n) (by simp) i),?_⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => n2_nn _ _) hv
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => n2_nn _ _) (fun n => hd n i)
end

section
variable {f g : Sc d} {a b : Grad d}

def boundaryPair (Ω : Set (Space d)) (a : Grad d) (g : Sc d)
    (f : Sc d) (b : Grad d) :=
  (∫ x in Ω, g x * f x) + ∑ i, ∫ x in Ω, a i x * b i x

def Green (Ω : Set (Space d)) (a : Grad d) (g : Sc d) : Prop :=
  ∀ f b, Sob Ω f b → boundaryPair Ω a g f b = 0

lemma green_of_smooth (hc : IsC31Domain Ω) (ha : ∀ i, m2 (vol Ω) (a i))
    (hg : m2 (vol Ω) g)
    (hp : ∀ φ : Sc d, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      boundaryPair Ω a g φ (fun i => pd i φ) = 0) : Green Ω a g := by
  intro f b hf
  obtain ⟨F,sm,cs,m,dm⟩ := hf.seq hc
  have h : Tendsto (fun n => boundaryPair Ω a g (F n) (fun i => pd i (F n))) atTop
      (𝓝 (boundaryPair Ω a g f b)) :=
    ((Cvg.const hg).pair m).add (tendsto_finsetSum _ (fun i _ => (Cvg.const (ha i)).pair (dm i)))
  exact tendsto_nhds_unique h (by simp only [fun n => hp _ (sm n) (cs n)];exact tendsto_const_nhds)

lemma zero_of_tests (h : Domain Ω) (hf : Integrable f (vol Ω))
    (he : ∀ φ : Sc d, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, f x * φ x) = 0) : f =ᵐ[vol Ω] 0 := by
  have e := h.op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (IntegrableOn.locallyIntegrableOn (μ:=volume) (s:=Ω) hf) (fun φ hφ hc hs => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h1 => hx (hs h1)),zero_smul])]
      simpa only [smul_eq_mul,mul_comm] using he φ hφ hc hs)
  exact (ae_restrict_iff' h.ms).mpr e

lemma sob_unique (h : Domain Ω) (hf : Sob Ω f a) (hg : Sob Ω f b) (i : Fin d) :
    a i =ᵐ[vol Ω] b i := by
  let := h.fin
  have e : a i - b i =ᵐ[vol Ω] 0 := by
    refine zero_of_tests h (((hf.dm i).sub (hg.dm i)).integrable (by norm_num)) ?_
    intro φ hφ hc hs
    have h1 := hf.der i φ hφ hc hs
    have h2 := hg.der i φ hφ hc hs
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub]
    · linarith
    · exact (hf.dm i).integrable_mul (h.cm hφ.continuous)
    · exact (hg.dm i).integrable_mul (h.cm hφ.continuous)
  exact e.mono fun x hx => sub_eq_zero.mp hx
end

section
variable {f g : Sc d} {a b : Grad d}

abbrev C1 (f : Sc d) := ContDiff ℝ 1 f
abbrev C2 (f : Sc d) := ContDiff ℝ 2 f
abbrev J (f : Sc d) : Grad d := fun i => pd i f

lemma c1_of_sm (hf : ContDiff ℝ ∞ f) : C1 f := hf.of_le (by simp)
lemma c1_of_c2 (hf : C2 f) : C1 f := hf.of_le (by norm_num)
lemma cd_c1 (h : C1 f) : Differentiable ℝ f := h.differentiable (by norm_num)
lemma pd_c1 (h : C1 f) (i : Fin d) : Continuous (pd i f) := pd_cont h one_ne_zero i

lemma pd_compact (h : HasCompactSupport f) (i : Fin d) : HasCompactSupport (pd i f) :=
  h.fderiv_apply ℝ _

lemma pd_supp (f : Sc d) (i : Fin d) : tsupport (pd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

lemma classical_ibp (hf : C1 f) (hg : C1 g) (i : Fin d)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ω) :
    (∫ x in Ω, f x * pd i g x) = -(∫ x in Ω, pd i f x * g x) := by
  have e1 : Integrable (fun x => pd i f x * g x) :=
    ((pd_c1 hf i).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have e2 : Integrable (fun x => f x * pd i g x) :=
    (hf.continuous.mul (pd_c1 hg i)).integrable_of_hasCompactSupport (pd_compact hc i).mul_left
  have e3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h1 => hx (hs (pd_supp g i h1))),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h1 => hx (hs h1)),mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable e1 e2 e3
    (fun x _ => cd_c1 hf x) (fun x _ => cd_c1 hg x)

lemma sob_c1 (h : Domain Ω) (hf : C1 f) : Sob Ω f (J f) :=
  ⟨h.cm hf.continuous,fun i => h.cm (pd_c1 hf i),fun i _ hφ hc hs =>
    classical_ibp hf (c1_of_sm hφ) i hc hs⟩

lemma sob_limit (h : Domain Ω) {F : ℕ → Sc d} {A : ℕ → Grad d}
    (hs : ∀ n, Sob Ω (F n) (A n)) (hv : Cvg (vol Ω) F f)
    (hd : ∀ i, Cvg (vol Ω) (fun n => A n i) (a i)) : Sob Ω f a := by
  refine ⟨hv.m,fun i => (hd i).m,?_⟩
  intro i φ hφ hc he
  have h1 := hv.pair (Cvg.const (h.cm (pd_c1 (c1_of_sm hφ) i)))
  have h2 := ((hd i).pair (Cvg.const (h.cm hφ.continuous))).neg
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun n =>
    (hs n).der i _ hφ hc he))) h2

lemma weak_of_sob (hc : IsC31Domain Ω) (hf : Sob Ω f a) (hg : C1 g)
    (hs : tsupport g ⊆ Ω) (i : Fin d) :
    (∫ x in Ω, f x * pd i g x) = -(∫ x in Ω, a i x * g x) := by
  have h := Domain.ofC hc
  have hcs : HasCompactSupport g := h.bd.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport g) (hs.trans subset_closure)
  obtain ⟨F,sm,_,m,dm⟩ := hf.seq hc
  exact tendsto_nhds_unique
    ((m.pair (Cvg.const (h.cm (pd_c1 hg i)))).congr' (Eventually.of_forall
      (fun n => classical_ibp (c1_of_sm (sm n)) hg i hcs hs)))
    (((dm i).pair (Cvg.const (h.cm hg.continuous))).neg)
end

section
variable {f g : Sc d} {a b : Grad d}

lemma Sob.cg (h : Sob Ω f a) (e : f =ᵐ[vol Ω] g)
    (j : ∀ i, a i =ᵐ[vol Ω] b i) : Sob Ω g b := by
  refine ⟨h.m.ae_eq e,fun i => (h.dm i).ae_eq (j i),?_⟩
  intro i φ hs hc he
  refine (integral_congr_ae ?_).trans ((h.der i _ hs hc he).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [e] with x hx;rw [hx]
  · filter_upwards [j i] with x hx;rw [hx]

lemma Sob.add (h : Sob Ω f a) (k : Sob Ω g b) : Sob Ω (f+g) (a+b) := by
  refine ⟨h.m.add k.m,fun i => (h.dm i).add (k.dm i),?_⟩
  intro i φ hs hc he
  have hp : m2 (vol Ω) φ := (hs.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hd : m2 (vol Ω) (pd i φ) :=
    ((pd_c1 (c1_of_sm hs) i).memLp_of_hasCompactSupport (pd_compact hc i)).restrict _
  simp only [Pi.add_apply,add_mul]
  rw [integral_add,integral_add,h.der i _ hs hc he,k.der i _ hs hc he,neg_add]
  · exact (h.dm i).integrable_mul hp
  · exact (k.dm i).integrable_mul hp
  · exact h.m.integrable_mul hd
  · exact k.m.integrable_mul hd

lemma Sob.smul (h : Sob Ω f a) (c : ℝ) : Sob Ω (c • f) (c • a) := by
  refine ⟨h.m.const_smul c,fun i => (h.dm i).const_smul c,?_⟩
  intro i φ hs hc he
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,h.der i _ hs hc he,mul_neg]

lemma Sob.neg (h : Sob Ω f a) : Sob Ω (-f) (-a) := by simpa using h.smul (-1)
lemma Sob.sub (h : Sob Ω f a) (k : Sob Ω g b) : Sob Ω (f-g) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
lemma Sob.zero (Ω : Set (Space d)) : Sob Ω 0 0 := by
  refine ⟨MemLp.zero,fun _ => MemLp.zero,?_⟩
  intro i φ _ _ _
  simp
lemma Sob.sum {I : Type} {s : Finset I} {F : I → Sc d} {A : I → Grad d}
    (h : ∀ i, Sob Ω (F i) (A i)) : Sob Ω (∑ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sob.zero Ω
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

lemma Sob.coeff (h : Sob Ω f a) (hc : IsC31Domain Ω) (k : C1 g) :
    Sob Ω (g*f) (weighted f a g) := by
  have m := Domain.ofC hc
  obtain ⟨F,sm,_,v,dv⟩ := h.seq hc
  have H (n : ℕ) : Sob Ω (g*F n) (weighted (F n) (J (F n)) g) := by
    have e : J (g*F n) = weighted (F n) (J (F n)) g := by
      funext i
      simp only [J,weighted,pd_mul (cd_c1 k) (cd_c1 (c1_of_sm (sm n))),mul_comm (F n)]
    rw [← e]
    exact sob_c1 m (k.mul (c1_of_sm (sm n)))
  have bg := (m.cb k.continuous).choose_spec
  exact sob_limit m H (v.mul bg) (fun i =>
    ((dv i).mul bg).add (v.mul (m.cb (pd_c1 k i)).choose_spec))

lemma Sob.ibp (h : Sob Ω f a) (k : Sob Ω g b) (hc : IsC31Domain Ω)
    {φ : Sc d} (hp : C1 φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    (∫ x in Ω, f x * (φ x * b i x + pd i φ x * g x)) =
    -(∫ x in Ω, a i x * (φ x * g x)) := by
  have m := Domain.ofC hc
  obtain ⟨G,sm,_,v,dv⟩ := k.seq hc
  have bg := (m.cb hp.continuous).choose_spec
  have bh := (m.cb (pd_c1 hp i)).choose_spec
  have hv := (Cvg.const h.m).pair (((dv i).mul bg).add (v.mul bh))
  have ht := ((Cvg.const (h.dm i)).pair (v.mul bg)).neg
  refine tendsto_nhds_unique (hv.congr' (Eventually.of_forall ?_)) ht
  intro n
  have e := weak_of_sob (g:=φ*G n) hc h (hp.mul (c1_of_sm (sm n))) (tsupport_mul_subset_left.trans hs) i
  rw [pd_mul (cd_c1 hp) (cd_c1 (c1_of_sm (sm n))),mul_comm (G n)] at e
  exact e
end

section
variable {f g : Sc d} {a b : Grad d}

lemma Sob.prod_ibp (h : Sob Ω f a) (k : Sob Ω g b) (hc : IsC31Domain Ω)
    {φ : Sc d} (hp : C1 φ) (hs : tsupport φ ⊆ Ω) (i : Fin d) :
    (∫ x in Ω, f x * g x * pd i φ x) =
    -(∫ x in Ω, (a i x * g x + f x * b i x) * φ x) := by
  have m := Domain.ofC hc
  have hi := h.ibp k hc hp hs i
  have h1 := h.m.integrable_mul (m.cm_mul hp.continuous (k.dm i))
  have h2 := h.m.integrable_mul (m.cm_mul (pd_c1 hp i) k.m)
  have h3 := (h.dm i).integrable_mul (m.cm_mul hp.continuous k.m)
  simp only [mul_add] at hi
  rw [integral_add] at hi
  · simp only [add_mul]
    have e (x : Space d) : f x * g x * pd i φ x = f x * (pd i φ x * g x) := by ring
    have e' (x : Space d) : a i x * g x * φ x = a i x * (φ x * g x) := by ring
    have e'' (x : Space d) : f x * b i x * φ x = f x * (φ x * b i x) := by ring
    simp_rw [e,e',e'']
    rw [integral_add]
    · linarith
    · exact h3
    · exact h1
  · exact h1
  · exact h2

lemma Sob.prod (h : Sob Ω f a) (k : Sob Ω g b) (hc : IsC31Domain Ω)
    (m : m2 (vol Ω) (f*g)) (dm : ∀ i, m2 (vol Ω) (a i * g + f * b i)) :
    Sob Ω (f*g) (fun i => a i * g + f * b i) :=
  ⟨m,dm,fun i _ hφ _ hs => h.prod_ibp k hc (c1_of_sm hφ) hs i⟩

lemma pd_two (h : C2 f) (i j : Fin d) (x : Space d) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  have h' : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hd := (h'.differentiable (by norm_num) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) (EuclideanSpace.single j (1:ℝ)) x)
  unfold pd coordinateDerivative
  rw [hd.fderiv]
  simp

lemma pd_comm (h : C2 f) (i j : Fin d) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  rw [pd_two h,pd_two h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma sob_pd_comm (h : Domain Ω) (hf : Sob Ω f a)
    {u : Fin d → Grad d} (hu : ∀ i, Sob Ω (a i) (u i)) (i j : Fin d) :
    u i j =ᵐ[vol Ω] u j i := by
  let := h.fin
  have w (i j) := (hu i).dm j
  have e : u i j - u j i =ᵐ[vol Ω] 0 := by
    refine zero_of_tests h (((w i j).sub (w j i)).integrable (by norm_num)) ?_
    intro φ hs hc he
    have eq (i j) : (∫ x in Ω, u i j x * φ x) =
        ∫ x in Ω, f x * pd i (pd j φ) x := by
      have H : ContDiff ℝ ∞ (pd j φ) :=
        (hs.fderiv_right (by simp)).clm_apply contDiff_const
      have E := hf.der i (pd j φ) H (pd_compact hc _) ((pd_supp _ _).trans he)
      rw [E]
      exact (neg_eq_iff_eq_neg.mp ((hu i).der j φ hs hc he).symm)
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub,eq,eq]
    · have sym : pd i (pd j φ) = pd j (pd i φ) := pd_comm (hs.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) _ _
      rw [sym,sub_self]
    · exact (w i j).integrable_mul (h.cm hs.continuous)
    · exact (w j i).integrable_mul (h.cm hs.continuous)
  exact e.mono fun x hx => sub_eq_zero.mp hx
end

section
abbrev Block (d : ℕ) := Fin d → Grad d
abbrev Mv (Ω : Set (Space d)) (v : Grad d) := ∀ i, m2 (vol Ω) (v i)
abbrev Ma (Ω : Set (Space d)) (A : Block d) := ∀ i, Mv Ω (A i)
abbrev Sv (Ω : Set (Space d)) (v : Grad d) (A : Block d) := ∀ i, Sob Ω (v i) (A i)
def tr (A : Block d) : Sc d := fun x => ∑ i, A i i x
def Tang (Ω : Set (Space d)) (v : Grad d) (A : Block d) : Prop :=
  Sv Ω v A ∧ Green Ω v (tr A)

def dot2 (Ω : Set (Space d)) (f g : Sc d) := ∫ x in Ω, f x * g x
def vdot (Ω : Set (Space d)) (v w : Grad d) := ∑ i, dot2 Ω (v i) (w i)
def adot (Ω : Set (Space d)) (A B : Block d) := ∑ i, vdot Ω (A i) (B i)
def energy (Ω : Set (Space d)) (v : Grad d) (A : Block d) :=
  vdot Ω v v + adot Ω A A

variable {v w : Grad d} {A B : Block d}

lemma dot_nn (f : Sc d) : 0 ≤ dot2 Ω f f := integral_nonneg (fun _ => mul_self_nonneg _)
lemma vdot_nn (v : Grad d) : 0 ≤ vdot Ω v v := Finset.sum_nonneg fun _ _ => dot_nn _
lemma adot_nn (A : Block d) : 0 ≤ adot Ω A A := Finset.sum_nonneg fun _ _ => vdot_nn _
lemma tr_m (h : Ma Ω A) : m2 (vol Ω) (tr A) :=
  memLp_finsetSum _ (fun i _ => h i i)
lemma Sv.mv (h : Sv Ω v A) : Mv Ω v := fun i => (h i).m
lemma Sv.ma (h : Sv Ω v A) : Ma Ω A := fun i => (h i).dm

lemma tr_pair (ha : Ma Ω A) {φ : Sc d} (hφ : m2 (vol Ω) φ) :
    dot2 Ω (tr A) φ = ∑ i, dot2 Ω (A i i) φ := by
  unfold dot2 tr
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  exact fun i _ => (ha i i).integrable_mul hφ

lemma Green.tr_iff (ha : Ma Ω A) :
    Green Ω v (tr A) ↔ ∀ f a, Sob Ω f a →
      (∑ i, dot2 Ω (A i i) f) + vdot Ω v a = 0 := by
  have e {f a} (h : Sob Ω f a) :
      boundaryPair Ω v (tr A) f a = (∑ i, dot2 Ω (A i i) f) + vdot Ω v a :=
    congrArg (· + vdot Ω v a) (tr_pair ha h.m)
  exact ⟨fun H f a h => (e h).symm.trans (H f a h),fun H f a h =>
    (e h).trans (H f a h)⟩

lemma from_h1 (hc : IsC31Domain Ω) {u : Field d} {D : Gradient d}
    (hu : IsH1WithGradient Ω u D) (hn : HasZeroDivergenceAndNormalTrace Ω u) :
    Tang Ω (fun i x => u x i) (fun i j x => D x i j) ∧
    tr (fun i j x => D x i j) =ᵐ[vol Ω] 0 := by
  let v := fun i x => u x i
  let A := fun i j x => D x i j
  have h := Domain.ofC hc
  have hv : Sv Ω v A := fun i =>
    ⟨hu.1 i,fun j => (hu.2 i j).1,fun j => (hu.2 i j).2⟩
  have e (φ : Sc d) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
      vdot Ω v (J φ) = 0 := by
    have E := hn φ hφ hcs
    rw [integral_finsetSum] at E
    · exact E
    · exact fun i _ => (hv.mv i).integrable_mul (h.cm (pd_c1 (c1_of_sm hφ) i))
  let := h.fin
  have hz : tr A =ᵐ[vol Ω] 0 := by
    refine zero_of_tests h ((tr_m hv.ma).integrable (by norm_num)) ?_
    intro φ hφ cs hs
    change dot2 Ω (tr A) φ = 0
    rw [tr_pair hv.ma (h.cm hφ.continuous)]
    have hh (i) : dot2 Ω (A i i) φ = -dot2 Ω (v i) (J φ i) :=
      neg_eq_iff_eq_neg.mp ((hv i).der i _ hφ cs hs).symm
    simp_rw [hh,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (e _ hφ cs)
  refine ⟨⟨hv,green_of_smooth hc hv.mv (tr_m hv.ma) ?_⟩,hz⟩
  intro φ hφ cs
  change dot2 Ω (tr A) φ + vdot Ω v (J φ) = 0
  rw [e φ hφ cs,add_zero]
  exact integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])
end

section
abbrev Slot (d : ℕ) := Fin d × Option (Fin d)
abbrev Amb (Ω : Set (Space d)) := PiLp 2 (fun _ : Slot d => Sq Ω)
abbrev Ev (Ω : Set (Space d)) := Amb Ω →L[ℝ] Sq Ω

def atV (Ω : Set (Space d)) (i : Fin d) : Ev Ω := PiLp.proj 2 _ (i,none)
def atA (Ω : Set (Space d)) (i j : Fin d) : Ev Ω := PiLp.proj 2 _ (i,some j)

structure Carr (p : Amb Ω) (v : Grad d) (A : Block d) : Prop where
  vEq : ∀ i, ⇑(atV Ω i p) =ᵐ[vol Ω] v i
  aEq : ∀ i j, ⇑(atA Ω i j p) =ᵐ[vol Ω] A i j

variable {p q : Amb Ω} {v w : Grad d} {A B : Block d}

lemma Carr.mv (h : Carr p v A) : Mv Ω v := fun i =>
  (Lp.memLp _).ae_eq (h.vEq i)
lemma Carr.ma (h : Carr p v A) : Ma Ω A := fun i j =>
  (Lp.memLp _).ae_eq (h.aEq i j)
lemma exists_carr (hv : Mv Ω v) (ha : Ma Ω A) : ∃ p : Amb Ω, Carr p v A := by
  let c : Slot d → Sq Ω := fun
    | (i,none) => (hv i).toLp (v i)
    | (i,some j) => (ha i j).toLp (A i j)
  exact ⟨WithLp.toLp 2 c,fun i => (hv i).coeFn_toLp,fun i j => (ha i j).coeFn_toLp⟩

lemma inner_eq {f g : Sc d} {a b : Sq Ω} (ha : ⇑a =ᵐ[vol Ω] f) (hb : ⇑b =ᵐ[vol Ω] g) :
    ⟪a,b⟫ = dot2 Ω f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma Carr.ip (h : Carr p v A) (k : Carr q w B) :
    ⟪p,q⟫ = vdot Ω v w + adot Ω A B := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun i _ => inner_eq (h.vEq i) (k.vEq i)))
    (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => inner_eq (h.aEq i j) (k.aEq i j))))

lemma Carr.en (h : Carr p v A) : ‖p‖^2 = energy Ω v A :=
  (real_inner_self_eq_norm_sq p).symm.trans (h.ip h)

def testEv (l : Ev Ω) {f : Sc d} (hf : m2 (vol Ω) f) : Amb Ω →L[ℝ] ℝ :=
  (innerSL ℝ (hf.toLp f)).comp l

lemma testEv_eq (l : Ev Ω) {f g : Sc d} (hf : m2 (vol Ω) f) (hp : ⇑(l p) =ᵐ[vol Ω] g) :
    testEv l hf p = dot2 Ω g f := by
  change ⟪hf.toLp f,l p⟫ = _
  rw [real_inner_comm]
  exact inner_eq hp hf.coeFn_toLp

def ann (Ω : Set (Space d)) (l : Amb Ω →L[ℝ] ℝ) :=
  ∀ (p : Amb Ω) v A, Carr p v A → Tang Ω v A → l p = 0

def graph (Ω : Set (Space d)) : Submodule ℝ (Amb Ω) :=
  ⨅ l : {l : Amb Ω →L[ℝ] ℝ // ann Ω l}, LinearMap.ker l.val.toLinearMap

lemma graph_closed (Ω : Set (Space d)) : IsClosed (graph Ω : Set (Amb Ω)) := by
  unfold graph
  rw [Submodule.coe_iInf]
  exact isClosed_iInter (fun l => l.val.isClosed_ker)

lemma Tang.mem (h : Tang Ω v A) (p' : Carr p v A) : p ∈ graph Ω :=
  (Submodule.mem_iInf _).mpr fun l => l.property p v A p' h

lemma graph_ann (hp : p ∈ graph Ω) {l : Amb Ω →L[ℝ] ℝ} (hl : ann Ω l) : l p = 0 :=
  (Submodule.mem_iInf _).mp hp ⟨l,hl⟩
end

/-! ## A coercive linear resolvent on tangent fields -/

section
variable {p : Amb Ω} {v : Grad d} {A : Block d}

lemma Carr.sv (h : Carr p v A) (hp : p ∈ graph Ω) : Sv Ω v A := by
  intro i
  refine ⟨h.mv i,h.ma i,?_⟩
  intro j φ hs hc he
  have hv : m2 (vol Ω) φ := (hs.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hd : m2 (vol Ω) (pd j φ) :=
    ((pd_c1 (c1_of_sm hs) j).memLp_of_hasCompactSupport (pd_compact hc j)).restrict _
  let l := testEv (atV Ω i) hd + testEv (atA Ω i j) hv
  have e {q : Amb Ω} {w B} (hq : Carr q w B) :
      l q = dot2 Ω (w i) (pd j φ) + dot2 Ω (B i j) φ := by
    rw [show l q = _ from add_apply _ _ _,
      testEv_eq _ _ (hq.vEq i),testEv_eq _ _ (hq.aEq i j)]
  have hl : ann Ω l := by
    intro q w B hh k
    rw [e hh]
    exact eq_neg_iff_add_eq_zero.mp ((k.1 i).der j _ hs hc he)
  exact eq_neg_iff_add_eq_zero.mpr ((e h).symm.trans (graph_ann hp hl))

lemma Carr.tang (h : Carr p v A) (hp : p ∈ graph Ω) : Tang Ω v A := by
  refine ⟨h.sv hp,(Green.tr_iff h.ma).mpr ?_⟩
  intro f a hf
  let l := (∑ i, testEv (atA Ω i i) hf.m) + ∑ i, testEv (atV Ω i) (hf.dm i)
  have e {q : Amb Ω} {w B} (hq : Carr q w B) :
      l q = (∑ i, dot2 Ω (B i i) f) + vdot Ω w a := by
    unfold l vdot
    simp only [add_apply,sum_apply]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => testEv_eq _ _ (hq.aEq i i))
      (Finset.sum_congr rfl fun i _ => testEv_eq _ _ (hq.vEq i))
  have hl : ann Ω l := by
    intro q w B hh k
    rw [e hh]
    exact (Green.tr_iff hh.ma).mp k.2 f a hf
  exact (e h).symm.trans (graph_ann hp hl)

lemma exists_tang (p : graph Ω) : ∃ v A, Carr p.val v A ∧ Tang Ω v A := by
  have h : Carr p.val (fun i => ⇑(atV Ω i p.val)) (fun i j => ⇑(atA Ω i j p.val)) :=
    ⟨fun _ => EventuallyEq.rfl,fun _ _ => EventuallyEq.rfl⟩
  exact ⟨_,_,h,h.tang p.property⟩
end

section
section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Bi (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def coupling (U W : E →L[ℝ] V) : Bi E :=
  (innerSL ℝ (E:=V)).bilinearComp U W

lemma coupling_apply (U W : E →L[ℝ] V) (x y : E) :
    coupling U W x y = ⟪U x,W y⟫ := rfl

lemma lax [CompleteSpace E] {B : Bi E} (h : IsCoercive B) (F : E →L[ℝ] ℝ) :
    ∃ x, ∀ y, B x y = F y := by
  let e := h.continuousLinearEquivOfBilin
  let z := (InnerProductSpace.toDual ℝ E).symm F
  refine ⟨e.symm z,fun y => ?_⟩
  rw [← h.continuousLinearEquivOfBilin_apply]
  change ⟪e (e.symm z),y⟫ = _
  rw [e.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

lemma regularize [CompleteSpace E] (M : E →L[ℝ] V) (Q : Bi E) {C : ℝ}
    (hQ : ∀ x : E, ‖x‖^2 - C*‖x‖*‖M x‖ ≤ Q x x) (z : E) :
    ∃ R t₀ : ℝ, 0 ≤ R ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ x : E, ‖x‖ ≤ R ∧ ∀ y : E, ⟪M x,M y⟫ + t*Q x y = ⟪M z,M y⟫ := by
  let t₀ := 1 / (1+C^2)
  refine ⟨‖z‖ + 2*‖Q z‖,t₀,by positivity,by unfold t₀; positivity,?_⟩
  intro t ht ht'
  let B := coupling M M + t • Q
  have e (x y : E) : B x y = ⟪M x,M y⟫ + t*Q x y := rfl
  have hl (x : E) : t/2 * ‖x‖ * ‖x‖ ≤ B x x := by
    rw [e,real_inner_self_eq_norm_sq]
    have h1 := (le_div_iff₀ (by positivity : 0 < 1+C^2)).mp ht'
    have h2 := mul_le_mul_of_nonneg_right (show t*C^2 ≤ 1 by linarith) (sq_nonneg ‖M x‖)
    linarith only [mul_le_mul_of_nonneg_left (hQ x) ht.le,h2,
      mul_nonneg ht.le (sq_nonneg (‖x‖-C*‖M x‖)),sq_nonneg ‖M x‖]
  have hB : IsCoercive B := ⟨_,by positivity,hl⟩
  obtain ⟨w,hw⟩ := lax hB (-(t • Q z))
  have h : t/2*‖w‖*‖w‖ ≤ t*(‖Q z‖*‖w‖) := by
    apply (hl w).trans
    rw [hw]
    change -(t * Q z w) ≤ _
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ((Q z).le_opNorm w)) ht.le
  have hw' : ‖w‖ ≤ 2*‖Q z‖ := by
    have h2 : ‖w‖^2 / 2 ≤ ‖Q z‖ * ‖w‖ :=
      le_of_mul_le_mul_left (by linarith only [h] :
        t * (‖w‖^2/2) ≤ t*(‖Q z‖*‖w‖)) ht
    nlinarith [norm_nonneg w,norm_nonneg (Q z)]
  refine ⟨z+w,(norm_add_le _ _).trans (by linarith),fun y => ?_⟩
  rw [← e,map_add,add_apply,hw,e]
  change _ + -(t * Q z y) = _
  ring
end
end

section
lemma n2_Lp (f : Sq Ω) : n2 (vol Ω) ⇑f = ‖f‖ := by
  rw [← n2_to (Lp.memLp f),Lp.toLp_coeFn]

lemma Bdd.multiplier {f : Sc d} {C : ℝ} (hf : Bdd (vol Ω) f C) :
    ∃ op : Sq Ω →L[ℝ] Sq Ω, ∀ p : Sq Ω, ⇑(op p) =ᵐ[vol Ω] f * ⇑p := by
  let a := fun p : Sq Ω => (hf.mul (Lp.memLp p)).toLp (f * ⇑p)
  have e (p : Sq Ω) : ⇑(a p) =ᵐ[vol Ω] f * ⇑p := (hf.mul (Lp.memLp p)).coeFn_toLp
  let l : Sq Ω →ₗ[ℝ] Sq Ω := {
    toFun := a
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [e (x+y),Lp.coeFn_add x y,Lp.coeFn_add (a x) (a y),e x,e y]
        with z a1 a2 a3 a4 a5
      simp only [Pi.mul_apply,Pi.add_apply] at *
      rw [a1,a2,a3,a4,a5,mul_add]
    map_smul' := by
      intro r x
      change a (r • x) = r • a x
      apply Lp.ext
      filter_upwards [e (r • x),Lp.coeFn_smul r x,Lp.coeFn_smul r (a x),e x]
        with z a1 a2 a3 a4
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at *
      rw [a1,a2,a3,a4];ring }
  have h (p : Sq Ω) : ‖l p‖ ≤ C * ‖p‖ := by
    change ‖a p‖ ≤ _
    rw [← n2_Lp, n2_cg (e p),← n2_Lp p]
    exact hf.est (Lp.memLp p)
  exact ⟨l.mkContinuous C h,e⟩

def LinOp (Ω : Set (Space d)) (F : Grad d → Block d → Sc d) :=
  ∃ l : Ev Ω, ∀ {p : Amb Ω} {v A}, Carr p v A → ⇑(l p) =ᵐ[vol Ω] F v A

variable {F G : Grad d → Block d → Sc d}
lemma LinOp.val (Ω : Set (Space d)) (i : Fin d) : LinOp Ω (fun v _ => v i) :=
  ⟨atV Ω i,fun h => h.vEq i⟩
lemma LinOp.grad (Ω : Set (Space d)) (i j : Fin d) : LinOp Ω (fun _ A => A i j) :=
  ⟨atA Ω i j,fun h => h.aEq i j⟩
lemma LinOp.mem {v A} (h : LinOp Ω F) (hv : Mv Ω v) (ha : Ma Ω A) : m2 (vol Ω) (F v A) := by
  obtain ⟨p,hp⟩ := exists_carr hv ha
  exact (Lp.memLp _).ae_eq (h.choose_spec hp)

lemma LinOp.add (h : LinOp Ω F) (k : LinOp Ω G) : LinOp Ω (fun v A => F v A + G v A) :=
  ⟨h.choose+k.choose,fun hp =>
    (Lp.coeFn_add _ _).trans ((h.choose_spec hp).add (k.choose_spec hp))⟩

lemma LinOp.sub (h : LinOp Ω F) (k : LinOp Ω G) : LinOp Ω (fun v A => F v A - G v A) :=
  ⟨h.choose-k.choose,fun hp =>
    (Lp.coeFn_sub _ _).trans ((h.choose_spec hp).sub (k.choose_spec hp))⟩

lemma LinOp.cmul (h : LinOp Ω F) (m : Domain Ω) {g : Sc d} (hg : Continuous g) :
    LinOp Ω (fun v A => g * F v A) := by
  obtain ⟨l,e⟩ := (m.cb hg).choose_spec.multiplier
  exact ⟨l.comp h.choose,fun hp => (e _).trans (EventuallyEq.rfl.mul (h.choose_spec hp))⟩

lemma LinOp.sum {I : Type} [Fintype I] {f : I → Grad d → Block d → Sc d}
    (h : ∀ i, LinOp Ω (f i)) :
    LinOp Ω (fun v A x => ∑ i, f i v A x) := by
  refine ⟨∑ i, (h i).choose,?_⟩
  intro p v A hp
  rw [sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => (h i).choose_spec hp)] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i
end

section
abbrev HL (Ω : Set (Space d)) := PiLp 2 (fun _ : Fin d => Sq Ω)
abbrev MassMap (Ω : Set (Space d)) := graph Ω →L[ℝ] HL Ω

def gather (l : Fin d → Ev Ω) : MassMap Ω :=
  ((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi l)).comp (graph Ω).subtypeL

def mass (Ω : Set (Space d)) : MassMap Ω := gather (atV Ω)
abbrev Low (d : ℕ) := Grad d → Block d → Grad d
abbrev LowLin (Ω : Set (Space d)) (L : Low d) := ∀ i, LinOp Ω (fun v A => L v A i)

def LowLin.map {L : Low d} (h : LowLin Ω L) : MassMap Ω :=
  gather (fun i => (h i).choose)

variable {p q : graph Ω} {v w : Grad d} {A B : Block d}
lemma mass_eq (h : Carr p.val v A) (k : Carr q.val w B) :
    ⟪mass Ω p,mass Ω q⟫ = vdot Ω v w := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => inner_eq (h.vEq i) (k.vEq i)

lemma graph_en (h : Carr p.val v A) :
    ‖p‖^2 = ‖mass Ω p‖^2 + adot Ω A A := by
  rw [← real_inner_self_eq_norm_sq (mass Ω p),mass_eq h h]
  exact h.en

lemma lower_eq {L : Low d} (a : LowLin Ω L) (h : Carr p.val v A) (k : Carr q.val w B) :
    ⟪a.map p,mass Ω q⟫ = vdot Ω (L v A) w := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => inner_eq ((a i).choose_spec h) (k.vEq i)

def toA (Ω : Set (Space d)) (i j : Fin d) :=
  (atA Ω i j).comp (graph Ω).subtypeL

def form_of (R : Block d → Block d)
    (h : ∀ i j, LinOp Ω (fun _ A => R A i j)) : Bi (graph Ω) :=
  ∑ i, ∑ j, coupling ((h i j).choose.comp (graph Ω).subtypeL) (toA Ω i j)

lemma form_of_eq (R : Block d → Block d)
    (e : ∀ i j, LinOp Ω (fun _ A => R A i j)) (h : Carr p.val v A) (k : Carr q.val w B) :
    form_of R e p q = adot Ω (R A) B := by
  simp only [form_of,sum_apply,coupling_apply,adot,vdot]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    inner_eq ((e i j).choose_spec h) (k.aEq i j)

lemma garding (u : graph Ω) (F : Bi (graph Ω)) (N : MassMap Ω)
    (ep : ‖u‖^2 ≤ ‖mass Ω u‖^2 + F u u) :
    ‖u‖^2 - (1+‖N‖)*‖u‖*‖mass Ω u‖ ≤ (F + coupling N (mass Ω)) u u := by
  have hh : ‖mass Ω u‖ ≤ ‖u‖ := by
    obtain ⟨v,A,h,_⟩ := exists_tang u
    nlinarith [graph_en h,adot_nn (Ω:=Ω) A,norm_nonneg u,norm_nonneg (mass Ω u)]
  have e := (abs_real_inner_le_norm (N u) (mass Ω u)).trans
    (mul_le_mul_of_nonneg_right (N.le_opNorm u) (norm_nonneg _))
  change _ ≤ F u u + ⟪N u,mass Ω u⟫
  linarith only [ep, (neg_le_abs _).trans e,mul_le_mul_of_nonneg_right hh (norm_nonneg (mass Ω u))]
end

structure Elliptic (Ω : Set (Space d)) (R : Block d → Block d) (L : Low d) : Prop where
  principal : ∀ i j, LinOp Ω (fun _ A => R A i j)
  lower : LowLin Ω L
  pos : ∀ A, Ma Ω A → adot Ω A A ≤ adot Ω (R A) A

def WeakRes (Ω : Set (Space d)) (R : Block d → Block d) (L : Low d)
    (u : Grad d) (t : ℝ) (v : Grad d) (A : Block d) :=
  Tang Ω v A ∧ ∀ w B, Tang Ω w B →
    vdot Ω v w + t*(adot Ω (R A) B + vdot Ω (L v A) w) = vdot Ω u w

theorem weak_resolvent {R : Block d → Block d} {L : Low d}
    (ell : Elliptic Ω R L) {u : Grad d} {D : Block d} (hu : Tang Ω u D) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ v A, WeakRes Ω R L u t v A ∧ energy Ω v A ≤ C^2 := by
  let : CompleteSpace (graph Ω) := (graph_closed Ω).completeSpace_coe
  obtain ⟨p,hp⟩ := exists_carr hu.1.mv hu.1.ma
  let z : graph Ω := ⟨p,hu.mem hp⟩
  let F := form_of R ell.principal
  let N := ell.lower.map
  have H (x : graph Ω) : ‖x‖^2 ≤ ‖mass Ω x‖^2 + F x x := by
    obtain ⟨v,A,h,_⟩ := exists_tang x
    unfold F
    rw [graph_en h,form_of_eq _ _ h h]
    exact add_le_add le_rfl (ell.pos A h.ma)
  obtain ⟨C,t₀,e,h0,B⟩ := regularize (mass Ω) (F + coupling N (mass Ω))
    (fun x => garding x F N (H x)) z
  refine ⟨C,t₀,e,h0,?_⟩
  intro t ht h
  obtain ⟨x,b,k⟩ := B t ht h
  obtain ⟨v,A,hv,a⟩ := exists_tang x
  refine ⟨v,A,⟨a,?_⟩,hv.en.symm.trans_le (pow_le_pow_left₀ (norm_nonneg x) b _)⟩
  intro w W hw
  obtain ⟨q,hq⟩ := exists_carr hw.1.mv hw.1.ma
  let y : graph Ω := ⟨q,hw.mem hq⟩
  have E := k y
  change ⟪mass Ω x,mass Ω y⟫ +
    t*(form_of R ell.principal x y + ⟪ell.lower.map x,mass Ω y⟫) = ⟪mass Ω z,mass Ω y⟫ at E
  rw [mass_eq (q:=y) hv hq,form_of_eq _ _ (q:=y) hv hq,lower_eq _ (q:=y) hv hq,
    mass_eq (p:=z) (q:=y) hp hq] at E
  exact E

abbrev Cube (d : ℕ) := Fin d → Block d

def ax (G : Block d) (a : Grad d) : Grad d :=
  fun j x => ∑ k, G j k x * a k x

def lead (G A : Block d) : Block d := fun i => ax G (A i)
def zv (Z : Cube d) (v : Grad d) : Block d :=
  fun i j x => ∑ k, Z i j k x * v k x

def low (G : Block d) (Z : Cube d) : Low d := fun v A i x =>
  ∑ j, ∑ k, (pd j (G i k) x * A j k x -
   (pd j (Z i j k) x * v k x + Z i j k x * A k j x))

def matE (G : Block d) (x : Space d) (a b : Fin d → ℝ) :=
  ∑ j, (∑ k, G j k x * a k) * b j

def PD (Ω : Set (Space d)) (G : Block d) :=
  ∀ x ∈ Ω, ∀ a : Fin d → ℝ, (∑ i, a i * a i) ≤ matE G x a a
abbrev Cmat (G : Block d) := ∀ i j, C1 (G i j)
abbrev Ccube (Z : Cube d) := ∀ i, Cmat (Z i)

lemma ax_m (h : Domain Ω) {G : Block d} (hg : Cmat G)
    {a : Grad d} (ha : Mv Ω a) : Mv Ω (ax G a) :=
  fun j => memLp_finsetSum _ fun k _ => h.cm_mul (hg j k).continuous (ha k)

lemma vdot_eq {v w : Grad d} (hv : Mv Ω v) (hw : Mv Ω w) :
    vdot Ω v w = ∫ x in Ω, ∑ i, v i x * w i x := by
  rw [integral_finsetSum]
  · rfl
  · exact fun i _ => (hv i).integrable_mul (hw i)

lemma vdot_int {v w : Grad d} (hv : Mv Ω v) (hw : Mv Ω w) :
    Integrable (fun x => ∑ i, v i x * w i x) (vol Ω) :=
  integrable_finsetSum _ fun i _ => (hv i).integrable_mul (hw i)

lemma pd_ax (h : Domain Ω) {G : Block d} (hg : Cmat G) (hp : PD Ω G)
    {a : Grad d} (ha : Mv Ω a) : vdot Ω a a ≤ vdot Ω (ax G a) a := by
  have hm := ax_m h hg ha
  rw [vdot_eq ha ha,vdot_eq hm ha]
  exact integral_mono_ae (vdot_int ha ha) (vdot_int hm ha)
    (h.ae.mono fun x hx => hp x hx (fun i => a i x))

lemma lead_lin (h : Domain Ω) {G : Block d} (hg : Cmat G) (i j : Fin d) :
    LinOp Ω (fun _ A => lead G A i j) :=
  LinOp.sum (f:=fun k _ A => G j k * A i k) fun k =>
    (LinOp.grad Ω i k).cmul h (hg j k).continuous

lemma low_lin (h : Domain Ω) {G : Block d} {Z : Cube d} (hg : Cmat G) (hz : Ccube Z) :
    LowLin Ω (low G Z) := by
  intro i
  let f := fun j k (v : Grad d) (A : Block d) =>
    pd j (G i k) * A j k - (pd j (Z i j k) * v k + Z i j k * A k j)
  refine LinOp.sum (f:=fun j v A x => ∑ k, f j k v A x) (fun j => LinOp.sum (f:=f j) ?_)
  intro k
  exact ((LinOp.grad Ω j k).cmul h (pd_c1 (hg i k) j)).sub
    (((LinOp.val Ω k).cmul h (pd_c1 (hz i j k) j)).add
      ((LinOp.grad Ω k j).cmul h (hz i j k).continuous))

lemma concrete_elliptic (h : Domain Ω) {G : Block d} {Z : Cube d}
    (hg : Cmat G) (hz : Ccube Z) (hp : PD Ω G) :
    Elliptic Ω (lead G) (low G Z) :=
  ⟨lead_lin h hg,low_lin h hg hz,fun _ ha => Finset.sum_le_sum
    (fun i _ => pd_ax h hg hp (ha i))⟩

/-! ## The anisotropic metric and its boundary collar -/

/- Near the boundary n is the unit normal and G = I + K(I − n ⊗ n).
The lower order correction adjustZ makes the equation for the divergence
homogeneous. The skew part of the resulting flux has zero normal trace. -/
def metricG (K : ℝ) (n : Grad d) : Block d :=
  fun i j x => (if i = j then 1+K else 0) - K*n i x*n j x

def adjustZ (K : ℝ) (n : Grad d) : Cube d :=
  fun i j k x => (1+K)*(n i x*pd j (n k) x - n j x*pd i (n k) x)

def sqv (n : Grad d) (x : Space d) := ∑ i, n i x ^ 2
def dotv (n v : Grad d) : Sc d := fun x => ∑ i, n i x * v i x

lemma pd_of_c2 {f : Sc d} (hf : C2 f) (i : Fin d) : C1 (pd i f) :=
  (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const

lemma metric_c1 {n : Grad d} (hc : ∀ i, C2 (n i)) (K : ℝ) : Cmat (metricG K n) :=
  fun i j => contDiff_const.sub
    ((contDiff_const.mul (c1_of_c2 (hc i))).mul (c1_of_c2 (hc j)))

lemma adjust_c1 {n : Grad d} (hc : ∀ i, C2 (n i)) (K : ℝ) : Ccube (adjustZ K n) :=
  fun i j k => contDiff_const.mul
    (((c1_of_c2 (hc i)).mul (pd_of_c2 (hc k) j)).sub
      ((c1_of_c2 (hc j)).mul (pd_of_c2 (hc k) i)))

lemma metric_apply (K : ℝ) (n : Grad d) (x : Space d) (a : Fin d → ℝ) (i : Fin d) :
    ∑ j, metricG K n i j x * a j =
      (1+K)*a i - K*n i x * ∑ j, n j x * a j := by
  simp [metricG,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_assoc,Finset.mul_sum]

lemma metric_pair (K : ℝ) (n : Grad d) (x : Space d) (a b : Fin d → ℝ) :
    matE (metricG K n) x a b =
      (1+K)*(∑ i, a i * b i) - K*(∑ i, n i x*a i)*(∑ i, n i x*b i) := by
  unfold matE
  simp_rw [metric_apply,sub_mul,Finset.sum_sub_distrib]
  rw [Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma metric_pd {K : ℝ} (hk : 0 ≤ K) {n : Grad d}
    (hn : ∀ x ∈ Ω, sqv n x ≤ 1) : PD Ω (metricG K n) := by
  intro x hx a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => n i x) a
  have b : (∑ i, n i x * a i)^2 ≤ ∑ i, a i^2 :=
    h.trans (mul_le_of_le_one_left (by positivity) (hn x hx))
  rw [metric_pair]
  simp only [← sq]
  linarith only [mul_le_mul_of_nonneg_left b hk]

theorem metric_elliptic (h : Domain Ω) {K : ℝ} (hk : 0 ≤ K) {n : Grad d}
    (hc : ∀ i, C2 (n i)) (hn : ∀ x ∈ Ω, sqv n x ≤ 1) :
    Elliptic Ω (lead (metricG K n)) (low (metricG K n) (adjustZ K n)) :=
  concrete_elliptic h (metric_c1 hc _) (adjust_c1 hc _) (metric_pd hk hn)

section
structure C11 (f : Sc d) : Prop where
  c : C1 f
  lip : ∀ i, LocallyLipschitz (pd i f)
structure C21 (f : Sc d) : Prop where
  c : C2 f
  reg : ∀ i, C11 (pd i f)

variable {f g : Sc d}

lemma pd_sub {f g : Sc d} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    pd i (f-g) = pd i f - pd i g := by
  ext x
  simp [pd,coordinateDerivative,fderiv_sub (hf x) (hg x)]

lemma c11_of_c2 (h : C2 f) : C11 f :=
  ⟨c1_of_c2 h,fun i => (pd_of_c2 h i).locallyLipschitz⟩

lemma C11.add (h : C11 f) (k : C11 g) : C11 (f+g) := by
  refine ⟨h.c.add k.c,fun i => ?_⟩
  rw [pd_add (cd_c1 h.c) (cd_c1 k.c)]
  exact (h.lip i).add (k.lip i)

lemma C11.sub (h : C11 f) (k : C11 g) : C11 (f-g) := by
  refine ⟨h.c.sub k.c,fun i => ?_⟩
  rw [pd_sub (cd_c1 h.c) (cd_c1 k.c)]
  exact (h.lip i).sub (k.lip i)

lemma lip_mul (h : LocallyLipschitz f) (k : LocallyLipschitz g) :
    LocallyLipschitz (f*g) :=
  (show ContDiff ℝ 1 (fun a : ℝ × ℝ => a.1*a.2) by fun_prop).locallyLipschitz.comp (h.prodMk k)

lemma C11.mul (h : C11 f) (k : C11 g) : C11 (f*g) := by
  refine ⟨h.c.mul k.c,fun i => ?_⟩
  rw [pd_mul (cd_c1 h.c) (cd_c1 k.c)]
  exact (lip_mul h.c.locallyLipschitz (k.lip i)).add (lip_mul k.c.locallyLipschitz (h.lip i))

lemma C21.add (h : C21 f) (k : C21 g) : C21 (f+g) := by
  refine ⟨h.c.add k.c,fun i => ?_⟩
  rw [pd_add (cd_c1 (c1_of_c2 h.c)) (cd_c1 (c1_of_c2 k.c))]
  exact (h.reg i).add (k.reg i)

lemma C21.sub (h : C21 f) (k : C21 g) : C21 (f-g) := by
  refine ⟨h.c.sub k.c,fun i => ?_⟩
  rw [pd_sub (cd_c1 (c1_of_c2 h.c)) (cd_c1 (c1_of_c2 k.c))]
  exact (h.reg i).sub (k.reg i)

lemma C21.mul (h : C21 f) (k : C21 g) : C21 (f*g) := by
  refine ⟨h.c.mul k.c,fun i => ?_⟩
  rw [pd_mul (cd_c1 (c1_of_c2 h.c)) (cd_c1 (c1_of_c2 k.c))]
  exact ((c11_of_c2 h.c).mul (k.reg i)).add ((c11_of_c2 k.c).mul (h.reg i))

lemma pd_of_c3 (h : ContDiff ℝ 3 f) (i : Fin d) : C2 (pd i f) :=
  (h.fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_apply contDiff_const

lemma c21_of_c3 (h : ContDiff ℝ 3 f) : C21 f :=
  ⟨h.of_le (by norm_num),fun i => c11_of_c2 (pd_of_c3 h i)⟩

lemma C21.const (c : ℝ) : C21 (fun _ : Space d => c) := c21_of_c3 contDiff_const

lemma C21.sum {I : Type} {s : Finset I} {h : I → Sc d} (hh : ∀ i, C21 (h i)) :
    C21 (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact C21.const 0
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hh i).add ih
end

abbrev basisV (i : Fin d) : Space d := EuclideanSpace.single i 1

lemma pd_three {ρ : Sc d} (h : ContDiff ℝ 3 ρ) (i j k : Fin d) (x : Space d) :
    pd i (pd j (pd k ρ)) x =
    iteratedFDeriv ℝ 3 ρ x ![basisV i,basisV j,basisV k] := by
  let u := fderiv ℝ ρ
  let v := fderiv ℝ u
  have u2 : ContDiff ℝ 2 u := h.fderiv_right (by norm_num)
  have v1 : ContDiff ℝ 1 v := u2.fderiv_right (by norm_num)
  have e : pd j (pd k ρ) = (fun y => v y (basisV j) (basisV k)) := by
    funext y
    exact pd_two (h.of_le (by norm_num)) j k y
  rw [e]
  have dv := (v1.differentiable (by norm_num) x).hasFDerivAt
  have dj := dv.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (basisV j) x)
  have dk := dj.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (basisV k) x)
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_one_apply]
  unfold pd coordinateDerivative
  rw [dk.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]
  rfl

def GoodThird (ρ : Sc d) (x : Space d) : Prop :=
  ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K (iteratedFDeriv ℝ 3 ρ) t

lemma third_open (ρ : Sc d) : IsOpen {x | GoodThird ρ x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨K,t,ht,hK⟩
  exact Filter.mem_of_superset (eventually_eventually_nhds.mpr ht)
    (fun y hy => ⟨K,t,hy,hK⟩)

lemma third_lip {ρ : Sc d} (h : ContDiff ℝ 3 ρ) {x : Space d} (hx : GoodThird ρ x)
    (i j k : Fin d) : ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K (pd i (pd j (pd k ρ))) t := by
  obtain ⟨K,t,ht,hK⟩ := hx
  refine ⟨K,t,ht,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  let m := ![basisV i,basisV j,basisV k]
  let D := iteratedFDeriv ℝ 3 ρ
  have e : ∏ i, ‖m i‖ = 1 := by simp [m,Fin.prod_univ_succ,basisV]
  have H := (D a - D b).le_opNorm m
  rw [e,mul_one,sub_apply] at H
  rw [pd_three h,pd_three h,dist_eq_norm]
  exact H.trans ((dist_eq_norm _ _).symm.trans_le (hK.dist_le_mul a ha b hb))

section
variable {f g : Sc d}

lemma C21.sqrt (h : C21 f) (p : ∀ x, 0 < f x) : C21 (fun x => Real.sqrt (f x)) := by
  have hx (x) := (p x).ne'
  have c := h.c.sqrt hx
  refine ⟨c,fun i => ?_⟩
  let a := fun x => (1:ℝ)/(2*Real.sqrt (f x))
  have ha : C2 a := contDiff_const.div (contDiff_const.mul c) (fun x => by
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (p x)).ne')
  have e : pd i (fun x => Real.sqrt (f x)) = a * pd i f := by
    funext x
    have d := ((cd_c1 (c1_of_c2 h.c) x).hasFDerivAt.sqrt (hx x)).fderiv
    unfold pd coordinateDerivative
    rw [d]
    rfl
  rw [e]
  exact (c11_of_c2 ha).mul (h.reg i)

lemma C21.inv (h : C21 f) (hx : ∀ x, f x ≠ 0) : C21 (f⁻¹) := by
  refine ⟨h.c.inv hx,fun i => ?_⟩
  let a := fun x => (-1:ℝ)/(f x)^2
  have ha : C2 a := contDiff_const.div (h.c.pow 2) (fun x => pow_ne_zero 2 (hx x))
  have e : pd i f⁻¹ = a * pd i f := by
    funext x
    have d := (((hasDerivAt_id' (f x)).inv (hx x)).comp_hasFDerivAt x
      (cd_c1 (c1_of_c2 h.c) x).hasFDerivAt).fderiv
    change fderiv ℝ ((fun r : ℝ => r)⁻¹ ∘ f) x (basisV i) = _
    rw [d]
    rfl
  rw [e]
  exact (c11_of_c2 ha).mul (h.reg i)

lemma lip_cut_support (hf : C1 f) (hg : ∀ x ∈ tsupport f,
    ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K g t) : LocallyLipschitz (f*g) := by
  intro x
  by_cases h : x ∈ tsupport f
  · obtain ⟨K,t,ht,e⟩ := hg x h
    obtain ⟨a,b,hb⟩ := e.extend_real
    obtain ⟨L,s,hs,u⟩ := lip_mul hf.locallyLipschitz b.locallyLipschitz x
    refine ⟨L,t ∩ s,inter_mem ht hs,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro y hy z hz
    simpa only [Pi.mul_apply, hb hy.1,hb hz.1] using u.dist_le_mul y hy.2 z hz.2
  · refine ⟨0,(tsupport f)ᶜ,(isClosed_tsupport f).isOpen_compl.mem_nhds h,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro a ha b hb
    simp only [Pi.mul_apply,image_eq_zero_of_notMem_tsupport ha,
      image_eq_zero_of_notMem_tsupport hb,zero_mul,dist_self]
    simp

lemma smooth_gradient_cut {ρ θ : Sc d} (h : ContDiff ℝ 3 ρ) (hθ : ContDiff ℝ ∞ θ)
    (hg : ∀ x ∈ tsupport θ, GoodThird ρ x) (k : Fin d) : C21 (θ * pd k ρ) := by
  have c := c21_of_c3 (hθ.of_le (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞) ≤ ⊤)))
  have p := pd_of_c3 h k
  have t := c1_of_c2 c.c
  have u := c1_of_c2 p
  refine ⟨c.c.mul p,fun i => ?_⟩
  rw [pd_mul (cd_c1 t) (cd_c1 u)]
  refine C11.add ?_ ((c11_of_c2 p).mul (c.reg i))
  have q := pd_of_c2 p i
  refine ⟨t.mul q,fun j => ?_⟩
  rw [pd_mul (cd_c1 t) (cd_c1 q)]
  exact (lip_cut_support t (fun x hx => third_lip h (hg x hx) j i k)).add
    (lip_mul q.locallyLipschitz (c.reg j).c.locallyLipschitz)
end

lemma basis_sum (z : Space d) : ∑ i, z i • basisV i = z := by
  ext j
  simp [Pi.single_apply,basisV]

lemma fd_expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space d →L[ℝ] E) (z : Space d) : F z = ∑ i, z i • F (basisV i) := by
  conv_lhs => rw [← basis_sum z]
  simp only [map_sum,map_smul]

lemma grad_pos {ρ : Sc d} {x : Space d} (hx : fderiv ℝ ρ x ≠ 0) : 0 < sqv (J ρ) x := by
  by_contra! hh
  apply hx
  ext z
  rw [fd_expand]
  apply Finset.sum_eq_zero
  intro i _
  have h : (pd i ρ x)^2 ≤ sqv (J ρ) x :=
    Finset.single_le_sum (f:=fun j => (pd j ρ x)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have e : fderiv ℝ ρ x (basisV i) = 0 := (sq_eq_zero_iff.mp (le_antisymm (h.trans hh) (sq_nonneg _)))
  rw [e,smul_zero]

lemma cutoff_on (s U : Set (Space d)) (hs : IsCompact s) (hu : IsOpen U) (hi : s ⊆ U) :
    ∃ θ : Sc d, ContDiff ℝ ∞ θ ∧ (∀ x ∈ s, θ =ᶠ[𝓝 x] 1) ∧ tsupport θ ⊆ U :=
  glue s hs (fun θ => tsupport θ ⊆ U)
    (by rw [tsupport_zero];exact empty_subset _)
    (fun a b ha hb => (tsupport_add a b).trans (union_subset ha hb))
    (fun x hx => ⟨U,hu.mem_nhds (hi hx),fun _ _ he => he⟩)

def rhoGood (ρ : Sc d) : Set (Space d) :=
  {x | fderiv ℝ ρ x ≠ 0} ∩ {x | GoodThird ρ x}

lemma collar_cut (hc : IsC31Domain Ω) :
    ∃ ρ θ : Sc d, ContDiff ℝ 3 ρ ∧ Ω = {x | ρ x < 0} ∧
    ContDiff ℝ ∞ θ ∧ (∀ x ∈ frontier Ω, θ =ᶠ[𝓝 x] 1) ∧
    tsupport θ ⊆ rhoGood ρ := by
  obtain ⟨ρ,h,e,g⟩ := hc.2.2.2
  have hu : IsOpen (rhoGood ρ) := (isOpen_ne_fun
    (h.continuous_fderiv (by norm_num)) continuous_const).inter (third_open ρ)
  have hK := hc.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  have hs : frontier Ω ⊆ rhoGood ρ := by
    intro x hx
    obtain ⟨_,hf,r,K,hr,hK⟩ := g x hx
    exact ⟨hf,K,Metric.ball x r,Metric.ball_mem_nhds x hr,hK⟩
  obtain ⟨θ,a,b,c⟩ := cutoff_on _ _ hK hu hs
  exact ⟨ρ,θ,h,e,a,b,c⟩

lemma c21_sqv {a : Grad d} (ha : ∀ i, C21 (a i)) : C21 (sqv a) := by
  have h : sqv a = ∑ i, a i * a i := by funext x;simp [sqv,Finset.sum_apply,sq]
  rw [h]
  exact C21.sum fun i => (ha i).mul (ha i)

def cutoffRad (θ : Sc d) (a : Grad d) : Sc d := fun x => sqv a x + (1-θ x)^2
def unitize (θ : Sc d) (a : Grad d) : Grad d :=
  fun i x => a i x * (Real.sqrt (cutoffRad θ a x))⁻¹

lemma unitize_reg {θ : Sc d} (hθ : C21 θ) {a : Grad d} (ha : ∀ i, C21 (a i))
    (hp : ∀ x, 0 < cutoffRad θ a x) (i) : C21 (unitize θ a i) := by
  have u := (C21.const 1).sub hθ
  have hc : C21 (cutoffRad θ a) := by
    unfold cutoffRad
    simp only [sq]
    exact (c21_sqv ha).add (u.mul u)
  exact (ha i).mul ((hc.sqrt hp).inv (fun x => (Real.sqrt_pos.mpr (hp x)).ne'))

def matched (ρ : Sc d) (n : Grad d) (x : Space d) : Prop :=
  sqv n x = 1 ∧ ∀ i, pd i ρ x = Real.sqrt (sqv (J ρ) x) * n i x

structure Geom (Ω : Set (Space d)) (ρ : Sc d) (n : Grad d) : Prop where
  domain : IsC31Domain Ω
  sm : ContDiff ℝ 3 ρ
  eq : Ω = {x | ρ x < 0}
  reg : ∀ i, C21 (n i)
  le : ∀ x, sqv n x ≤ 1
  near : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, 0 < sqv (J ρ) y ∧ matched ρ n y

lemma unitize_len {θ : Sc d} {a : Grad d} {x : Space d} (hp : 0 < cutoffRad θ a x) :
    sqv (unitize θ a) x = sqv a x / cutoffRad θ a x := by
  unfold unitize sqv
  simp only [mul_pow,inv_pow,Real.sq_sqrt hp.le,← Finset.sum_mul,div_eq_mul_inv]

theorem geometry (hc : IsC31Domain Ω) : ∃ ρ n, Geom Ω ρ n := by
  obtain ⟨ρ,θ,h,e,k,hb,hs⟩ := collar_cut hc
  let a : Grad d := fun i => θ * pd i ρ
  have hθ := c21_of_c3 (k.of_le (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞) ≤ ⊤)))
  have ha (i) : C21 (a i) := smooth_gradient_cut h k (fun _ hx => (hs hx).2) i
  have H (x : Space d) (hx : θ x = 1) :
      0 < sqv (J ρ) x ∧ cutoffRad θ a x = sqv (J ρ) x ∧ sqv a x = sqv (J ρ) x := by
    have ht : x ∈ tsupport θ := subset_tsupport _ (by show θ x ≠ 0; rw [hx];norm_num)
    exact ⟨grad_pos (hs ht).1, by simp [cutoffRad,a,sqv,J,hx], by simp [a,sqv,J,hx]⟩
  have pos (x : Space d) : 0 < cutoffRad θ a x := by
    by_cases hx : θ x = 1
    · rw [(H x hx).2.1]; exact (H x hx).1
    exact add_pos_of_nonneg_of_pos (by unfold sqv;positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx)))
  refine ⟨ρ,unitize θ a,hc,h,e,unitize_reg hθ ha pos,?_,?_⟩
  · intro x
    rw [unitize_len (pos x),div_le_one (pos x)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro x hx
    filter_upwards [hb x hx] with y hy
    obtain ⟨p,h1,h2⟩ := H y hy
    refine ⟨p,?_,?_⟩
    · rw [unitize_len (pos y),h1,h2,div_self p.ne']
    · intro i
      change θ y = 1 at hy
      unfold unitize
      simp only [h1,a,Pi.mul_apply,hy,one_mul]
      have : 0 < Real.sqrt (sqv (J ρ) y) := Real.sqrt_pos.mpr p
      field_simp

lemma Geom.m {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n) : Domain Ω :=
  Domain.ofC h.domain
lemma Geom.c {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n) (i) : C2 (n i) := (h.reg i).c

lemma Geom.ell {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n) {K : ℝ} (hk : 0 ≤ K) :
    Elliptic Ω (lead (metricG K n)) (low (metricG K n) (adjustZ K n)) :=
  metric_elliptic h.m hk h.c (fun x _ => h.le x)

section
lemma compact_event {X Y : Type} [TopologicalSpace X] {l : Filter Y}
    {s : Set X} (hs : IsCompact s) {P : Y → X → Prop}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ᶠ t in l, ∀ y ∈ U, P t y) :
    ∀ᶠ t in l, ∀ x ∈ s, P t x := by
  refine hs.induction_on (p:=fun S => ∀ᶠ t in l, ∀ x ∈ S, P t x)
    (Eventually.of_forall (fun _ => by simp)) ?_ ?_ ?_
  · exact fun _ _ e w => w.mono fun _ g x hx => g x (e hx)
  · intro u v a b
    filter_upwards [a,b] with t ht hu
    exact fun x hx => hx.elim (ht x) (hu x)
  · intro x hx
    obtain ⟨U,hU,e⟩ := h x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,e⟩

variable {ρ : Sc d} {n : Grad d}

lemma Geom.negative (h : Geom Ω ρ n) {x : Space d} (hx : x ∈ Ω) : ρ x < 0 := by
  rw [h.eq] at hx
  exact hx

lemma Geom.collar (h : Geom Ω ρ n) {P : Space d → Prop}
    (hP : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, -ρ x ≤ 2*r → P x := by
  have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ closure Ω, -ρ x ≤ 2*r → P x := by
    refine compact_event h.m.bd.isCompact_closure ?_
    intro x hx
    by_cases a : x ∈ Ω
    · have b := h.negative a
      refine ⟨{y | ρ y < ρ x / 2},(isOpen_lt h.sm.continuous continuous_const).mem_nhds
        (show ρ x < ρ x / 2 by linarith),?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < -ρ x / 4 by linarith))] with r hr
      intro y hy hy'
      change ρ y < ρ x / 2 at hy
      linarith
    · exact ⟨{y | P y},hP x ⟨hx,fun t => a (interior_subset t)⟩,
        Eventually.of_forall (fun _ y hy _ => hy)⟩
  exact e.mono fun r hr x hx => hr _ (subset_closure hx)
end

/-! ## Boundary layers and trace estimates -/

section
abbrev zplus : Filter ℝ := 𝓝[>] (0:ℝ)
def layer (Ω : Set (Space d)) (ρ : Sc d) (r : ℝ) :=
  Ω ∩ {x | -ρ x ≤ r}
def eta (ρ : Sc d) (r : ℝ) : Sc d :=
  fun x => Real.smoothTransition ((-r⁻¹)*ρ x - 1)
def wt (ρ : Sc d) (r : ℝ) : Sc d :=
  fun x => r⁻¹ * deriv Real.smoothTransition ((-r⁻¹)*ρ x - 1)

lemma sm_t : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

lemma deriv_t_zero {s : ℝ} (h : 1 < s) : deriv Real.smoothTransition s = 0 := by
  have e : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (1:ℝ)) :=
    (lt_mem_nhds h).mono fun _ h' => Real.smoothTransition.one_of_one_le h'.le
  rw [e.deriv_eq,deriv_const]

lemma deriv_t_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℝ, deriv Real.smoothTransition s ≤ c := by
  obtain ⟨c,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (sm_t.continuous_deriv (by simp)).continuousOn
  refine ⟨|c|,abs_nonneg _,?_⟩
  intro s
  by_cases l : s < 0
  · have e : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds l).mono fun _ h' => Real.smoothTransition.zero_of_nonpos h'.le
    rw [e.deriv_eq,deriv_const]
    exact abs_nonneg _
  by_cases r : 1 < s
  · rw [deriv_t_zero r];exact abs_nonneg _
  have hh := h s ⟨le_of_not_gt l,le_of_not_gt r⟩
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (hh.trans (le_abs_self _))

lemma wt_nn {r : ℝ} (hr : 0 < r) (ρ : Sc d) (x : Space d) : 0 ≤ wt ρ r x :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

lemma wt_zero {ρ : Sc d} {r : ℝ} (hr : 0 < r) {x : Space d} (hx : 2*r < -ρ x) :
    wt ρ r x = 0 := by
  have e : 1 < (-r⁻¹)*ρ x - 1 := by
    rw [neg_mul,← mul_neg,← div_eq_inv_mul]
    linarith [(lt_div_iff₀ hr).mpr hx]
  rw [wt,deriv_t_zero e,mul_zero]

lemma eta_nn (ρ : Sc d) (r : ℝ) (x : Space d) : 0 ≤ eta ρ r x :=
  Real.smoothTransition.nonneg _
lemma eta_le (ρ : Sc d) (r : ℝ) (x : Space d) : eta ρ r x ≤ 1 :=
  Real.smoothTransition.le_one _

variable {ρ : Sc d} {n : Grad d}

lemma Geom.meas (h : Geom Ω ρ n) (r : ℝ) : MeasurableSet (layer Ω ρ r) :=
  h.m.ms.inter (isClosed_le h.sm.continuous.neg continuous_const).measurableSet

lemma Geom.eta_c1 (h : Geom Ω ρ n) (r : ℝ) : C1 (eta ρ r) :=
  (sm_t.of_le (by simp : (1:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).comp ((contDiff_const.mul (h.sm.of_le (by norm_num : (1:ℕ∞ω) ≤ 3))).sub
    contDiff_const)

lemma Geom.wt_c1 (h : Geom Ω ρ n) (r : ℝ) : C1 (wt ρ r) := by
  have hd : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (sm_t.of_le (WithTop.coe_le_coe.mpr (le_top : (1+1:ℕ∞) ≤ ⊤) : (1:ℕ∞ω)+1 ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).deriv'
  exact contDiff_const.mul (hd.comp ((contDiff_const.mul
    (h.sm.of_le (by norm_num : (1:ℕ∞ω) ≤ 3))).sub contDiff_const))

lemma Geom.eta_pd (h : Geom Ω ρ n) (r : ℝ) (i : Fin d) (x : Space d) :
    pd i (eta ρ r) x = -wt ρ r x * pd i ρ x := by
  have df := (((h.sm.differentiable (by norm_num)) x).hasFDerivAt.const_smul (-r⁻¹)).sub_const 1
  have e := ((sm_t.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x df
  change fderiv ℝ (Real.smoothTransition ∘ (fun x => ((-r⁻¹) • ρ) x - 1)) x (basisV i) = _
  rw [e.fderiv]
  simp only [smul_apply,Pi.smul_apply,smul_eq_mul,wt,pd,coordinateDerivative,basisV]
  ring

lemma Geom.eta_supp (h : Geom Ω ρ n) {r : ℝ} (hr : 0 < r) : tsupport (eta ρ r) ⊆ Ω := by
  have hs : Function.support (eta ρ r) ⊆ {x | ρ x ≤ -r} := by
    intro x hx
    change ρ x ≤ -r
    by_contra! he
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    rw [neg_mul,← mul_neg,← div_eq_inv_mul]
    exact sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by linarith))
  apply (closure_minimal hs (isClosed_le h.sm.continuous continuous_const)).trans
  rw [h.eq]
  exact fun x hx => lt_of_le_of_lt hx (neg_neg_of_pos hr)
end

section
variable {ρ f g : Sc d} {n a b v : Grad d} {A : Block d}

lemma Geom.eta_event (h : Geom Ω ρ n) {x : Space d} (hx : x ∈ Ω) :
    ∀ᶠ r in zplus, eta ρ r x = 1 := by
  have hx' := h.negative hx
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < -ρ x / 2 by linarith))] with r hr hr'
  apply Real.smoothTransition.one_of_one_le
  rw [neg_mul,← mul_neg,← div_eq_inv_mul]
  have : (2:ℝ) ≤ -ρ x /r := (le_div_iff₀ (show 0 < r from hr)).mpr (by linarith)
  linarith

lemma Geom.eta_int (h : Geom Ω ρ n) (hf : Integrable f (vol Ω)) :
    Tendsto (fun r => ∫ x in Ω, eta ρ r x * f x) zplus (𝓝 (∫ x in Ω, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) _ _ hf.norm
  · filter_upwards [h.m.ae] with x hx
    exact tendsto_const_nhds.congr' ((h.eta_event hx).mono (fun r hr => by simp only [hr,one_mul]))
  · exact Eventually.of_forall (fun r => (h.eta_c1 r).continuous.aestronglyMeasurable.mul hf.1)
  · exact Eventually.of_forall (fun r => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs (eta ρ r x),abs_of_nonneg (eta_nn _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (eta_le _ _ _))

def surf (Ω : Set (Space d)) (ρ : Sc d) (r : ℝ) (f : Sc d) :=
  ∫ x in Ω, wt ρ r x * f x

lemma int_cont_mul (h : Domain Ω) {f g : Sc d} (hf : Continuous f) (hg : Integrable g (vol Ω)) :
    Integrable (fun x => f x * g x) (vol Ω) := by
  obtain ⟨C,hc⟩ := h.cb hf
  exact hg.bdd_mul hc.m (hc.b.mono fun _ he => (Real.norm_eq_abs _).trans_le he)

lemma int_mul2 {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hu : m2 μ u) (hv : m2 μ v) : Integrable (fun x => u x * v x) μ :=
  hu.integrable_mul hv

lemma Geom.g1 (h : Geom Ω ρ n) (i) : C1 (pd i ρ) :=
  c1_of_c2 (pd_of_c3 h.sm i)

lemma surf_pd (h : Geom Ω ρ n) (u : Sob Ω f a) (w : Sob Ω g b) (i : Fin d) :
    Tendsto (fun r => surf Ω ρ r (fun x => pd i ρ x * f x * g x)) zplus
      (𝓝 (dot2 Ω (a i) g + dot2 Ω f (b i))) := by
  have h1 := int_mul2 (u.dm i) w.m
  have h2 := int_mul2 u.m (w.dm i)
  unfold dot2
  refine ((h.eta_int h1).add (h.eta_int h2)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have e := u.prod_ibp w h.domain (h.eta_c1 r) (h.eta_supp hr) i
  have et := (h.eta_c1 r).continuous
  have he (x) : f x*g x*pd i (eta ρ r) x = -(wt ρ r x * (pd i ρ x * f x * g x)) := by
    rw [h.eta_pd]; ring
  have hm (x) : (a i x * g x + f x * b i x)*eta ρ r x =
      eta ρ r x * (a i x * g x) + eta ρ r x * (f x * b i x) := by ring
  simp_rw [he,hm,integral_neg] at e
  rw [integral_add (int_cont_mul h.m et h1) (int_cont_mul h.m et h2)] at e
  exact (neg_injective e).symm

lemma surf_wt_int (h : Geom Ω ρ n) (hf : Integrable f (vol Ω)) (r : ℝ) :
    Integrable (fun x => wt ρ r x * f x) (vol Ω) :=
  int_cont_mul h.m (h.wt_c1 r).continuous hf
end

section
variable {ρ f : Sc d} {n v a : Grad d} {A : Block d}

lemma surf_pair (h : Geom Ω ρ n) (u : Sv Ω v A) (w : Sob Ω f a) :
    Tendsto (fun r => surf Ω ρ r (dotv (J ρ) v * f)) zplus
       (𝓝 (boundaryPair Ω v (tr A) f a)) := by
  have S := tendsto_finsetSum Finset.univ (fun i _ => surf_pd h (u i) w i)
  rw [Finset.sum_add_distrib,← tr_pair u.ma w.m] at S
  apply S.congr
  intro r
  unfold surf
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    simp [Pi.mul_apply,dotv,J,Finset.mul_sum,Finset.sum_mul]
  · exact fun i _ => surf_wt_int h (int_mul2
      (h.m.cm_mul (h.g1 i).continuous (u i).m) w.m) r

def NullTr (Ω : Set (Space d)) (ρ f : Sc d) :=
  Tendsto (fun r => surf Ω ρ r (f*f)) zplus (𝓝 0)

lemma Tang.null (h : Geom Ω ρ n) (hv : Tang Ω v A)
    (hφ : Sob Ω (dotv (J ρ) v) a) : NullTr Ω ρ (dotv (J ρ) v) := by
  have e := surf_pair h hv.1 hφ
  rw [hv.2 _ _ hφ] at e
  exact e

lemma dotv_sob (hc : IsC31Domain Ω) {p : Grad d}
    (hp : ∀ i, C1 (p i)) (hv : Sv Ω v A) :
    Sob Ω (dotv p v) (∑ i, weighted (v i) (A i) (p i)) := by
  have e : dotv p v = ∑ i, p i * v i := by ext x;simp [dotv,Finset.sum_apply]
  rw [e]
  exact Sob.sum (fun i => (hv i).coeff hc (hp i))

lemma zero_normal (h : Geom Ω ρ n) (hv : Tang Ω v A) :
    NullTr Ω ρ (dotv (J ρ) v) :=
  Tang.null h hv (dotv_sob h.domain h.g1 hv.1)

lemma surf_eq {r : ℝ} (hr : 0 < r) {F G : Sc d}
    (h : Geom Ω ρ n) (e : ∀ x ∈ layer Ω ρ (2*r), F x = G x) :
    surf Ω ρ r F = surf Ω ρ r G := by
  apply integral_congr_ae
  filter_upwards [h.m.ae] with x hx
  by_cases he : -ρ x ≤ 2*r
  · rw [e x ⟨hx,he⟩]
  · rw [wt_zero hr (lt_of_not_ge he),zero_mul,zero_mul]

def Transverse (Ω : Set (Space d)) (ρ : Sc d) (p : Grad d) :=
  (∀ i, C1 (p i)) ∧ ∀ᶠ r in zplus, ∀ x ∈ layer Ω ρ (2*r), dotv (J ρ) p x = 1

lemma Geom.transverse (h : Geom Ω ρ n) : ∃ p, Transverse Ω ρ p := by
  have sq : C1 (sqv (J ρ)) := by
    unfold sqv J; exact ContDiff.sum fun i _ => (h.g1 i).pow 2
  have hK := h.m.bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  obtain ⟨θ,hs,he,hb⟩ := cutoff_on (frontier Ω) {x | 0 < sqv (J ρ) x} hK
    (isOpen_lt continuous_const sq.continuous)
    (fun x hx => (h.near x hx).self_of_nhds.1)
  let g := fun x => sqv (J ρ) x + (1-θ x)^2
  have hp (x) : 0 < g x := by
    by_cases ht : x ∈ tsupport θ
    · exact add_pos_of_pos_of_nonneg (hb ht) (sq_nonneg _)
    · unfold g
      rw [image_eq_zero_of_notMem_tsupport ht]
      unfold sqv; positivity
  have cg : C1 g := sq.add ((contDiff_const.sub (c1_of_sm hs)).pow 2)
  refine ⟨fun i x => pd i ρ x / g x,fun i => (h.g1 i).div cg (fun x => (hp x).ne'),?_⟩
  have e := h.collar (P:=fun x => θ x = 1) he
  filter_upwards [e] with r hr
  rintro y ⟨hy,hy'⟩
  change (∑ i, pd i ρ y * (pd i ρ y / g y)) = 1
  simp_rw [← mul_div_assoc,← Finset.sum_div,← pow_two]
  apply (div_eq_iff (hp y).ne').mpr
  simp [g,hr y hy hy',sqv,J]
end

section
variable {ρ f g : Sc d} {n p a b v : Grad d} {A : Block d}

def times (p : Grad d) (f : Sc d) : Grad d := fun i => p i * f
def tder (p : Grad d) (f : Sc d) (a : Grad d) : Block d :=
  fun i => weighted f a (p i)

lemma times_sv (hc : IsC31Domain Ω) (hp : ∀ i, C1 (p i)) (u : Sob Ω f a) :
    Sv Ω (times p f) (tder p f a) := fun i => u.coeff hc (hp i)

lemma dotv_times (m p : Grad d) (f : Sc d) (x) :
    dotv m (times p f) x = dotv m p x * f x := by
  simp [dotv,times,Finset.sum_mul,mul_assoc]

lemma trace_lim (h : Geom Ω ρ n) (hp : Transverse Ω ρ p)
    (u : Sob Ω f a) (w : Sob Ω g b) :
    Tendsto (fun r => surf Ω ρ r (f*g)) zplus
      (𝓝 (boundaryPair Ω (times p f) (tr (tder p f a)) g b)) := by
  apply (surf_pair h (times_sv h.domain hp.1 u) w).congr'
  filter_upwards [eventually_mem_nhdsWithin,hp.2] with r hr he
  exact surf_eq hr h (fun x hx => by simp [dotv_times,he x hx])

lemma sqrt_weight (h : Geom Ω ρ n) (r : ℝ) (hf : m2 (vol Ω) f) :
    m2 (vol Ω) ((fun x => Real.sqrt (wt ρ r x)) * f) :=
  h.m.cm_mul (h.wt_c1 r).continuous.sqrt hf

lemma trace_cauchy (h : Geom Ω ρ n) {r : ℝ} (hr : 0 < r)
    (hf : m2 (vol Ω) f) (hg : m2 (vol Ω) g) :
    (surf Ω ρ r (f*g))^2 ≤ surf Ω ρ r (f*f) * surf Ω ρ r (g*g) := by
  let w := fun x => Real.sqrt (wt ρ r x)
  have e (a b : Sc d) : surf Ω ρ r (a*b) = ∫ x in Ω, (w*a) x * (w*b) x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]
    have : w x^2 = wt ρ r x := Real.sq_sqrt (wt_nn hr _ _)
    rw [← this]
    ring
  have hf' := sqrt_weight h r hf
  have hg' := sqrt_weight h r hg
  have hu := pow_le_pow_left₀ (abs_nonneg _) (n2_mul hf' hg') 2
  rw [sq_abs,mul_pow,n2_eq hf',n2_eq hg'] at hu
  rw [e,e,e]
  simp only [sq] at hu ⊢
  exact hu

lemma null_cross (h : Geom Ω ρ n) (u : Sob Ω f a) (w : Sob Ω g b) (e : NullTr Ω ρ f) :
    Tendsto (fun r => surf Ω ρ r (f*g)) zplus (𝓝 0) := by
  obtain ⟨q,hq⟩ := h.transverse
  have t := trace_lim h hq u w
  have l := le_of_tendsto_of_tendsto (t.pow 2) (Tendsto.mul e (trace_lim h hq w w))
    (eventually_mem_nhdsWithin.mono (fun r hr => trace_cauchy h hr u.m w.m))
  rw [zero_mul] at l
  rwa [← sq_eq_zero_iff.mp (le_antisymm l (sq_nonneg _))]

lemma tang_of_null (h : Geom Ω ρ n) (hv : Sv Ω v A) (hz : NullTr Ω ρ (dotv (J ρ) v)) :
    Tang Ω v A := by
  refine ⟨hv,fun g b w => ?_⟩
  have hn := dotv_sob h.domain h.g1 hv
  exact tendsto_nhds_unique (surf_pair h hv w) (null_cross h hn w hz)

lemma NullTr.times_tang (hz : NullTr Ω ρ f) (h : Geom Ω ρ n) (u : Sob Ω f a)
    (hp : ∀ i, C1 (p i)) :
    Tang Ω (times p f) (tder p f a) := by
  have v := times_sv h.domain hp u
  refine ⟨v,fun g b w => ?_⟩
  have c : C1 (dotv (J ρ) p) := ContDiff.sum fun i _ => (h.g1 i).mul (hp i)
  apply tendsto_nhds_unique_of_eventuallyEq (surf_pair h v w)
    (null_cross h u (w.coeff h.domain c) hz)
  apply Eventually.of_forall
  intro r
  apply congrArg (surf Ω ρ r)
  funext x
  simp only [Pi.mul_apply,dotv_times]
  ring
end

/-! ## Zero traces and the boundary Hardy estimate -/

section
variable {ρ f g : Sc d} {n a v : Grad d} {A : Block d}

def hat (s : ℝ) := s * Real.smoothTransition s
def probe (ρ : Sc d) (r : ℝ) := fun x => hat (2+r⁻¹*ρ x)

lemma hat_sm : ContDiff ℝ ∞ hat := contDiff_id.mul sm_t

lemma hat_zero {s : ℝ} (hs : s < 0) : hat s = 0 ∧ deriv hat s = 0 := by
  have e : hat =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [gt_mem_nhds hs] with x hx
    simp [hat,Real.smoothTransition.zero_of_nonpos hx.le]
  exact ⟨e.eq_of_nhds,by rw [e.deriv_eq,deriv_const]⟩

lemma hat_pos {s : ℝ} (h : 0 ≤ s) (k : s ≤ 2) :
    0 ≤ deriv hat s ∧ hat s ^ 2 ≤ 4 * deriv hat s ∧ (1 ≤ s → 1 ≤ deriv hat s) := by
  have e : deriv hat s = Real.smoothTransition s + s*deriv Real.smoothTransition s := by
    exact (((hasDerivAt_id' s).mul ((sm_t.differentiable (by simp)) s).hasDerivAt).deriv).trans
      (by ring)
  have h1 := Real.smoothTransition.nonneg s
  have h2 := Real.smoothTransition.le_one s
  have l : Real.smoothTransition s ≤ deriv hat s := by
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg h Real.smoothTransition.monotone.deriv_nonneg)
  refine ⟨h1.trans l,?_,fun hs => (Real.smoothTransition.one_of_one_le hs).symm.trans_le l⟩
  unfold hat
  rw [mul_pow]
  exact (mul_le_mul (show s^2 ≤ 4 by nlinarith)
    (show (Real.smoothTransition s)^2 ≤ deriv hat s by nlinarith) (sq_nonneg _)
    (by norm_num))

lemma hat_ineq (t u : ℝ) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 2) :
    deriv hat s*t^2 ≤ 2*(deriv hat s*t^2+hat s*t*u) + 4*u^2 := by
  have a := (hat_pos h k).2.1
  linarith only [sq_nonneg (hat s*t + 4*u),mul_le_mul_of_nonneg_right a (sq_nonneg t)]

lemma Geom.probe_c (h : Geom Ω ρ n) (r : ℝ) : C1 (probe ρ r) :=
  (hat_sm.of_le (by simp : (1:ℕ∞ω) ≤ (↑(⊤:ℕ∞) : ℕ∞ω))).comp
    (contDiff_const.add (contDiff_const.mul (h.sm.of_le (by norm_num))))

lemma Geom.probe_d (h : Geom Ω ρ n) (r : ℝ) (i : Fin d) (x : Space d) :
    pd i (probe ρ r) x = deriv hat (2+r⁻¹*ρ x) * (r⁻¹ * pd i ρ x) := by
  have df := (((h.sm.differentiable (by norm_num)) x).hasFDerivAt.const_smul r⁻¹).const_add 2
  have e := ((hat_sm.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x df
  change fderiv ℝ (hat ∘ fun y => 2+(r⁻¹ • ρ) y) x (basisV i) = _
  rw [e.fderiv]
  rfl

def greenTerm (v : Grad d) (g f : Sc d) (a : Grad d) : Sc d :=
  fun x => g x * f x + dotv v a x

lemma green_integral (hv : Mv Ω v) (hg : m2 (vol Ω) g) (hf : m2 (vol Ω) f)
    (ha : Mv Ω a) :
    (∫ x in Ω, greenTerm v g f a x) = boundaryPair Ω v g f a := by
  unfold greenTerm
  rw [integral_add (int_mul2 hg hf) (show Integrable (dotv v a) (vol Ω)
    from vdot_int hv ha)]
  exact congrArg (_ + ·) (vdot_eq hv ha).symm

lemma green_int (hv : Mv Ω v) (hg : m2 (vol Ω) g) (hf : m2 (vol Ω) f)
    (ha : Mv Ω a) :
    Integrable (greenTerm v g f a) (vol Ω) := (int_mul2 hg hf).add (vdot_int hv ha)

lemma tang_test (hv : Tang Ω v A) (hf : Sob Ω f a) :
    (∫ x in Ω, greenTerm v (tr A) f a x) = 0 :=
  (green_integral hv.1.mv (tr_m hv.1.ma) hf.m hf.dm).trans (hv.2 f a hf)
end

section
variable {ρ f : Sc d} {n a p : Grad d} {A : Block d}

def strip (Ω : Set (Space d)) (ρ f : Sc d) (r : ℝ) :=
  (layer Ω ρ r).indicator (fun x => f x ^ 2)

def liftTerm (ρ : Sc d) (p : Grad d) (g f : Sc d) (a : Grad d) (r : ℝ) :=
  greenTerm (times p f) g (probe ρ r * f) (weighted f a (probe ρ r))

lemma liftTerm_eq (h : Geom Ω ρ n) (r : ℝ) (g f : Sc d) (a p : Grad d) (x : Space d) :
    r⁻¹ * liftTerm ρ p g f a r x =
    deriv hat (2+r⁻¹*ρ x) * (r⁻¹*f x)^2 * dotv (J ρ) p x +
    hat (2+r⁻¹*ρ x) * (r⁻¹*f x) * (g x + dotv p a x) := by
  have e : dotv (times p f) (weighted f a (probe ρ r)) x =
      f x * probe ρ r x * dotv p a x +
      deriv hat (2+r⁻¹*ρ x) * r⁻¹ * f x^2 * dotv (J ρ) p x := by
    simp only [dotv,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weighted,times,Pi.mul_apply,Pi.add_apply,h.probe_d,J]
    ring
  unfold liftTerm greenTerm
  rw [e,Pi.mul_apply]
  unfold probe
  ring

lemma hardy_aux (h : Geom Ω ρ n) {r : ℝ} (hr : 0 < r)
    (hp : ∀ x ∈ layer Ω ρ (2*r), dotv (J ρ) p x = 1) (g f : Sc d) (a : Grad d)
    {x : Space d} (hx : x ∈ Ω) :
    (r⁻¹)^2 * strip Ω ρ f r x ≤
      2*(r⁻¹ * liftTerm ρ p g f a r x) + 4 * strip Ω ρ (g+dotv p a) (2*r) x := by
  rw [liftTerm_eq h]
  unfold strip
  have neg := h.negative hx
  have k : 2+r⁻¹*ρ x ≤ 2 := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hr.le) neg.le)
  by_cases H : -ρ x ≤ 2*r
  · have m : x ∈ layer Ω ρ (2*r) := ⟨hx,H⟩
    have l : 0 ≤ 2+r⁻¹*ρ x := by
      rw [← div_eq_inv_mul]
      linarith [(le_div_iff₀ hr).mpr (show -2*r ≤ ρ x by linarith)]
    rw [indicator_of_mem m,hp x m,mul_one,Pi.add_apply]
    refine le_trans ?_ (hat_ineq _ _ l k)
    by_cases v : -ρ x ≤ r
    · have b : 1 ≤ 2+r⁻¹*ρ x := by
        rw [← div_eq_inv_mul]
        linarith [(le_div_iff₀ hr).mpr (show -1*r ≤ ρ x by linarith)]
      rw [indicator_of_mem (show x ∈ layer Ω ρ r from ⟨hx,v⟩),← mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) ((hat_pos l k).2.2 b)
    · rw [indicator_of_notMem (show x ∉ layer Ω ρ r from fun h' => v h'.2),mul_zero]
      exact mul_nonneg (hat_pos l k).1 (sq_nonneg _)
  · have l : 2+r⁻¹*ρ x < 0 := by
      rw [← div_eq_inv_mul]
      linarith [(div_lt_iff₀ hr).mpr (show ρ x < -2*r by linarith)]
    have z : x ∉ layer Ω ρ r := fun h' => H (h'.2.trans (by linarith))
    have y : x ∉ layer Ω ρ (2*r) := fun h' => H h'.2
    simp [z,y,(hat_zero l).1,(hat_zero l).2]

lemma Geom.strip_int (h : Geom Ω ρ n) (hf : m2 (vol Ω) f) (r : ℝ) :
    Integrable (strip Ω ρ f r) (vol Ω) := hf.integrable_sq.indicator (h.meas r)

lemma Geom.strip_lim (h : Geom Ω ρ n) (hf : m2 (vol Ω) f) :
    Tendsto (fun r => ∫ x in Ω, strip Ω ρ f r x) zplus (𝓝 0) := by
  have e : (0:ℝ) = ∫ _x in Ω, (0:ℝ) := by simp
  conv_rhs => rw [e]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => f x^2) _ _ hf.integrable_sq
  · filter_upwards [h.m.ae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (neg_pos.mpr (h.negative hx)))] with r hr
    exact (indicator_of_notMem (s:=layer Ω ρ r) (fun hh => not_le.mpr hr hh.2) _).symm
  · exact Eventually.of_forall (fun _ => (h.strip_int hf _).1)
  · refine Eventually.of_forall fun r => ae_of_all _ fun x => ?_
    by_cases hx : x ∈ layer Ω ρ r <;> simp [strip,hx,sq_nonneg]
end

section
def layerSize (Ω : Set (Space d)) (ρ f : Sc d) (r : ℝ) :=
  (r⁻¹)^2 * ∫ x in Ω, strip Ω ρ f r x

/- A boundary condition expressed by decay of the squared L² mass in a
shrinking layer. The extra power in layerSize permits pairing a vanishing
trace with an arbitrary L² function by wt_sq_lim. -/
def Dir (Ω : Set (Space d)) (ρ f : Sc d) :=
  Tendsto (layerSize Ω ρ f) zplus (𝓝 0)

lemma scale_two : Tendsto (fun r : ℝ => 2*r) zplus zplus := by
  have h : Tendsto (fun r : ℝ => 2*r) zplus (𝓝 (2*0)) :=
    (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id zplus (𝓝 (0:ℝ))).const_mul 2
  rw [mul_zero] at h
  exact tendsto_nhdsWithin_iff.mpr ⟨h,eventually_mem_nhdsWithin.mono (fun r hr => show 0 < 2*r from mul_pos two_pos hr)⟩

variable {ρ f g : Sc d} {n a p : Grad d}

lemma layerSize_nn (Ω : Set (Space d)) (ρ f : Sc d) (r : ℝ) : 0 ≤ layerSize Ω ρ f r :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _)))

lemma NullTr.dir (hz : NullTr Ω ρ f) (h : Geom Ω ρ n) (u : Sob Ω f a) :
    Dir Ω ρ f := by
  obtain ⟨p,hp⟩ := h.transverse
  have hv := hz.times_tang h u hp.1
  let g := tr (tder p f a)
  have hg : m2 (vol Ω) g := tr_m hv.1.ma
  have he : m2 (vol Ω) (g + dotv p a) :=
    hg.add (memLp_finsetSum _ (fun i _ => h.m.cm_mul (hp.1 i).continuous (u.dm i)))
  have eh := ((h.strip_lim he).comp scale_two).const_mul 4
  rw [mul_zero] at eh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds eh
    (Eventually.of_forall (fun r => layerSize_nn _ _ _ r)) ?_
  filter_upwards [eventually_mem_nhdsWithin,hp.2] with r hr hl
  have ht := u.coeff h.domain (h.probe_c r)
  have ge : Integrable (liftTerm ρ p g f a r) (vol Ω) := green_int hv.1.mv hg ht.m ht.dm
  have eq : (∫ x in Ω, liftTerm ρ p g f a r x) = 0 := tang_test hv ht
  have E := integral_mono_ae ((h.strip_int u.m r).const_mul ((r⁻¹)^2))
    (((ge.const_mul r⁻¹).const_mul 2).add ((h.strip_int he (2*r)).const_mul 4))
    (h.m.ae.mono fun x hx => hardy_aux h hr hl g f a hx)
  simp only [Pi.add_apply] at E
  rw [integral_add ((ge.const_mul r⁻¹).const_mul 2)
    ((h.strip_int he (2*r)).const_mul 4)] at E
  simp only [integral_const_mul,eq,mul_zero,zero_add] at E
  exact E

lemma wt_sq_lim (h : Geom Ω ρ n) (hf : m2 (vol Ω) f) (hz : Dir Ω ρ f) :
    Tendsto (fun r => n2 (vol Ω) (wt ρ r*f)) zplus (𝓝 0) := by
  obtain ⟨c,hc,e⟩ := deriv_t_bound
  have ht := (Tendsto.comp hz scale_two).const_mul ((2*c)^2)
  rw [mul_zero] at ht
  have H : Tendsto (fun r => n2 (vol Ω) (wt ρ r*f)^2) zplus (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun r => sq_nonneg _)) ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hm := h.m.cm_mul (h.wt_c1 r).continuous hf
    change 0 < r at hr
    change _ ≤ (2*c)^2 * layerSize Ω ρ f (2*r)
    rw [n2_eq hm,layerSize,← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae hm.integrable_sq
      (((h.strip_int hf (2*r)).const_mul _).const_mul _) ?_
    filter_upwards [h.m.ae] with x hx
    by_cases hx' : -ρ x ≤ 2*r
    · rw [strip,indicator_of_mem (show x ∈ layer Ω ρ (2*r) from ⟨hx,hx'⟩),
        Pi.mul_apply,mul_pow]
      have b : wt ρ r x ≤ r⁻¹*c := mul_le_mul_of_nonneg_left (e _) (by positivity)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_nn hr _ _) b 2)
        (sq_nonneg (f x))).trans_eq (by field_simp)
    · rw [Pi.mul_apply,wt_zero hr (lt_of_not_ge hx'),strip,
        indicator_of_notMem (show x ∉ layer Ω ρ (2*r) from fun h1 => hx' h1.2)]
      simp
  simpa only [Real.sqrt_sq (n2_nn _ _),Real.sqrt_zero] using H.sqrt
end

section
variable {ρ f g : Sc d} {n a p v : Grad d} {A : Block d}

lemma Dir.pair (hz : Dir Ω ρ f) (h : Geom Ω ρ n)
    (hf : m2 (vol Ω) f) (hg : m2 (vol Ω) g) :
    Tendsto (fun r => surf Ω ρ r (f*g)) zplus (𝓝 0) := by
  have ht := (wt_sq_lim h hf hz).mul_const (n2 (vol Ω) g)
  rw [zero_mul] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ ht
  intro r
  have he := n2_mul (h.m.cm_mul (h.wt_c1 r).continuous hf) hg
  simpa only [Function.comp_apply,surf,Pi.mul_apply,mul_assoc] using he

lemma Dir.null (hz : Dir Ω ρ f) (h : Geom Ω ρ n) (hf : m2 (vol Ω) f) :
    NullTr Ω ρ f := hz.pair h hf hf

lemma Dir.tang (hz : Dir Ω ρ f) (h : Geom Ω ρ n) (hf : m2 (vol Ω) f)
    (hv : Sv Ω v A) {p : Sc d} (hp : Continuous p)
    (he : ∀ᶠ r in zplus, ∀ x ∈ layer Ω ρ (2*r), dotv (J ρ) v x = f x * p x) :
    Tang Ω v A := by
  refine ⟨hv,fun g b w => ?_⟩
  refine tendsto_nhds_unique_of_eventuallyEq (surf_pair h hv w) (hz.pair h hf
    (h.m.cm_mul hp w.m)) ?_
  filter_upwards [eventually_mem_nhdsWithin,he] with r hr he'
  exact surf_eq hr h (fun x hx => by simp [he' x hx,mul_assoc])

lemma Geom.matching (h : Geom Ω ρ n) :
    ∀ᶠ r in zplus, ∀ x ∈ layer Ω ρ (2*r), matched ρ n x := by
  filter_upwards [h.collar h.near] with r hr
  exact fun x hx => (hr x hx.1 hx.2).2

lemma matched_dot {x : Space d} (he : matched ρ n x) (v : Grad d) :
    dotv (J ρ) v x = Real.sqrt (sqv (J ρ) x) * dotv n v x := by
  simp only [dotv,J,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he.2 i,mul_assoc]

lemma normal_sob (h : Geom Ω ρ n) (hv : Sv Ω v A) :
    Sob Ω (dotv n v) (∑ i, weighted (v i) (A i) (n i)) :=
  dotv_sob h.domain (fun i => c1_of_c2 (h.c i)) hv

lemma normal_dir (h : Geom Ω ρ n) (hv : Tang Ω v A) : Dir Ω ρ (dotv n v) := by
  have u := normal_sob h hv.1
  obtain ⟨p,hp⟩ := h.transverse
  have c : C1 (dotv n p) := ContDiff.sum fun i _ => (c1_of_c2 (h.c i)).mul (hp.1 i)
  have m := zero_normal h hv
  have v' := dotv_sob h.domain h.g1 hv.1
  have d := m.dir h v'
  refine NullTr.dir ?_ h u
  refine (d.pair h v'.m (h.m.cm_mul c.continuous u.m)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,hp.2,h.matching] with r hr h1 h2
  refine surf_eq hr h ?_
  intro x hx
  have e := h1 x hx
  rw [matched_dot (h2 x hx)] at e
  simp only [Pi.mul_apply,matched_dot (h2 x hx)]
  linear_combination (dotv n v x)^2 * e

lemma tang_dir (h : Geom Ω ρ n) (hv : Sv Ω v A) (hd : Dir Ω ρ (dotv n v)) :
    Tang Ω v A := by
  have c : Continuous (fun x => Real.sqrt (sqv (J ρ) x)) :=
    (continuous_finsetSum _ (fun i _ => (h.g1 i).continuous.pow 2)).sqrt
  apply hd.tang h (normal_sob h hv).m hv c
  filter_upwards [h.matching] with r h1
  exact fun x hx => (matched_dot (h1 x hx) _).trans (mul_comm _ _)
end

/-! ## Recovery of the normal derivatives -/

section
def H1 (Ω : Set (Space d)) (f : Sc d) : Prop := ∃ a, Sob Ω f a
def H2 (Ω : Set (Space d)) (f : Sc d) : Prop :=
  ∃ a, Sob Ω f a ∧ ∀ i, H1 Ω (a i)
def Hvec (Ω : Set (Space d)) (v : Grad d) : Prop := ∀ i, H1 Ω (v i)
def Hmat (Ω : Set (Space d)) (A : Block d) : Prop := ∀ i, Hvec Ω (A i)
def Full (Ω : Set (Space d)) (A : Block d) (W : Cube d) : Prop :=
  ∀ i, Sv Ω (A i) (W i)

variable {f g : Sc d} {v a : Grad d} {A G : Block d}

lemma Sob.h1 (h : Sob Ω f a) : H1 Ω f := ⟨a,h⟩
lemma H1.m (h : H1 Ω f) : m2 (vol Ω) f := h.choose_spec.m
lemma H1.add (u : H1 Ω f) (w : H1 Ω g) : H1 Ω (f+g) :=
  (u.choose_spec.add w.choose_spec).h1
lemma H1.sub (u : H1 Ω f) (w : H1 Ω g) : H1 Ω (f-g) :=
  (u.choose_spec.sub w.choose_spec).h1

lemma H1.coeff (u : H1 Ω f) (h : IsC31Domain Ω) (w : C1 g) : H1 Ω (g*f) :=
  (u.choose_spec.coeff h w).h1
lemma H1.cg (u : H1 Ω f) (e : f =ᵐ[vol Ω] g) : H1 Ω g :=
  (u.choose_spec.cg (b:=u.choose) e (fun _ => EventuallyEq.rfl)).h1
lemma H1.sum {I : Type} [Fintype I] {F : I → Sc d} (u : ∀ i, H1 Ω (F i)) :
    H1 Ω (fun x => ∑ i, F i x) := by
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i by ext;simp]
  exact (Sob.sum (fun i => (u i).choose_spec)).h1
lemma Hvec.mv (h : Hvec Ω v) : Mv Ω v := fun i => (h i).m
lemma Hvec.sv (h : Hvec Ω v) : ∃ A, Sv Ω v A :=
  ⟨fun i => (h i).choose,fun i => (h i).choose_spec⟩
lemma Sv.hv (h : Sv Ω v A) : Hvec Ω v := fun i => (h i).h1
lemma Hmat.ma (h : Hmat Ω A) : Ma Ω A := fun i => (h i).mv
lemma Hmat.full (h : Hmat Ω A) : ∃ W, Full Ω A W :=
  ⟨fun i => (h i).sv.choose,fun i => (h i).sv.choose_spec⟩

lemma H2.h1 (h : H2 Ω f) : H1 Ω f := h.choose_spec.1.h1
lemma H2.of_der (h : H2 Ω f) (m : Domain Ω) (k : Sob Ω f a) : Hvec Ω a :=
  fun i => (h.choose_spec.2 i).cg (sob_unique m h.choose_spec.1 k i)
lemma H2.add (u : H2 Ω f) (w : H2 Ω g) : H2 Ω (f+g) :=
  ⟨_,u.choose_spec.1.add w.choose_spec.1,fun i => (u.choose_spec.2 i).add (w.choose_spec.2 i)⟩
lemma H2.coeff (u : H2 Ω f) (h : IsC31Domain Ω) (w : C2 g) : H2 Ω (g*f) :=
  ⟨_,u.choose_spec.1.coeff h (c1_of_c2 w),fun i =>
    ((u.choose_spec.2 i).coeff h (c1_of_c2 w)).add (u.h1.coeff h (pd_of_c2 w i))⟩

lemma Hvec.ax (h : Hvec Ω v) (hc : IsC31Domain Ω) (hg : Cmat G) :
    Hvec Ω (ax G v) :=
  fun i => H1.sum (F:=fun j => G i j * v j) (fun j => (h j).coeff hc (hg i j))
end

section
variable {f g k : Sc d} {v w a : Grad d} {A B G : Block d}

lemma dot2_add (hf : m2 (vol Ω) f) (hg : m2 (vol Ω) g) (hk : m2 (vol Ω) k) :
    dot2 Ω (f+g) k = dot2 Ω f k + dot2 Ω g k := by
  simp only [dot2,Pi.add_apply,add_mul,integral_add (int_mul2 hf hk) (int_mul2 hg hk)]

lemma dot2_sub (hf : m2 (vol Ω) f) (hg : m2 (vol Ω) g) (hk : m2 (vol Ω) k) :
    dot2 Ω (f-g) k = dot2 Ω f k - dot2 Ω g k := by
  simp only [dot2,Pi.sub_apply,sub_mul,integral_sub (int_mul2 hf hk) (int_mul2 hg hk)]

lemma dot2_smul (t : ℝ) (f g : Sc d) :
    dot2 Ω (t • f) g = t * dot2 Ω f g := by
  simp only [dot2,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

lemma dot2_flip (f g : Sc d) : dot2 Ω f g = dot2 Ω g f := by
  simp only [dot2,mul_comm]

lemma vdot_sub (hv : Mv Ω v) (hu : Mv Ω a) (hw : Mv Ω w) :
    vdot Ω (v-a) w = vdot Ω v w - vdot Ω a w := by
  simp only [vdot,Pi.sub_apply,dot2_sub (hv _) (hu _) (hw _),Finset.sum_sub_distrib]

lemma vdot_smul (t : ℝ) (v w : Grad d) :
    vdot Ω (t • v) w = t * vdot Ω v w := by
  simp only [vdot,Pi.smul_apply,dot2_smul,Finset.mul_sum]

lemma addot (ha : Ma Ω A) (hb : Ma Ω B) :
    adot Ω A B = ∫ x in Ω, ∑ i, dotv (A i) (B i) x := by
  have hi (i) : Integrable (dotv (A i) (B i)) (vol Ω) := vdot_int (ha i) (hb i)
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => vdot_eq (ha i) (hb i)
  · exact fun i _ => hi i

lemma low_m {L : Low d} (hl : LowLin Ω L) (hv : Mv Ω v) (ha : Ma Ω A) :
    Mv Ω (L v A) := fun i => (hl i).mem hv ha

def force (t : ℝ) (L : Low d) (u v : Grad d) (A : Block d) : Grad d :=
  t⁻¹ • (u-v) - L v A

def BaseWeak (Ω : Set (Space d)) (G : Block d) (f v : Grad d) (A : Block d) :=
  Tang Ω v A ∧ Mv Ω f ∧ ∀ w B, Tang Ω w B → adot Ω (lead G A) B = vdot Ω f w

lemma to_base {t : ℝ} {L : Low d} {u : Grad d} (ht : 0 < t) (hl : LowLin Ω L)
    (hu : Mv Ω u) (h : WeakRes Ω (lead G) L u t v A) :
    BaseWeak Ω G (force t L u v A) v A := by
  have hm := h.1.1.mv
  have hx : Mv Ω (u-v) := fun i => (hu i).sub (hm i)
  have hy : Mv Ω (t⁻¹ • (u-v)) := fun i => (hx i).const_smul t⁻¹
  have hz := low_m hl hm h.1.1.ma
  refine ⟨h.1,fun i => (hy i).sub (hz i),fun w B hw => ?_⟩
  have he := h.2 w B hw
  rw [force,vdot_sub hy hz hw.1.mv,vdot_smul,vdot_sub hu hm hw.1.mv]
  field_simp
  linarith only [he]
end

section
def projD (p v : Grad d) (A : Block d) := ∑ i, weighted (v i) (A i) (p i)
def corr (p v : Grad d) : Grad d := fun j x => ∑ i, pd j (p i) x * v i x
def correction (p : Grad d) (R : Block d) : Sc d :=
  fun x => ∑ i, ∑ j, pd j (p i) x * R i j x
def projectForce (p f : Grad d) (R : Block d) := dotv p f - correction p R

variable {ρ : Sc d} {v p f a : Grad d} {A G R : Block d}

lemma cm_ve (h : Domain Ω) (hp : ∀ i, Continuous (p i)) (hv : Mv Ω v) :
    m2 (vol Ω) (dotv p v) :=
  memLp_finsetSum _ fun i _ => h.cm_mul (hp i) (hv i)

lemma correction_m (h : Domain Ω) (hp : ∀ i, C1 (p i)) (hr : Ma Ω R) :
    m2 (vol Ω) (correction p R) := memLp_finsetSum _ fun i _ =>
  memLp_finsetSum _ fun j _ => h.cm_mul (pd_c1 (hp i) j) (hr i j)

lemma corr_h (hc : IsC31Domain Ω) (hp : ∀ i, C2 (p i)) (hv : Hvec Ω v) :
    Hvec Ω (corr p v) :=
  fun j => H1.sum (F:=fun i => pd j (p i)*v i) fun i => (hv i).coeff hc (pd_of_c2 (hp i) j)

lemma projD_eq (p v : Grad d) (A : Block d) (j : Fin d) (x : Space d) :
    projD p v A j x = (∑ i, p i x*A i j x) + corr p v j x := by
  simp [projD,weighted,Finset.sum_apply,Finset.sum_add_distrib,corr]

lemma ax_projD (G : Block d) (p v : Grad d) (A : Block d) (j : Fin d) (x : Space d) :
    ax G (projD p v A) j x =
      (∑ i, p i x * lead G A i j x) + ax G (corr p v) j x := by
  simp only [ax,projD_eq,mul_add,Finset.sum_add_distrib,Finset.mul_sum,lead]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma projD_principal (G : Block d) (p v a : Grad d) (A : Block d) (φ : Sc d) (x : Space d) :
    dotv (ax G (projD p v A)) a x - dotv (ax G (corr p v)) a x +
      correction p (lead G A) x * φ x =
    ∑ i, dotv (lead G A i) (tder p φ a i) x := by
  have e : dotv (ax G (projD p v A)) a x - dotv (ax G (corr p v)) a x =
      ∑ i, ∑ j, p i x * lead G A i j x * a j x := by
    simp only [dotv,ax_projD,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [Finset.sum_comm,add_sub_cancel_right]
  rw [e]
  simp only [correction,Finset.sum_mul,← Finset.sum_add_distrib,dotv,tder,weighted,
    Pi.add_apply,Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end

section
def Side (Ω : Set (Space d)) (ρ : Sc d) (D : Prop) (f : Sc d) :=
  D → Dir Ω ρ f

def SEquation (Ω : Set (Space d)) (ρ : Sc d) (G : Block d) (D : Prop)
    (u : Sc d) (a : Grad d) (g : Sc d) (b : Grad d) :=
  Sob Ω u a ∧ Side Ω ρ D u ∧ m2 (vol Ω) g ∧ Hvec Ω b ∧
    ∀ φ c, Sob Ω φ c → Side Ω ρ D φ →
      vdot Ω (ax G a) c = dot2 Ω g φ + vdot Ω b c

def SRegular (Ω : Set (Space d)) (ρ : Sc d) (G : Block d) :=
  ∀ D u a g b, SEquation Ω ρ G D u a g b → H2 Ω u

variable {ρ φ : Sc d} {p f n v a : Grad d} {A G : Block d}

lemma project_test (m : Domain Ω) (hg : Cmat G) (hp : ∀ i, C2 (p i))
    (hc : IsC31Domain Ω) (hv : BaseWeak Ω G f v A) (u : Sob Ω φ a)
    (test : Tang Ω (times p φ) (tder p φ a)) :
    vdot Ω (ax G (projD p v A)) a =
      dot2 Ω (projectForce p f (lead G A)) φ + vdot Ω (ax G (corr p v)) a := by
  have hv' := hv.1.1
  have hf := hv.2.1
  have pc (i) := c1_of_c2 (hp i)
  have hr : Ma Ω (lead G A) := fun i => ax_m m hg (hv'.ma i)
  have hp1 : Mv Ω (ax G (projD p v A)) := ax_m m hg (dotv_sob hc pc hv').dm
  have hp2 := ax_m m hg (corr_h hc hp hv'.hv).mv
  have h1 := cm_ve m (fun i => (pc i).continuous) hf
  have h2 := correction_m m pc hr
  have e := hv.2.2 _ _ test
  rw [addot hr test.1.ma, vdot_eq hf test.1.mv] at e
  have he (x) : (∑ i, f i x * times p φ i x) = dotv p f x * φ x := by
    simp only [times,Pi.mul_apply,dotv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (x) := (projD_principal G p v a A φ x).symm
  simp_rw [hi,he] at e
  have ii : Integrable (dotv (ax G (projD p v A)) a) (vol Ω) := vdot_int hp1 u.dm
  have jj : Integrable (dotv (ax G (corr p v)) a) (vol Ω) := vdot_int hp2 u.dm
  rw [integral_add] at e
  all_goals try exact ii.sub jj
  all_goals try exact int_mul2 h2 u.m
  rw [integral_sub ii jj] at e
  rw [projectForce,dot2_sub h1 h2 u.m,vdot_eq hp1 u.dm,vdot_eq hp2 u.dm]
  unfold dot2
  simp only [dotv,vol] at e ⊢
  linarith only [e]

lemma projected_regular (h : Geom Ω ρ n) (hg : Cmat G) (hr : SRegular Ω ρ G)
    (hv : BaseWeak Ω G f v A) (hp : ∀ i, C2 (p i)) (D : Prop)
    (hd : Side Ω ρ D (dotv p v))
    (ht : ∀ φ b, Sob Ω φ b → Side Ω ρ D φ → Tang Ω (times p φ) (tder p φ b)) :
    H2 Ω (dotv p v) := by
  have pc (i) := c1_of_c2 (hp i)
  have hl : Ma Ω (lead G A) := fun i => ax_m h.m hg (hv.1.1.ma i)
  exact hr D _ (projD p v A) (projectForce p f (lead G A)) (ax G (corr p v))
    ⟨dotv_sob h.domain pc hv.1.1,hd,(cm_ve h.m (fun i => (pc i).continuous) hv.2.1).sub
      (correction_m h.m pc hl),(corr_h h.domain hp hv.1.1.hv).ax h.domain hg,
      fun _ _ u hn => project_test h.m hg hp h.domain hv u (ht _ _ u hn)⟩
end

section
def TP (n : Grad d) : Block d := fun i j x => (if i = j then 1 else 0) - n i x*n j x

lemma TP_eq (n : Grad d) (i j : Fin d) (x) :
    TP n i j x = (if i=j then 1 else 0) - n i x*n j x := rfl

lemma TP_c {n : Grad d} (hn : ∀ i, C2 (n i)) (i j) : C2 (TP n i j) := by
  show ContDiff ℝ 2 _
  rw [show TP n i j = (fun x => (if i=j then 1 else 0) - n i x*n j x) from
      funext (TP_eq n i j)]
  exact contDiff_const.sub ((hn i).mul (hn j))

lemma TP_dot (n v : Grad d) (i) (x : Space d) :
    dotv (TP n i) v x = v i x - n i x * dotv n v x := by
  simp [dotv,TP_eq,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_assoc,Finset.mul_sum]

variable {ρ f : Sc d} {n v a : Grad d} {A G : Block d}

lemma tang_project (h : Geom Ω ρ n) (i : Fin d) (hf : Sob Ω f a) :
    Tang Ω (times (TP n i) f) (tder (TP n i) f a) := by
  have hv := times_sv h.domain (fun j => c1_of_c2 (TP_c h.c i j)) hf
  refine tang_of_null h hv ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin,h.matching] with r hr he
  symm
  have e (x) (hx : x ∈ layer Ω ρ (2*r)) : dotv (J ρ) (times (TP n i) f) x = 0 := by
    rw [dotv_times,matched_dot (he x hx)]
    have hh : dotv n (TP n i) x = dotv (TP n i) n x := by simp [dotv,mul_comm]
    have hx' : dotv n n x = 1 := by simpa [sqv,dotv,sq] using (he x hx).1
    rw [hh,TP_dot,hx',mul_one,sub_self,mul_zero,zero_mul]
  refine (surf_eq (F:=_) (G:=0) hr h ?_).trans ?_
  · intro x hx
    simp only [Pi.mul_apply,e x hx,zero_mul,Pi.zero_apply]
  · simp [surf]

theorem vector_regular (h : Geom Ω ρ n) (hg : Cmat G) (hr : SRegular Ω ρ G)
    (hv : BaseWeak Ω G v a A) : Hmat Ω A := by
  have z : H2 Ω (dotv n a) :=
    projected_regular h hg hr hv h.c True (fun _ => normal_dir h hv.1)
      (fun _ _ u hz => ((hz trivial).null h u.m).times_tang h u (fun i => c1_of_c2 (h.c i)))
  intro i
  have t := projected_regular h hg hr hv (TP_c h.c i) False False.elim
    (fun _ _ u _ => tang_project h i u)
  have e : dotv (TP n i) a + n i * dotv n a = a i := by
    ext x
    simp [TP_dot]
  have y := t.add (z.coeff h.domain (h.c i))
  rw [e] at y
  exact y.of_der h.m (hv.1.1 i)

lemma linear_H2 (h : Geom Ω ρ n) {K : ℝ} (hk : 0 ≤ K)
    (hr : SRegular Ω ρ (metricG K n)) (hu : Tang Ω v A) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ w B W, WeakRes Ω (lead (metricG K n)) (low (metricG K n) (adjustZ K n)) v t w B ∧
        energy Ω w B ≤ C^2 ∧ Full Ω B W := by
  obtain ⟨C,t₀,e,f,k⟩ := weak_resolvent (h.ell hk) hu
  refine ⟨C,t₀,e,f,fun t ht he => ?_⟩
  obtain ⟨w,B,y,b⟩ := k t ht he
  obtain ⟨W,hW⟩ := (vector_regular h (metric_c1 h.c _) hr
    (to_base ht (h.ell hk).lower hu.1.mv y)).full
  exact ⟨w,B,W,y,b,hW⟩
end

section
def Div2 (Ω : Set (Space d)) (A : Grad d) :=
  Mv Ω A ∧ ∃ f, m2 (vol Ω) f ∧ ∀ φ : Sc d, C2 φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, dotv A (J φ) x) = -(∫ x in Ω, f x * φ x)

lemma cm_j (h : Domain Ω) {φ : Sc d} (hc : C1 φ) :
    Mv Ω (J φ) := fun i => h.cm (pd_c1 hc i)

lemma dotv_int {v a : Grad d} (hv : Mv Ω v) (ha : Mv Ω a) :
    Integrable (dotv v a) (vol Ω) := vdot_int hv ha

variable {A B : Grad d} {g : Sc d}

lemma dotv_add (A B C : Grad d) (x) : dotv (A+B) C x = dotv A C x + dotv B C x := by
  simp [dotv,add_mul,Finset.sum_add_distrib]
lemma dotv_sub (A B C : Grad d) (x) : dotv (A-B) C x = dotv A C x - dotv B C x := by
  simp [dotv,sub_mul,Finset.sum_sub_distrib]

lemma Div2.add (h : Div2 Ω A) (k : Div2 Ω B) (m : Domain Ω) : Div2 Ω (A+B) := by
  obtain ⟨a,f,hf,e⟩ := h
  obtain ⟨b,g,hg,y⟩ := k
  refine ⟨fun i => (a i).add (b i),f+g,hf.add hg,?_⟩
  intro φ hc hs
  have p := m.cm (c1_of_c2 hc).continuous
  have q := cm_j m (c1_of_c2 hc)
  simp only [dotv_add,Pi.add_apply,add_mul]
  rw [integral_add (dotv_int a q) (dotv_int b q),integral_add (int_mul2 hf p) (int_mul2 hg p),
    e _ hc hs,y _ hc hs,neg_add]

lemma Div2.sub (h : Div2 Ω A) (k : Div2 Ω B) (m : Domain Ω) : Div2 Ω (A-B) := by
  obtain ⟨a,f,hf,e⟩ := h
  obtain ⟨b,g,hg,y⟩ := k
  refine ⟨fun i => (a i).sub (b i),f-g,hf.sub hg,?_⟩
  intro φ hc hs
  have p := m.cm (c1_of_c2 hc).continuous
  have q := cm_j m (c1_of_c2 hc)
  simp only [dotv_sub,Pi.sub_apply,sub_mul]
  rw [integral_sub (dotv_int a q) (dotv_int b q),integral_sub (int_mul2 hf p) (int_mul2 hg p),
    e _ hc hs,y _ hc hs]
  abel

lemma Div2.zero (Ω : Set (Space d)) : Div2 Ω 0 :=
  ⟨fun _ => MemLp.zero,0,MemLp.zero,fun _ _ _ => by simp [dotv]⟩

lemma Div2.sum {I : Type} [Fintype I] {V : I → Grad d} (h : ∀ i, Div2 Ω (V i))
    (m : Domain Ω) : Div2 Ω (∑ i, V i) := by
  classical
  suffices a : ∀ s : Finset I, Div2 Ω (∑ i ∈ s, V i) from a _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih m

lemma Div2.coeff (h : Div2 Ω A) (m : Domain Ω) (hg : C2 g) :
    Div2 Ω (times A g) := by
  obtain ⟨a,f,hf,e⟩ := h
  have c := c1_of_c2 hg
  have u : Mv Ω (times A g) := fun i => by
    unfold times
    rw [mul_comm]
    exact m.cm_mul c.continuous (a i)
  have v := cm_ve m (p:=J g) (fun i => pd_c1 c i) a
  refine ⟨u,g*f+dotv (J g) A,(m.cm_mul c.continuous hf).add v,?_⟩
  intro φ hp hs
  have E := e (g*φ) (hg.mul hp) (tsupport_mul_subset_right.trans hs)
  have id (x : Space d) : dotv A (J (g*φ)) x =
      dotv (times A g) (J φ) x + dotv (J g) A x * φ x := by
    simp only [dotv,J,pd_mul (cd_c1 c) (cd_c1 (c1_of_c2 hp)),times,Pi.add_apply,Pi.mul_apply,
      Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have cp := c1_of_c2 hp
  have im := int_mul2 v (m.cm cp.continuous)
  have ei (x : Space d) : f x * (g*φ) x = (g*f) x * φ x := by simp;ring
  simp_rw [id,ei] at E
  rw [integral_add (dotv_int u (cm_j m cp)) im] at E
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (int_mul2 (m.cm_mul c.continuous hf) (m.cm cp.continuous)) im]
  linarith only [E]
end

section
variable {ρ f u : Sc d} {v a b : Grad d} {G : Block d} {D : Prop}

lemma Hvec.div2 (hv : Hvec Ω v) (hc : IsC31Domain Ω) : Div2 Ω v := by
  obtain ⟨A,ha⟩ := hv.sv
  refine ⟨hv.mv,tr A,tr_m ha.ma,?_⟩
  intro φ hφ hs
  have h := Domain.ofC hc
  have q := c1_of_c2 hφ
  change (∫ x in Ω, ∑ i, v i x * J φ i x) = -dot2 Ω (tr A) φ
  rw [← vdot_eq hv.mv (cm_j h q),tr_pair ha.ma (h.cm q.continuous),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => weak_of_sob hc (ha i) q hs i

def along (i : Fin d) (f : Sc d) : Grad d := fun j => if j=i then f else 0

lemma along_m (i : Fin d) (h : m2 (vol Ω) f) : Mv Ω (along i f) := by
  intro j
  unfold along
  split
  · exact h
  · exact MemLp.zero

lemma dotv_along (i : Fin d) (f : Sc d) (v : Grad d) (x) :
    dotv (along i f) v x = f x * v i x := by
  simp [dotv,along,apply_ite (fun g : Sc d => g x),ite_mul]

lemma curl_div (h : Domain Ω) (hc : IsC31Domain Ω) (ha : Sob Ω u a) (i j : Fin d) :
    Div2 Ω (along i (a j) - along j (a i)) := by
  have vi := along_m i (ha.dm j)
  have vj := along_m j (ha.dm i)
  refine ⟨fun k => (vi k).sub (vj k),0,MemLp.zero,?_⟩
  intro φ hφ hs
  have e (i j : Fin d) : (∫ x in Ω, a j x * pd i φ x) =
      -(∫ x in Ω, u x * pd j (pd i φ) x) :=
    neg_eq_iff_eq_neg.mp (weak_of_sob hc ha (pd_of_c2 hφ i) ((pd_supp _ _).trans hs) j).symm
  simp only [dotv_sub,dotv_along,J,Pi.zero_apply,zero_mul,integral_zero,neg_zero]
  rw [integral_sub (int_mul2 (ha.dm j) (h.cm (pd_c1 (c1_of_c2 hφ) i)))
    (int_mul2 (ha.dm i) (h.cm (pd_c1 (c1_of_c2 hφ) j))),e,e,pd_comm hφ j i,sub_self]

lemma along_h1 (hm : m2 (vol Ω) f) (h : ∀ i, Div2 Ω (along i f)) : H1 Ω f := by
  choose a ha he using fun i => (h i).2
  refine ⟨a,hm,ha,?_⟩
  intro i φ hφ _ hs
  have t := he i φ (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) hs
  simpa only [dotv_along] using t

lemma scalar_div {n : Grad d} (h : Geom Ω ρ n) (hg : Cmat G)
    (e : SEquation Ω ρ G D u a f b) : Div2 Ω (ax G a) := by
  obtain ⟨_,g,hm,he⟩ := e.2.2.2.1.div2 h.domain
  have m := h.m
  have ha := ax_m m hg e.1.dm
  have hb := e.2.2.2.1.mv
  refine ⟨ha,g-f,hm.sub e.2.2.1,?_⟩
  intro φ hφ hs
  have hp := c1_of_c2 hφ
  have q := cm_j m hp
  have hdir : Side Ω ρ D φ := by
    intro _
    apply NullTr.dir _ h (sob_c1 m hp)
    apply tendsto_const_nhds.congr'
    have ev := h.collar (P:=fun x => φ x = 0) (fun x hx => by
      have hxo : x ∉ tsupport φ := fun hj => hx.2 (m.op.interior_eq.symm ▸ hs hj)
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxo] with y hy
      exact image_eq_zero_of_notMem_tsupport hy)
    filter_upwards [eventually_mem_nhdsWithin,ev] with r hr hy
    symm
    refine (surf_eq (G:=0) hr h (fun x hx => by simp [hy x hx.1 hx.2])).trans ?_
    simp [surf]
  have w := e.2.2.2.2 φ (J φ) (sob_c1 m hp) hdir
  have vv := he _ hφ hs
  change (∫ x in Ω, ∑ i, ax G a i x * J φ i x) = -dot2 Ω (g-f) φ
  change (∫ x in Ω, ∑ i, b i x * J φ i x) = -dot2 Ω g φ at vv
  rw [← vdot_eq hb q] at vv
  rw [← vdot_eq ha q,dot2_sub hm e.2.2.1 (m.cm hp.continuous)]
  linarith
end

abbrev Cvector (p : Grad d) := ∀ i, C2 (p i)
lemma Cvector.c1 {p : Grad d} (hp : Cvector p) (i) : C1 (p i) := c1_of_c2 (hp i)

lemma cv_dot {p m : Grad d} (hp : Cvector p) (hm : Cvector m) :
    C2 (dotv p m) := ContDiff.sum fun i _ => (hp i).mul (hm i)
lemma cv_ax {G : Block d} (hg : ∀ i, Cvector (G i)) {p : Grad d}
    (hp : Cvector p) : Cvector (ax G p) := fun i =>
  ContDiff.sum fun j _ => (hg i j).mul (hp j)
lemma times_hv {p : Grad d} {f : Sc d} (hc : IsC31Domain Ω)
    (hp : Cvector p) (hf : H1 Ω f) : Hvec Ω (times p f) :=
  fun i => by change H1 Ω (p i * f); exact hf.coeff hc (hp.c1 i)

def parts (m p : Grad d) (q : Sc d) (i : Fin d) :=
  along i q - times (times p q) (m i)

lemma parts_div {a p m : Grad d} {u : Sc d} (hc : IsC31Domain Ω)
    (ha : Sob Ω u a) (hp : Cvector p)
    (hw : Hvec Ω (a-times m (dotv p a))) (i : Fin d) :
    Div2 Ω (parts m p (dotv p a) i) := by
  have h := Domain.ofC hc
  have h1 := Div2.sum (fun j => (curl_div h hc ha i j).coeff h (hp j)) h
  have h2 := (times_hv hc hp (hw i)).div2 hc
  convert h1.add h2 h using 1
  funext j x
  simp only [parts,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,times,Pi.mul_apply,along]
  simp only [apply_ite (fun g : Sc d => g x),Pi.zero_apply,sub_mul,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases e : j=i
  · simp [e,dotv,mul_comm];ring
  · simp [e,dotv,mul_comm];ring

lemma parts_lin (m p b : Grad d) (q : Sc d) :
    ∑ i, times (parts m p q i) (b i) =
    times b q - times (times p q) (dotv b m) := by
  funext j x
  simp only [Finset.sum_apply,times,parts,Pi.mul_apply,Pi.sub_apply,along,dotv,
    apply_ite (fun g : Sc d => g x),Pi.zero_apply,sub_mul,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]
  apply congrArg₂ (· - ·)
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

lemma ax_sub (G : Block d) (a m : Grad d) (q : Sc d) :
    ax G a - ax G (a-times m q) = times (ax G m) q := by
  funext i x
  simp only [Pi.sub_apply,ax,times,Pi.mul_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma div_combine {v : Grad d} {f g : Sc d} (m : Domain Ω) (hf : C2 f) (hg : C2 g)
    (hne : ∀ x, f x^2+g x^2 ≠ 0)
    (u : Div2 Ω (times v f)) (w : Div2 Ω (times v g)) : Div2 Ω v := by
  have hh := (hf.pow 2).add (hg.pow 2)
  have h1 := u.coeff m (hf.div hh hne)
  have h2 := w.coeff m (hg.div hh hne)
  convert h1.add h2 m using 1
  ext i x
  simp only [times,Pi.add_apply,Pi.mul_apply,Pi.div_apply]
  have := hne x
  field_simp

section
variable {G : Block d} {m p a : Grad d} {u : Sc d}

lemma div_denom (h : PD univ G) (m p : Grad d) (x) :
    dotv (ax G m) m x ^ 2 + (1 - dotv p m x)^2 ≠ 0 := by
  intro e
  have hl : ∑ i, m i x * m i x ≤ dotv (ax G m) m x := h x trivial (fun i => m i x)
  have he (i : Fin d) : m i x = 0 := by
    have hi : m i x * m i x ≤ dotv (ax G m) m x :=
      (Finset.single_le_sum (f:=fun j => m j x * m j x) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)).trans hl
    have ha : dotv (ax G m) m x = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith only [e,sq_nonneg (1-dotv p m x)])
        (sq_nonneg _))
    nlinarith only [hi,ha]
  have hz : dotv p m x = 0 := by simp [dotv,he]
  rw [hz] at e
  nlinarith [sq_nonneg (dotv (ax G m) m x)]

lemma parts_close (h : Domain Ω) (hg : ∀ i, Cvector (G i)) (hp : Cvector p)
    (hm : Cvector m) (hd : PD univ G) {q : Sc d}
    (hr : ∀ i, Div2 Ω (parts m p q i)) (e : Div2 Ω (times (ax G m) q)) :
    Div2 Ω (times p q) := by
  have u := cv_ax hg hm
  have e1 := Div2.sum (fun i => (hr i).coeff h (u i)) h
  have e2 := Div2.sum (fun i => (hr i).coeff h (hp i)) h
  rw [parts_lin] at e1 e2
  apply div_combine (v:=times p q) h (cv_dot u hm) (contDiff_const.sub (cv_dot hp hm))
    (div_denom hd m p)
  · simpa using e.sub e1 h
  · convert e2 using 1
    ext i x
    simp only [times,Pi.mul_apply,Pi.sub_apply]
    ring

theorem restore (hc : IsC31Domain Ω) (hg : ∀ i, Cvector (G i)) (hd : PD univ G)
    (hm : Cvector m) (hp : Cvector p) (ha : Sob Ω u a) (hdv : Div2 Ω (ax G a))
    (hw : Hvec Ω (a-times m (dotv p a))) : H2 Ω u := by
  let q := dotv p a
  have h := Domain.ofC hc
  have h1 := (hw.ax hc (fun i => (hg i).c1)).div2 hc
  have e := hdv.sub h1 h
  rw [ax_sub] at e
  have hr : ∀ i, Div2 Ω (parts m p q i) := parts_div hc ha hp hw
  have t := parts_close h hg hp hm hd hr e
  have hq : H1 Ω q := by
    apply along_h1 (cm_ve h (fun i => (hp i).continuous) ha.dm)
    intro i
    have e' := (hr i).add (t.coeff h (hm i)) h
    unfold parts at e'
    simpa using e'
  refine ⟨a,ha,fun i => ?_⟩
  have E := (hw i).add (times_hv hc hm hq i)
  simpa only [Pi.sub_apply,sub_add_cancel,q] using E

lemma metric_c2 {n : Grad d} (hn : Cvector n) (K : ℝ) (i) :
    Cvector (metricG K n i) := fun j =>
  contDiff_const.sub ((contDiff_const.mul (hn i)).mul (hn j))
end

/-! ## Tangential variations and near-identity changes of variables -/

section
abbrev Near (Ω : Set (Space d)) (P : Space d → Prop) :=
  ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, P y

def Along (Ω : Set (Space d)) (ρ : Sc d) (X : Grad d) :=
  Cvector X ∧ (∀ i, HasCompactSupport (X i)) ∧ Near Ω (fun y => dotv (J ρ) X y = 0)

def AlongEstimate (Ω : Set (Space d)) (ρ : Sc d) (G : Block d) :=
  ∀ D u a g b, SEquation Ω ρ G D u a g b →
  ∀ X, Along Ω ρ X → H1 Ω (dotv X a)

variable {ρ : Sc d} {n p : Grad d}

lemma closed_cut (h : Domain Ω) :
    ∃ θ : Sc d, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ x ∈ closure Ω, θ =ᶠ[𝓝 x] 1) := by
  obtain ⟨c,hc⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn continuousOn_id
  let r := |c|+1
  have hr : 0 < r := by unfold r;positivity
  let b : ContDiffBump (0:Space d) := ⟨r,r+1,hr,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun x hx => b.eventuallyEq_one_of_mem_ball ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_le_of_lt (hc x hx) ((le_abs_self c).trans_lt (lt_add_one _))

lemma c2_infty {f : Sc d} (h : ContDiff ℝ ∞ f) : C2 f :=
  h.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))

lemma Geom.trans_field (h : Geom Ω ρ n) :
    ∃ p : Grad d, Cvector p ∧ (∀ i, HasCompactSupport (p i)) ∧
      Near Ω (fun y => dotv (J ρ) p y = 1) := by
  have sm (i) := pd_of_c3 h.sm i
  have sq : C2 (sqv (J ρ)) := ContDiff.sum fun i _ => (sm i).pow 2
  obtain ⟨c,hc⟩ := h.m.bd.isCompact_closure.exists_bound_of_continuousOn continuousOn_id
  have hK := h.m.bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  obtain ⟨θ,hs,he,hb⟩ := cutoff_on (frontier Ω)
    ({x | 0 < sqv (J ρ) x} ∩ Metric.ball 0 (c+1)) hK
    ((isOpen_lt continuous_const sq.continuous).inter Metric.isOpen_ball)
    (fun x hx => ⟨(h.near x hx).self_of_nhds.1,by
      rw [Metric.mem_ball,dist_zero_right]
      exact (hc x (frontier_subset_closure hx)).trans_lt (lt_add_one c)⟩)
  let g := fun x => sqv (J ρ) x + (1-θ x)^2
  have g0 (x) : 0 < g x := by
    by_cases ht : x ∈ tsupport θ
    · exact add_pos_of_pos_of_nonneg (hb ht).1 (sq_nonneg _)
    · unfold g
      rw [image_eq_zero_of_notMem_tsupport ht]
      unfold sqv;positivity
  have cg : C2 g := sq.add ((contDiff_const.sub (c2_infty hs)).pow 2)
  have ct : HasCompactSupport θ := (isCompact_closedBall (0:Space d) (c+1)).of_isClosed_subset
    (isClosed_tsupport _) (hb.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
  refine ⟨fun i x => θ x*(pd i ρ x/g x),fun i =>
    (c2_infty hs).mul ((sm i).div cg (fun x => (g0 x).ne')),fun _ => ct.mul_right,?_⟩
  intro x hx
  filter_upwards [he x hx] with y hy
  change θ y = 1 at hy
  simp only [dotv,hy,one_mul,J,← mul_div_assoc,← Finset.sum_div,← pow_two]
  apply (div_eq_iff (g0 y).ne').mpr
  simp [g,hy,sqv,J]

def field (ρ θ : Sc d) (p : Grad d) (i : Fin d) : Grad d :=
  fun j x => θ x * ((if j=i then 1 else 0) - pd i ρ x*p j x)

lemma field_dot (ρ θ : Sc d) (p v : Grad d) (i : Fin d) (x : Space d) :
    dotv (field ρ θ p i) v x = θ x*(v i x - pd i ρ x*dotv p v x) := by
  simp [dotv,field,sub_mul,mul_sub,ite_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
end

lemma dotv_comm (a b : Grad d) : dotv a b = dotv b a := by
  funext x;simp [dotv,mul_comm]

theorem sreg_of_along {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n)
    {G : Block d} (hg : ∀ i, Cvector (G i)) (hd : PD univ G) (he : AlongEstimate Ω ρ G) :
    SRegular Ω ρ G := by
  obtain ⟨p,hp,_,hb⟩ := h.trans_field
  obtain ⟨θ,hθ,ht,hs⟩ := closed_cut h.m
  have hf (i) : Along Ω ρ (field ρ θ p i) := by
    refine ⟨fun j => (c2_infty hθ).mul (contDiff_const.sub ((pd_of_c3 h.sm i).mul (hp j))),
      fun j => ht.mul_right,?_⟩
    intro x hx
    filter_upwards [hb _ hx] with y hy
    rw [dotv_comm,field_dot,dotv_comm,hy]
    simp [J]
  intro D u a g b eq
  refine restore h.domain hg hd (m:=J ρ) (pd_of_c3 h.sm) hp eq.1
    (scalar_div h (fun i => (hg i).c1) eq) ?_
  intro i
  refine (he _ _ _ _ _ eq _ (hf i)).cg ?_
  filter_upwards [h.m.ae] with x hx
  rw [field_dot,(hs _ (subset_closure hx)).eq_of_nhds,Pi.one_apply,one_mul]
  rfl

section
section
variable {E : Type}

def FirstRoot (B : E × ℝ → E × ℝ) (z : E × ℝ) (r : ℝ) :=
  B (z.1,r) = z ∧ ∀ t, |t| ≤ |r| → B (z.1,t) = z → t = r

def root (B : E × ℝ → E × ℝ) (z : E × ℝ) : ℝ := by
  classical
  exact if h : ∃ r, FirstRoot B z r then h.choose else 0

lemma root_eq {B : E × ℝ → E × ℝ} {z : E × ℝ} {r : ℝ} (h : FirstRoot B z r) :
    root B z = r := by
  have e : ∃ t, FirstRoot B z t := ⟨_,h⟩
  rw [root,dif_pos e]
  rcases le_total |e.choose| |r| with a|a
  · exact h.2 _ a e.choose_spec.1
  · exact (e.choose_spec.2 _ a h.1).symm

lemma root_zero {B : E × ℝ → E × ℝ} {x : E} (h : B (x,0) = (x,0)) :
    root B (x,0) = 0 :=
  root_eq ⟨h,fun t ht _ => abs_nonpos_iff.mp (by simpa using ht)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma local_root (B : E × ℝ → E × ℝ) (x : E) (e : ∀ y, (B y).1 = y.1)
    (fix : B (x,0) = (x,0))
    (hc : ContDiffAt ℝ 2 B (x,0))
    (hd : HasFDerivAt B (ContinuousLinearEquiv.refl ℝ (E × ℝ)).toContinuousLinearMap (x,0)) :
    ContDiffAt ℝ 2 (root B) (x,0) ∧
    HasFDerivAt (root B) (ContinuousLinearMap.snd ℝ E ℝ) (x,0) ∧
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), B (z.1,root B z) = z := by
  have hn : (2:ℕ∞ω) ≠ 0 := by norm_num
  let U := hc.toOpenPartialHomeomorph B hd hn
  let f := hc.localInverse hd hn
  have hf : ContDiffAt ℝ 2 f (x,0) := fix ▸ hc.to_localInverse hd hn
  have he : f (x,0) = (x,0) := by
    have k : f (B (x,0)) = (x,0) := hc.localInverse_apply_image hd hn
    rwa [fix] at k
  have h0 : (x,(0:ℝ)) ∈ U.source := hc.mem_toOpenPartialHomeomorph_source hd hn
  have hy : (x,(0:ℝ)) ∈ U.target := fix ▸ hc.image_mem_toOpenPartialHomeomorph_target hd hn
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (U.open_source.mem_nhds h0)
  have ha : ∀ᶠ z in 𝓝 (x,(0:ℝ)), dist (f z) (x,0) < r :=
    hf.continuousAt ((Metric.isOpen_ball (x := (x,(0:ℝ))) (ε := r)).mem_nhds (by rw [he]; exact Metric.mem_ball_self hr))
  have hh : ∀ᶠ z in 𝓝 (x,(0:ℝ)), FirstRoot B z (f z).2 := by
    filter_upwards [U.open_target.mem_nhds hy,ha] with z hz hz'
    have a : B (f z) = z := U.right_inv hz
    have b : (f z).1 = z.1 := (e _).symm.trans (congrArg Prod.fst a)
    have g : (z.1,(f z).2) = f z := by rw [← b]
    refine ⟨by rw [g,a],?_⟩
    intro t ht ht'
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hz'
    have h1 : (z.1,t) ∈ U.source := hb (by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨b ▸ hz'.1,ht.trans_lt hz'.2⟩)
    exact congrArg Prod.snd (U.injOn h1 (U.map_target hz) (ht'.trans a.symm))
  have et : root B =ᶠ[𝓝 (x,(0:ℝ))] fun z => (f z).2 := hh.mono (fun _ h => root_eq h)
  have df : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (E × ℝ)).toContinuousLinearMap (x,0) := by
    have g := (hc.hasStrictFDerivAt' hd hn).to_localInverse.hasFDerivAt
    rw [fix] at g
    exact g
  exact ⟨hf.snd.congr_of_eventuallyEq et,df.snd.congr_of_eventuallyEq et,
    hh.mono (fun z h => by rw [root_eq h];exact h.1)⟩
end
end

section
def coord (p : Grad d) (x : Space d) : Space d := ∑ i, p i x • basisV i

lemma coord_apply (p : Grad d) (x : Space d) (i : Fin d) : coord p x i = p i x := by
  simp [coord,Pi.single_apply,basisV]

lemma coord_dot (ρ : Sc d) (p : Grad d) (x : Space d) :
    fderiv ℝ ρ x (coord p x) = dotv (J ρ) p x := by
  rw [fd_expand]
  simp [coord_apply,dotv,J,pd,coordinateDerivative,mul_comm]

lemma coord_c {p : Grad d} (hp : Cvector p) : ContDiff ℝ 2 (coord p) :=
  ContDiff.sum fun i _ => (hp i).smul contDiff_const

lemma coord_cp {p : Grad d} (hp : ∀ i, HasCompactSupport (p i)) :
    HasCompactSupport (coord p) := by
  have h : coord p = ∑ i, (fun x => p i x • basisV i) := by funext x;simp [coord,Finset.sum_apply]
  rw [h]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact HasCompactSupport.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hp i).smul_right (f':=fun _ => basisV i)).add ih

def stepB (ρ : Sc d) (p : Grad d) (z : Space d × ℝ) : Space d × ℝ :=
  (z.1, ρ (z.1 + z.2 • coord p z.1) - ρ z.1 + z.2 * (1 - dotv (J ρ) p z.1))

lemma stepB_zero (ρ : Sc d) (p : Grad d) (x : Space d) : stepB ρ p (x,0) = (x,0) := by
  simp [stepB]

variable {ρ : Sc d} {p X : Grad d}

lemma stepB_c (h : ContDiff ℝ 3 ρ) (hp : Cvector p) : ContDiff ℝ 2 (stepB ρ p) := by
  have g : C2 ρ := h.of_le (by norm_num)
  have k : C2 (dotv (J ρ) p) := ContDiff.sum fun i _ => (pd_of_c3 h i).mul (hp i)
  exact contDiff_fst.prodMk (((g.comp (contDiff_fst.add
    (contDiff_snd.smul ((coord_c hp).comp contDiff_fst)))).sub (g.comp contDiff_fst)).add
    (contDiff_snd.mul (contDiff_const.sub (k.comp contDiff_fst))))
end

lemma stepB_d {ρ : Sc d} {p : Grad d} (h : ContDiff ℝ 3 ρ) (hp : Cvector p) (x : Space d) :
    HasFDerivAt (stepB ρ p) (ContinuousLinearEquiv.refl ℝ (Space d × ℝ)).toContinuousLinearMap (x,0) := by
  have g := h.differentiable (by norm_num)
  have k : C2 (dotv (J ρ) p) := ContDiff.sum fun i _ => (pd_of_c3 h i).mul (hp i)
  have f := hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,(0:ℝ)))
  have r := hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,(0:ℝ)))
  have a := f.add (r.smul (((coord_c hp).differentiable (by norm_num) x).hasFDerivAt.comp _ f))
  have b := (g _).hasFDerivAt.comp _ a
  have c := ((g x).hasFDerivAt.comp _ f)
  have u := r.mul ((((cd_c1 (c1_of_c2 k) x).hasFDerivAt.comp _ f)).const_sub (1:ℝ))
  convert f.prodMk ((b.sub c).add u) using 1 <;> try rfl
  apply ContinuousLinearMap.ext;intro z;apply Prod.ext
  · rfl
  · simp [coord_dot,ContinuousLinearMap.comp_apply]
    ring

section
abbrev Motion (d : ℕ) := ℝ × Space d → Space d

/- The level sets of the defining function are preserved near the boundary.
The initial velocities therefore produce admissible tangential difference
quotients. The inverse maps are only needed for sufficiently small steps. -/
structure Moves (Ω : Set (Space d)) (ρ : Sc d) (X : Grad d) (F : Motion d) : Prop where
  fix : ∀ x, F (0,x) = x
  cd : ∀ x, ContDiffAt ℝ 2 F (0,x)
  vel : ∀ x, HasDerivAt (fun s => F (s,x)) (coord X x) 0
  supp : ∀ s x, x ∉ tsupport (coord X) → F (s,x) = x
  levels : ∀ x ∈ frontier Ω, ∀ᶠ z in 𝓝 ((0:ℝ),x), ρ (F z) = ρ z.2

variable {ρ : Sc d} {n X : Grad d}

lemma make_path (h : Geom Ω ρ n) (hX : Along Ω ρ X) : ∃ F, Moves Ω ρ X F := by
  obtain ⟨p,hp,_,hb⟩ := h.trans_field
  let B := stepB ρ p
  have hr (x) := local_root B x (fun _ => rfl) (stepB_zero ρ p x)
    (stepB_c h.sm hp).contDiffAt (stepB_d h.sm hp x)
  have hK := h.m.bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  obtain ⟨θ,cθ,hθ,sθ⟩ := cutoff_on _ (interior {x | dotv (J ρ) X x = 0}) hK isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (hX.2.2 x hx))
  let Y : Motion d := fun z => z.2 + z.1 • coord X z.2
  let U := fun z : ℝ × Space d => (Y z,θ z.2 * (ρ z.2 - ρ (Y z)))
  let F : Motion d := fun z => Y z + root B (U z) • coord p (Y z)
  have hY : ContDiff ℝ 2 Y := contDiff_snd.add (contDiff_fst.smul
    ((coord_c hX.1).comp contDiff_snd))
  have hρ : C2 ρ := h.sm.of_le (by norm_num)
  have hU : ContDiff ℝ 2 U := hY.prodMk (((c2_infty cθ).comp contDiff_snd).mul
    ((hρ.comp contDiff_snd).sub (hρ.comp hY)))
  have y0 (x) : Y (0,x) = x := by simp [Y]
  have u0 (x) : U (0,x) = (x,0) := by simp [U,y0]
  have r0 (x) : root B (x,0) = 0 := root_zero (stepB_zero _ _ _)
  refine ⟨F,fun x => by simp [F,u0,r0,y0],?_,?_,?_,?_⟩
  · intro x
    have c : ContDiffAt ℝ 2 (root B) (U (0,x)) := by rw [u0];exact (hr x).1
    exact hY.contDiffAt.add ((c.comp _ hU.contDiffAt).smul ((coord_c hp).comp hY).contDiffAt)
  · intro x
    let y := fun s : ℝ => Y (s,x)
    have e : y 0 = x := y0 x
    have dy : HasDerivAt y (coord X x) 0 := by
      simpa [y,Y] using (((hasDerivAt_id' (0:ℝ)).smul_const (coord X x)).const_add x)
    have eq : θ x * dotv (J ρ) X x = 0 := by
      by_cases hx : x ∈ tsupport θ
      · exact mul_eq_zero_of_right _ (interior_subset (s:={x | dotv (J ρ) X x = 0}) (sθ hx))
      · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
    have a := (((h.sm.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ dy).const_sub
      (ρ x)).const_mul (θ x)
    rw [e,coord_dot,mul_neg,eq,neg_zero] at a
    have du : HasDerivAt (fun s => U (s,x)) (coord X x,0) 0 := dy.prodMk a
    have dr := (hr x).2.1
    rw [← u0 x] at dr
    have dk := dr.comp_hasDerivAt (f:=fun s => U (s,x)) 0 du
    have dp := ((coord_c hp).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ dy
    have dt := dy.add (dk.smul dp)
    simp only [Function.comp_apply,u0,r0,show (ContinuousLinearMap.snd ℝ (Space d) ℝ) (coord X x,0) = 0 from rfl,zero_smul,add_zero] at dt
    exact dt
  · intro s x hx
    have a : Y (s,x) = x := by simp [Y,image_eq_zero_of_notMem_tsupport hx]
    simp [F,U,a,r0]
  · intro x hx
    have cy := hY.continuous.tendsto (0,x)
    have cu := hU.continuous.tendsto (0,x)
    rw [y0] at cy
    rw [u0] at cu
    filter_upwards [cy.eventually (hb x hx),cu.eventually (hr x).2.2,
      (continuous_snd.tendsto ((0:ℝ),x)).eventually (hθ x hx)] with z ez bz tz
    have a : ρ (F z) - ρ (Y z) + root B (U z) * (1 - dotv (J ρ) p (Y z)) =
        θ z.2 * (ρ z.2 - ρ (Y z)) := congrArg Prod.snd bz
    change θ z.2 = 1 at tz
    rw [ez,tz] at a
    linarith
end

section
abbrev slice {E : Type} (F : ℝ × Space d → E) (s : ℝ) (x : Space d) := F (s,x)

abbrev DX (F : Motion d) (z : ℝ × Space d) := fderiv ℝ (slice F z.1) z.2

lemma slice_cd {F : Motion d} {z : ℝ × Space d} (h : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 2 (slice F z.1) z.2 :=
  h.comp (f:=fun x => (z.1,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma dx_eq {F : Motion d} {z : ℝ × Space d} (h : ContDiffAt ℝ 2 F z) :
    DX F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ (Space d)) := by
  have g : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ (Space d)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp (f:=fun x => (z.1,x)) _ g).fderiv

lemma dx_cd {F : Motion d} {z : ℝ × Space d} (h : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 1 (DX F) z := by
  have a : ContDiffAt ℝ 1 (fderiv ℝ F) z := h.fderiv_right (by norm_num)
  exact (a.clm_comp (contDiffAt_const (c:=ContinuousLinearMap.inr ℝ ℝ (Space d)))).congr_of_eventuallyEq
    ((h.eventually (by norm_num)).mono (fun _ g => dx_eq g))

lemma uniform_ev {E : Type} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) {P : ℝ → E → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 ((0:ℝ),x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ s, P t x := by
  refine compact_event hs ?_
  intro x hx
  have a := h x hx
  rw [nhds_prod_eq] at a
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp a
  exact ⟨V,hV,Eventually.mono hU fun t ht y hy => hUV (show (t,y) ∈ U ×ˢ V from ⟨ht,hy⟩)⟩

variable {ρ : Sc d} {X : Grad d} {F : Motion d}

lemma Moves.slice0 (h : Moves Ω ρ X F) : slice F 0 = id := funext h.fix

lemma Moves.dx0 (h : Moves Ω ρ X F) (x : Space d) :
    DX F (0,x) = ContinuousLinearMap.id ℝ (Space d) := by
  change fderiv ℝ (slice F 0) x = _
  rw [h.slice0,fderiv_id]
end

abbrev Jac (F : Motion d) (z : ℝ × Space d) := (DX F z).det

lemma jac_cd {F : Motion d} {z : ℝ × Space d} (h : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 1 (Jac F) z := by
  let b := Module.finBasis ℝ (Space d)
  have e : Jac F = fun v => (LinearMap.toMatrix b b (DX F v).toLinearMap).det := by
    funext v
    rw [LinearMap.det_toMatrix]
  rw [e]
  simp only [Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  refine contDiffAt_const.mul (contDiffAt_prod ?_)
  intro i _
  exact ((b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp (f:=fun w =>
    DX F w (b i)) _ ((dx_cd h).clm_apply contDiffAt_const))

lemma Moves.jac0 {F : Motion d} {ρ : Sc d} {X : Grad d} (h : Moves Ω ρ X F)
    (x : Space d) : Jac F (0,x) = 1 := by
  unfold Jac
  rw [h.dx0]
  exact LinearMap.det_id

def SmallD (f : Space d → Space d) :=
  ∀ x, ContDiffAt ℝ 2 f x ∧ ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (Space d)‖ < 1/2 ∧
    1/2 < (fderiv ℝ f x).det ∧ (fderiv ℝ f x).det < 2

lemma small_homeo {f : Space d → Space d} (h : SmallD f) :
    ∃ e : Space d ≃ₜ Space d, ⇑e = f ∧ ContDiff ℝ 1 e.symm := by
  let I := ContinuousLinearEquiv.refl ℝ (Space d)
  have da (x) := ((h x).1.differentiableAt (by norm_num)).hasFDerivAt
  have ha : ApproximatesLinearOn f I.toContinuousLinearMap univ (1/2) := by
    refine LipschitzOnWith.approximatesLinearOn
      ((convex_univ : Convex ℝ (Set.univ : Set (Space d))).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f':=fun x => fderiv ℝ f x - ContinuousLinearMap.id ℝ (Space d)) ?_ ?_)
    · exact fun x _ => ((da x).sub (hasFDerivAt_id _)).hasFDerivWithinAt
    · intro x _
      exact NNReal.coe_le_coe.mp (by simpa using (h x).2.1.le)
  have hb : Subsingleton (Space d) ∨ (1/2:ℝ≥0) < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (Space d) with
    | inl q => exact .inl q
    | inr q =>
      right
      change _ < ‖ContinuousLinearMap.id ℝ (Space d)‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      norm_num
  let e := ha.toHomeomorph f hb
  refine ⟨e,rfl,contDiff_iff_contDiffAt.mpr (fun x => ?_)⟩
  let A := fderiv ℝ f (e.symm x)
  have he : A.det ≠ 0 := ne_of_gt (lt_trans (by norm_num) (h _).2.2.1)
  let L := A.toContinuousLinearEquivOfDetNeZero he
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=L) (a:=x) (mem_univ _)
    (da _) ((h _).1.of_le (by norm_num))

section
structure Fit (Ω : Set (Space d)) (ρ : Sc d) (f : Space d → Space d) : Prop where
  sm : SmallD f
  mem : ∀ x, f x ∈ Ω ↔ x ∈ Ω
  lvl : Near Ω (fun x => ρ (f x) = ρ x)

variable {ρ : Sc d} {X n : Grad d} {F : Motion d}

lemma Moves.iff_near (h : Moves Ω ρ X F) (g : Geom Ω ρ n) (x : Space d) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), F z ∈ Ω ↔ z.2 ∈ Ω := by
  have t := (h.cd x).continuousAt.tendsto
  rw [h.fix] at t
  have u := continuous_snd.tendsto ((0:ℝ),x)
  by_cases a : x ∈ Ω
  · have e := g.m.op.mem_nhds a
    exact Eventually.mono (Eventually.and (t e) (u e)) fun y hy => iff_of_true hy.1 hy.2
  by_cases b : x ∈ closure Ω
  · filter_upwards [h.levels x ⟨b,fun i => a (interior_subset i)⟩] with z hz
    rw [g.eq];simp [hz]
  · have e := isClosed_closure.isOpen_compl.mem_nhds b
    exact Eventually.mono (Eventually.and (t e) (u e)) fun y hy =>
      iff_of_false (fun a => hy.1 (subset_closure a)) (fun a => hy.2 (subset_closure a))

lemma Moves.fit (h : Moves Ω ρ X F) (g : Geom Ω ρ n) (hX : Along Ω ρ X) :
    ∀ᶠ t in 𝓝 (0:ℝ), Fit Ω ρ (slice F t) := by
  have hK := g.m.bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  have lv : ∀ᶠ t in 𝓝 (0:ℝ), Near Ω (fun x => ρ (slice F t x) = ρ x) := by
    refine uniform_ev hK ?_
    intro x hx
    filter_upwards [(h.levels x hx).eventually_nhds] with z hz
    exact (continuous_const.prodMk continuous_id |>.tendsto z.2).eventually hz
  let P := fun s x => ContDiffAt ℝ 2 (slice F s) x ∧
    ‖DX F (s,x) - ContinuousLinearMap.id ℝ (Space d)‖ < 1/2 ∧
    1/2 < Jac F (s,x) ∧ Jac F (s,x) < 2 ∧ (F (s,x) ∈ Ω ↔ x ∈ Ω)
  have e : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ tsupport (coord X), P s x := by
    refine uniform_ev (coord_cp hX.2.1) ?_
    intro x _
    have a := ((dx_cd (h.cd x)).continuousAt.sub continuousAt_const).norm
      (f:=DX F - fun _ => ContinuousLinearMap.id ℝ (Space d))
    have j := (jac_cd (h.cd x)).continuousAt
    filter_upwards [(h.cd x).eventually (by norm_num),
      a.eventually (gt_mem_nhds (show ‖DX F (0,x) - ContinuousLinearMap.id ℝ (Space d)‖ < 1/2
        by rw [h.dx0];norm_num)),
      j.eventually (Ioo_mem_nhds (show 1/2 < Jac F (0,x) by rw [h.jac0];norm_num)
        (show Jac F (0,x) < 2 by rw [h.jac0];norm_num)), h.iff_near g x] with z cz bz jz mz
    exact ⟨slice_cd cz,bz,jz.1,jz.2,mz⟩
  filter_upwards [e,lv] with t ht lt
  have a (x) : P t x := by
    by_cases b : x ∈ tsupport (coord X)
    · exact ht x b
    have u : slice F t =ᶠ[𝓝 x] id :=
      Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds b : ∀ᶠ y in 𝓝 x, y ∉ tsupport (coord X))
        (fun y hy => h.supp t y hy)
    have v : DX F (t,x) = ContinuousLinearMap.id ℝ (Space d) := u.fderiv_eq.trans fderiv_id
    have w : Jac F (t,x) = 1 := by unfold Jac;rw [v];exact LinearMap.det_id
    refine ⟨contDiffAt_id.congr_of_eventuallyEq u,?_,?_,?_,by rw [h.supp t x b]⟩
    all_goals simp [v,w] <;> norm_num
  exact ⟨fun x => ⟨(a x).1,(a x).2.1,(a x).2.2.1,(a x).2.2.2.1⟩,
    fun x => (a x).2.2.2.2,lt⟩
end

section
abbrev Endo (d : ℕ) := Space d → Space d
abbrev jac (f : Endo d) (x : Space d) := (fderiv ℝ f x).det
abbrev der1 (f : Endo d) := ContDiff ℝ 1 f

structure Twin (Ω : Set (Space d)) (ρ : Sc d) (e : Space d ≃ₜ Space d) : Prop where
  cd : der1 e
  ci : der1 e.symm
  mem : ∀ x, e x ∈ Ω ↔ x ∈ Ω
  det : ∀ x, 1/2 < jac e x ∧ jac e x < 2
  lvl : Near Ω (fun x => ρ (e x) = ρ x)

variable {ρ : Sc d} {e : Space d ≃ₜ Space d} {f : Endo d}

lemma Fit.bi (h : Fit Ω ρ f) : ∃ e : Space d ≃ₜ Space d, ⇑e = f ∧ Twin Ω ρ e := by
  obtain ⟨e,rfl,c⟩ := small_homeo h.sm
  exact ⟨e,rfl,⟨contDiff_iff_contDiffAt.mpr (fun x => (h.sm x).1.of_le (by norm_num)),
    c,h.mem,fun x => (h.sm x).2.2,h.lvl⟩⟩

lemma Twin.img (h : Twin Ω ρ e) : e '' Ω = Ω := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [h.mem]
  exact e.injective.mem_set_image

lemma Twin.symm (h : Twin Ω ρ e) : Twin Ω ρ e.symm := by
  refine ⟨h.ci,h.cd,fun x => by rw [← h.mem (e.symm x),e.apply_symm_apply],?_,?_⟩
  · intro x
    have a := fderiv_comp x (h.cd.differentiable (by norm_num) (e.symm x))
      (h.ci.differentiable (by norm_num) x)
    have k : ⇑e ∘ ⇑e.symm = id := funext e.apply_symm_apply
    rw [k,fderiv_id] at a
    have b : 1 = jac e (e.symm x) * jac e.symm x := by
      have j := congrArg ContinuousLinearMap.det a
      exact (show (1:ℝ) = (ContinuousLinearMap.id ℝ (Space d)).det from LinearMap.det_id.symm).trans
        (j.trans (LinearMap.det_comp _ _))
    obtain ⟨l,u⟩ := h.det (e.symm x)
    constructor <;> nlinarith
  · intro x hx
    have he : e.symm x ∈ frontier Ω := by
      have t : e '' frontier Ω = frontier Ω := by rw [e.image_frontier,h.img]
      exact e.injective.mem_set_image.mp (by rw [t,e.apply_symm_apply];exact hx)
    filter_upwards [(e.symm.continuous.tendsto x).eventually (h.lvl _ he)] with y hy
    simpa only [e.apply_symm_apply] using hy.symm

lemma Twin.pos (h : Twin Ω ρ e) (x) : 0 < jac e x := lt_trans (by norm_num) (h.det x).1

lemma Twin.change (h : Twin Ω ρ e) (m : Domain Ω) (f : Sc d) :
    (∫ x in Ω, f x) = ∫ x in Ω, jac e x * f (e x) := by
  have a := integral_image_eq_integral_abs_det_fderiv_smul volume m.ms
    (fun x _ => (h.cd.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn f
  simpa only [h.img,smul_eq_mul,abs_of_pos (h.pos _)] using a
end

/-! ## Pullback of weak first derivatives -/

section
variable {ρ f : Sc d} {e : Space d ≃ₜ Space d}

lemma Twin.weight (h : Twin Ω ρ e) (m : Domain Ω) (u : Integrable f (vol Ω)) :
    Integrable (fun x => jac e x * f (e x)) (vol Ω) := by
  have a := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m.ms
    (fun x _ => (h.cd.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn f
  simp only [h.img,smul_eq_mul,abs_of_pos (h.pos _)] at a
  exact a.mp u

lemma Twin.it (h : Twin Ω ρ e) (m : Domain Ω) (u : Integrable f (vol Ω)) :
    Integrable (f ∘ e) (vol Ω) := by
  have a : Continuous (fun x => (jac e x)⁻¹) := (ContinuousLinearMap.continuous_det.comp
    (h.cd.continuous_fderiv one_ne_zero)).inv₀ (fun x => (h.pos x).ne')
  have k := (h.weight m u).bdd_mul a.aestronglyMeasurable (c:=2) (Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.pos x)),inv_le_iff_one_le_mul₀ (h.pos x)]
    linarith [(h.det x).1]))
  simp only [inv_mul_cancel_left₀ (h.pos _).ne'] at k
  exact k

lemma Twin.pull (h : Twin Ω ρ e) (m : Domain Ω) (u : m2 (vol Ω) f) :
    m2 (vol Ω) (f ∘ e) := by
  have := m.fin
  exact (memLp_two_iff_integrable_sq (h.it m (u.integrable (by norm_num))).1).mpr
    (h.it m u.integrable_sq)

lemma Twin.le (h : Twin Ω ρ e) (m : Domain Ω) (u : Integrable f (vol Ω))
    (hp : ∀ x, 0 ≤ f x) : (∫ x in Ω, f (e x)) ≤ 2 * ∫ x in Ω, f x := by
  rw [h.change m f,← integral_const_mul]
  exact integral_mono (h.it m u) ((h.weight m u).const_mul 2)
    (fun x => by change f (e x) ≤ 2 * (jac e x * f (e x));nlinarith [(h.det x).1,hp (e x)])

lemma Twin.est (h : Twin Ω ρ e) (m : Domain Ω) (u : m2 (vol Ω) f) :
    n2 (vol Ω) (f ∘ e) ≤ 2 * n2 (vol Ω) f := by
  have a := h.le m u.integrable_sq (fun _ => sq_nonneg _)
  change (∫ x in Ω, (f ∘ e) x ^ 2) ≤ _ at a
  rw [← n2_eq (h.pull m u),← n2_eq u] at a
  nlinarith [n2_nn (vol Ω) f]

lemma Twin.cvg (h : Twin Ω ρ e) (m : Domain Ω) {F : ℕ → Sc d} (u : Cvg (vol Ω) F f) :
    Cvg (vol Ω) (fun k => F k ∘ e) (f ∘ e) :=
  ⟨h.pull m u.m,fun k => h.pull m (u.seq k),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using u.lim.const_mul 2 : Tendsto (fun k => 2 * n2 (vol Ω) (F k-f)) atTop (𝓝 0))
      (fun _ => n2_nn _ _) (fun k => h.est m ((u.seq k).sub u.m))⟩
end

section
section
variable {E I : Type} [MeasurableSpace E] {μ : Measure E} [Fintype I]
lemma Cvg.sum {G : ℕ → I → E → ℝ} {g : I → E → ℝ}
    (h : ∀ i, Cvg μ (fun n => G n i) (g i)) :
    Cvg μ (fun n x => ∑ i, G n i x) (fun x => ∑ i, g i x) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact Cvg.const MemLp.zero'
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih
end

def pullA (f : Endo d) : Block d :=
  fun i j x => fderiv ℝ f x (basisV i) j
def pvec (f : Endo d) (a : Grad d) : Grad d := fun i => a i ∘ f
def pullD (f : Endo d) (a : Grad d) := ax (pullA f) (pvec f a)

variable {ρ u : Sc d} {a n : Grad d} {e : Space d ≃ₜ Space d}

lemma Twin.pa (h : Twin Ω ρ e) (i j : Fin d) : Continuous (pullA e i j) :=
  (EuclideanSpace.proj j).continuous.comp
    ((h.cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma Twin.pd_sob (h : Twin Ω ρ e) (m : Domain Ω) (v : C1 u) :
    Sob Ω (u ∘ e) (pullD e (J u)) := by
  have a : J (u ∘ e) = pullD e (J u) := by
    funext i x
    unfold J pd coordinateDerivative
    rw [fderiv_comp _ (cd_c1 v _) (h.cd.differentiable (by norm_num) _),
      ContinuousLinearMap.comp_apply,fd_expand]
    rfl
  rw [← a]
  exact sob_c1 m (v.comp h.cd)

lemma Twin.sob (h : Twin Ω ρ e) (hc : IsC31Domain Ω) (v : Sob Ω u a) :
    Sob Ω (u ∘ e) (pullD e a) := by
  have m := Domain.ofC hc
  obtain ⟨F,c,_,l,p⟩ := v.seq hc
  refine sob_limit m (fun k => h.pd_sob m (c1_of_sm (c k))) (h.cvg m l) ?_
  intro i
  exact Cvg.sum (G:=fun k j => pullA e i j * (pd j (F k) ∘ e))
    (g:=fun j => pullA e i j * (a j ∘ e))
    (fun j => (h.cvg m (p j)).mul (m.cb (h.pa i j)).choose_spec)

lemma Twin.dir (h : Twin Ω ρ e) (g : Geom Ω ρ n) (v : m2 (vol Ω) u) (z : Dir Ω ρ u) :
    Dir Ω ρ (u ∘ e) := by
  have b := Tendsto.const_mul (2:ℝ) z
  rw [mul_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall (fun r => layerSize_nn _ _ _ r)) ?_
  filter_upwards [g.collar h.lvl,eventually_mem_nhdsWithin] with r hr rp
  rw [layerSize,layerSize,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.le g.m (g.strip_int v r)
    (indicator_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)
  refine integral_mono_ae (g.strip_int (h.pull g.m v) r) (h.it g.m (g.strip_int v r)) ?_
  filter_upwards [g.m.ae] with x hx
  change strip Ω ρ (u ∘ e) r x ≤ strip Ω ρ u r (e x)
  unfold strip
  by_cases k : x ∈ layer Ω ρ r
  · have a := hr _ hx (k.2.trans (by change 0 < r at rp;linarith))
    have j : e x ∈ layer Ω ρ r := ⟨(h.mem x).mpr hx,show -ρ (e x) ≤ r by rw [a];exact k.2⟩
    rw [indicator_of_mem k,indicator_of_mem j];exact le_rfl
  · rw [indicator_of_notMem k]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
end

section
section
variable {E : Type} [NormedAddCommGroup E] {U : ℝ × Space d → E}

lemma joint_bound (h : Domain Ω)
    (c : ∀ x, ContinuousAt U (0,x)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ closure Ω, ‖U (t,x)‖ ≤ C := by
  have g : Continuous (slice U 0) :=
    continuous_iff_continuousAt.mpr fun x =>
      (c x).comp (f:=fun y => ((0:ℝ),y)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨r,hr⟩ := h.bd.isCompact_closure.exists_bound_of_continuousOn g.continuousOn
  refine ⟨|r|+1,by positivity,uniform_ev h.bd.isCompact_closure ?_⟩
  intro x hx
  have a : ‖U (0,x)‖ < |r| + 1 := ((hr x hx).trans (le_abs_self _)).trans_lt (lt_add_one _)
  exact ((c x).norm.eventually (gt_mem_nhds a)).mono (fun _ k => (show _ < _ from k).le)

variable [NormedSpace ℝ E]

def rate (U : ℝ × Space d → E) (z : ℝ × Space d) : E :=
  (fderiv ℝ U z) (1,0)

lemma rate_c {z : ℝ × Space d} (h : ContDiffAt ℝ 1 U z) :
    ContinuousAt (rate U) z :=
  ((h.fderiv_right (m:=0) (by norm_num)).continuousAt).clm_apply continuousAt_const

lemma rate_d {s : ℝ} {x : Space d} (h : ContDiffAt ℝ 1 U (s,x)) :
    HasDerivAt (fun t => U (t,x)) (rate U (s,x)) s :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,x)) s
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

lemma small_segment {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∀ᶠ s in zplus, ∀ t ∈ Icc 0 s, P t := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with s hs t ht
  exact he (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hs)

lemma seg_est {f g : ℝ → E} {s C : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Icc 0 s, HasDerivAt f (g t) t ∧ ‖g t‖ ≤ C) :
    ‖f s - f 0‖ ≤ C*s := by
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (h t ht).1.hasDerivWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2) s (right_mem_Icc.mpr hs)
end

lemma small_bdd (h : Domain Ω) {U : ℝ × Space d → ℝ}
    (c : ∀ x, ContDiffAt ℝ 1 U (0,x)) (e : ∀ x, U (0,x) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in zplus, Bdd (vol Ω) (slice U s) (C*s) := by
  obtain ⟨C,hC,b⟩ := joint_bound h (fun x => rate_c (c x))
  have cc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ closure Ω, ContDiffAt ℝ 1 U (t,x) :=
    uniform_ev h.bd.isCompact_closure (fun x _ => (c x).eventually (by norm_num))
  refine ⟨C,hC,?_⟩
  filter_upwards [small_segment (cc.and b),eventually_mem_nhdsWithin] with s hs sp
  change 0 < s at sp
  have cs : ContinuousOn (slice U s) Ω := fun x hx =>
    (((hs s (right_mem_Icc.mpr sp.le)).1 x (subset_closure hx)).continuousAt.comp
      (f:=fun y => (s,y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine ⟨mul_nonneg hC sp.le,cs.aestronglyMeasurable h.ms,?_⟩
  filter_upwards [h.ae] with x hx
  have y := subset_closure hx
  simpa only [e,sub_zero,Real.norm_eq_abs,slice] using
    seg_est (f:=fun t => U (t,x)) (g:=fun t => rate U (t,x)) sp.le
      (fun t ht => ⟨rate_d ((hs t ht).1 _ y),(hs t ht).2 _ y⟩)
end

section
def cost (Ω : Set (Space d)) (v : Grad d) := ∑ i, n2 (vol Ω) (v i)

lemma cost_nn (Ω : Set (Space d)) (v : Grad d) : 0 ≤ cost Ω v :=
  Finset.sum_nonneg fun _ _ => n2_nn _ _

lemma n2_cost (Ω : Set (Space d)) (v : Grad d) (i : Fin d) :
    n2 (vol Ω) (v i) ≤ cost Ω v :=
  Finset.single_le_sum (f:=fun i => n2 (vol Ω) (v i)) (fun _ _ => n2_nn _ _) (Finset.mem_univ _)

variable {a b v : Grad d} {C : ℝ} {e : Space d ≃ₜ Space d} {ρ : Sc d}

lemma dot2_le {u g : Sc d} (h : m2 (vol Ω) u) (k : m2 (vol Ω) g) :
    |dot2 Ω u g| ≤ n2 (vol Ω) u * n2 (vol Ω) g := n2_mul h k

lemma dot2_norm {f : Sc d} (hf : m2 (vol Ω) f) :
    dot2 Ω f f = n2 (vol Ω) f ^ 2 := by simp only [dot2,n2_eq hf,sq]

lemma cost_sq (h : Mv Ω v) :
    cost Ω v ^ 2 ≤ (d:ℝ) * vdot Ω v v := by
  simp only [vdot,cost,dot2_norm (h _)]
  simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => n2 (vol Ω) (v i))

lemma dotv_m (bnd : ∀ i, Bdd (vol Ω) (b i) C) (m : Mv Ω v) :
    m2 (vol Ω) (dotv b v) := memLp_finsetSum _ (fun i _ => (bnd i).mul (m i))

lemma dotv_le (bnd : ∀ i, Bdd (vol Ω) (b i) C) (m : Mv Ω v) :
    n2 (vol Ω) (dotv b v) ≤ C * cost Ω v := by
  refine (n2_sum (a:=fun i => b i * v i) (fun i => (bnd i).mul (m i))).trans ?_
  rw [cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (bnd i).est (m i))

lemma vdot_le (hv : Mv Ω v) {r : ℝ} (hr : ∀ i, n2 (vol Ω) (b i) ≤ r) (hb : Mv Ω b) :
    |vdot Ω b v| ≤ r * cost Ω v := by
  rw [cost,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (dot2_le (hb i) (hv i)).trans (mul_le_mul_of_nonneg_right (hr i) (n2_nn _ _)))

lemma Twin.mv (h : Twin Ω ρ e) (m : Domain Ω) (hv : Mv Ω v) :
    Mv Ω (pvec e v) := fun i => h.pull m (hv i)

lemma Twin.cost (h : Twin Ω ρ e) (m : Domain Ω) (hv : Mv Ω v) :
    cost Ω (pvec e v) ≤ 2 * cost Ω v := by
  rw [Bingham.cost,Bingham.cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h.est m (hv i))
end

section
def speed (F : Motion d) (t : ℝ) : Grad d :=
  fun i x => rate F (t,x) i

structure Track (Ω : Set (Space d)) (ρ : Sc d) (F : Motion d) (C t : ℝ) : Prop where
  fit : Fit Ω ρ (slice F t)
  cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F (t,x)
  bd : ∀ x ∈ closure Ω, ‖rate F (t,x)‖ ≤ C

variable {ρ f g : Sc d} {a n X : Grad d} {F : Motion d} {s C : ℝ}

lemma Moves.track (h : Moves Ω ρ X F) (m : Geom Ω ρ n) (hx : Along Ω ρ X) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), Track Ω ρ F C t := by
  have c (x) : ContDiffAt ℝ 1 F (0,x) := (h.cd x).of_le (by norm_num)
  obtain ⟨C,hC,b⟩ := joint_bound m.m (fun x => rate_c (c x))
  have cc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F (t,x) :=
    uniform_ev m.m.bd.isCompact_closure (fun x _ => (c x).eventually (by norm_num))
  refine ⟨C,hC,?_⟩
  filter_upwards [h.fit m hx,cc,b] with t ht ct bt
  exact ⟨ht,ct,bt⟩

lemma Moves.speed0 (h : Moves Ω ρ X F) : speed F 0 = X := by
  funext i x
  have e := (rate_d ((h.cd x).of_le (by norm_num))).unique (h.vel x)
  simp [speed,e,coord_apply]

lemma Track.b (t : Track Ω ρ F C s) (h : Domain Ω) (c : 0 ≤ C) (i) :
    Bdd (vol Ω) (speed F s i) C := by
  have a : ContinuousOn (speed F s i) Ω := fun x hx =>
    ((EuclideanSpace.proj i).continuous.continuousAt.comp
      ((rate_c (t.cd x (subset_closure hx))).comp (f:=fun y => (s,y))
        (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  exact ⟨c,a.aestronglyMeasurable h.ms,h.ae.mono fun x hx =>
    (PiLp.norm_apply_le (rate F (s,x)) i).trans (t.bd _ (subset_closure hx))⟩

def speedDot (F : Motion d) (a : Grad d) (t : ℝ) :=
  dotv (speed F t) (pvec (slice F t) a)

lemma Fit.pull (p : Fit Ω ρ (slice F s)) (h : Domain Ω) (u : m2 (vol Ω) f) :
    m2 (vol Ω) (f ∘ slice F s) := by
  obtain ⟨e,he,b⟩ := p.bi
  rw [← he]
  exact b.pull h u

lemma Track.sp (t : Track Ω ρ F C s) (h : Domain Ω) (c : 0 ≤ C) (ha : Mv Ω a) :
    m2 (vol Ω) (speedDot F a s) ∧ n2 (vol Ω) (speedDot F a s) ≤ C * (2 * cost Ω a) := by
  obtain ⟨e,he,b⟩ := t.fit.bi
  unfold speedDot
  rw [← he]
  have m := b.mv h ha
  exact ⟨dotv_m (t.b h c) m,(dotv_le (t.b h c) m).trans
    (mul_le_mul_of_nonneg_left (b.cost h ha) c)⟩

lemma speed_deriv (u : C1 f) {x : Space d} (c : ContDiffAt ℝ 1 F (s,x)) :
    HasDerivAt (fun t => f (F (t,x))) (speedDot F (J f) s x) s := by
  have e := (cd_c1 u _).hasFDerivAt.comp_hasDerivAt (f:=fun t => F (t,x)) s (rate_d c)
  rw [fd_expand] at e
  exact e
end

section
variable {ρ f g : Sc d} {a n X : Grad d} {F : Motion d} {s C : ℝ} {S : Set ℝ}

def movingPair (Ω : Set (Space d)) (F : Motion d) (f g : Sc d) (s : ℝ) :=
  dot2 Ω (f ∘ slice F s) g
def movingRate (Ω : Set (Space d)) (F : Motion d) (a : Grad d) (g : Sc d) (s : ℝ) :=
  dot2 Ω (speedDot F a s) g

lemma moving_cd (m : Domain Ω) (c : 0 ≤ C) (ts : ∀ t ∈ S, Track Ω ρ F C t)
    (hs : S ∈ 𝓝 s) (u : C1 f) (v : m2 (vol Ω) g) :
    HasDerivAt (movingPair Ω F f g) (movingRate Ω F (J f) g s) s := by
  have h := ts s (mem_of_mem_nhds hs)
  have hf := sob_c1 m u
  have := m.fin
  obtain ⟨r,hr⟩ := m.bd.isCompact_closure.exists_bound_of_continuousOn
      (u.continuous_fderiv one_ne_zero).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=vol Ω)
    (F:=fun t x => f (F (t,x)) * g x) (F':=fun t x => speedDot F (J f) t x * g x)
    hs ?_ ((h.fit.pull m hf.m).integrable_mul v)
    (((h.sp m c hf.dm).1.integrable_mul v).1) ?_
    ((v.norm.integrable (by norm_num)).const_mul (r*C)) ?_).2
  · filter_upwards [hs] with t ht
    exact (((ts t ht).fit.pull m hf.m).integrable_mul v).1
  · filter_upwards [m.ae] with x hx t ht
    have b := ts t ht
    have l := b.bd x (subset_closure hx)
    have k := hr _ (subset_closure ((b.fit.mem x).mpr hx))
    have y := ((cd_c1 u _).hasFDerivAt.comp_hasDerivAt (f:=fun w => F (w,x)) t
      (rate_d (b.cd _ (subset_closure hx)))).unique (speed_deriv u (b.cd _ (subset_closure hx)))
    rw [norm_mul,← y]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul k l (norm_nonneg _) ((norm_nonneg _).trans k)))
      (norm_nonneg _)
  · filter_upwards [m.ae] with x hx t ht
    exact (speed_deriv u ((ts t ht).cd _ (subset_closure hx))).mul_const (g x)

lemma moving_le (m : Domain Ω) (c : 0 ≤ C) (t : Track Ω ρ F C s)
    (ha : Mv Ω a) (v : m2 (vol Ω) g) :
    |movingRate Ω F a g s| ≤ C * (2 * cost Ω a) * n2 (vol Ω) g :=
  (dot2_le (t.sp m c ha).1 v).trans
    (mul_le_mul_of_nonneg_right (t.sp m c ha).2 (n2_nn _ _))

lemma speed_sub (F : Motion d) (a b : Grad d) (s : ℝ) :
    speedDot F (a-b) s = speedDot F a s - speedDot F b s := by
  funext x
  simp [speedDot,dotv,pvec,mul_sub,Finset.sum_sub_distrib]
end

section
variable {ρ f g : Sc d} {a n X : Grad d} {F : Motion d} {s C : ℝ} {S : Set ℝ}

lemma moving_hd (hc : IsC31Domain Ω) (c : 0 ≤ C) (ts : ∀ t ∈ S, Track Ω ρ F C t)
    (hs : IsOpen S) (st : s ∈ S) (u : Sob Ω f a) (v : m2 (vol Ω) g) :
    HasDerivAt (movingPair Ω F f g) (movingRate Ω F a g s) s := by
  have m := Domain.ofC hc
  obtain ⟨U,hU,_,l,dl⟩ := u.seq hc
  refine hasDerivAt_of_tendstoUniformlyOn (l:=atTop)
    (f:=fun k => movingPair Ω F (U k) g)
    (f':=fun k => movingRate Ω F (J (U k)) g)
    (g':=movingRate Ω F a g) hs ?_
    (Eventually.of_forall (fun k t ht => moving_cd m c ts (hs.mem_nhds ht)
      (c1_of_sm (hU k)) v)) ?_ st
  · have y : Tendsto (fun k => cost Ω (J (U k)-a)) atTop (𝓝 0) := by
      simpa only [cost,Pi.sub_apply,J,Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => (dl i).lim)
    have q := ((y.const_mul 2).const_mul C).mul_const (n2 (vol Ω) g)
    simp only [mul_zero,zero_mul] at q
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [q.eventually (gt_mem_nhds hε)] with k hk t ht
    have b := ts t ht
    have z := (sob_c1 m (c1_of_sm (hU k))).dm
    rw [dist_comm,Real.dist_eq,movingRate,movingRate,← dot2_sub (b.sp m c z).1
      (b.sp m c u.dm).1 v,← speed_sub]
    exact lt_of_le_of_lt (moving_le m c b (a:=J (U k)-a) (fun i => (z i).sub (u.dm i)) v) hk
  · intro t ht
    obtain ⟨e,he,b⟩ := (ts t ht).fit.bi
    unfold movingPair
    rw [← he]
    exact (b.cvg m l).pair (Cvg.const v)

lemma Moves.d0 (h : Moves Ω ρ X F) (m : Geom Ω ρ n) (hx : Along Ω ρ X)
    (u : Sob Ω f a) (v : m2 (vol Ω) g) :
    HasDerivAt (movingPair Ω F f g) (dot2 Ω (dotv X a) g) 0 := by
  obtain ⟨C,c,ts⟩ := h.track m hx
  obtain ⟨S,hS,op,st⟩ := mem_nhds_iff.mp ts
  have k := moving_hd m.domain c (fun _ ht => hS ht) op st u v
  rw [movingRate,speedDot,h.speed0,h.slice0] at k
  exact k

def Transport (Ω : Set (Space d)) (f : Endo d) (r : ℝ) :=
  ∀ u a, Sob Ω u a → n2 (vol Ω) (u ∘ f - u) ≤ r * cost Ω a

lemma Moves.transport (h : Moves Ω ρ X F) (m : Geom Ω ρ n) (hx : Along Ω ρ X) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ s in zplus, Transport Ω (slice F s) (M*s) := by
  obtain ⟨C,c,ts⟩ := h.track m hx
  obtain ⟨S,hS,op,st⟩ := mem_nhds_iff.mp ts
  have a : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ S := op.mem_nhds st
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [small_segment a,eventually_mem_nhdsWithin] with s hs sp f b u
  change 0 < s at sp
  have p := (hS (hs s (right_mem_Icc.mpr sp.le))).fit.pull m.m u.m
  refine n2_bound (p.sub u.m) ?_ (mul_nonneg (by positivity) (cost_nn _ _))
  intro g hg
  have e := seg_est (f:=movingPair Ω F f g) (g:=movingRate Ω F b g) sp.le (fun t ht =>
    ⟨moving_hd m.domain c (fun _ k => hS k) op (hs t ht) u hg,by
      rw [Real.norm_eq_abs];exact moving_le m.m c (hS (hs t ht)) u.dm hg⟩)
  rw [movingPair,movingPair,h.slice0,Function.comp_id,Real.norm_eq_abs,← dot2_sub p u.m hg] at e
  exact e.trans_eq (by ring)
end

section
variable {ρ f g : Sc d} {a b n : Grad d} {e : Space d ≃ₜ Space d}

lemma Dir.sub (h : Geom Ω ρ n) (z : Dir Ω ρ f) (y : Dir Ω ρ g)
    (u : Sob Ω f a) (w : Sob Ω g b) : Dir Ω ρ (f-g) := by
  have k := (u.sub w).m
  have c := (z.pair h u.m k).sub (y.pair h w.m k)
  rw [sub_zero] at c
  apply NullTr.dir _ h (u.sub w)
  refine c.congr fun r => ?_
  unfold surf
  simp only [Pi.mul_apply]
  rw [← integral_sub (surf_wt_int h (int_mul2 u.m k) r) (surf_wt_int h (int_mul2 w.m k) r)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring

lemma Twin.chain (p : Twin Ω ρ e) (x z : Space d) :
    fderiv ℝ e.symm (e x) (fderiv ℝ e x z) = z := by
  have a := fderiv_comp x (p.ci.differentiable (by norm_num) (e x))
    (p.cd.differentiable (by norm_num) x)
  rw [show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply,fderiv_id] at a
  exact congrArg (fun L : Space d →L[ℝ] Space d => L z) a.symm

lemma Twin.round (p : Twin Ω ρ e) (b : Grad d) :
    pullD e (pullD e.symm b) = b := by
  funext i x
  have y (k : Fin d) : ∑ j, pullA e i j x * pullA e.symm j k (e x) =
      (if k=i then 1 else 0) := by
    have u := p.chain x (basisV i)
    rw [fd_expand] at u
    simpa [pullA,basisV,Pi.single_apply,eq_comm] using
      congrArg (fun z : Space d => z k) u
  simp only [pullD,ax,pvec,Function.comp_apply,e.symm_apply_apply,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,y]

lemma Twin.inverse_cost (p : Twin Ω ρ e) (sm : SmallD e) (m : Domain Ω) (hb : Mv Ω b) :
    Bingham.cost Ω (pullD e.symm b) ≤ d * (2 * (2 * Bingham.cost Ω b)) := by
  have a (x z : Space d) : ‖fderiv ℝ e.symm x z‖ ≤ 2 * ‖z‖ := by
    let v := fderiv ℝ e.symm x z
    have u := ((fderiv ℝ e (e.symm x) - ContinuousLinearMap.id ℝ (Space d)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (sm (e.symm x)).2.1.le (norm_nonneg _))
    rw [sub_apply,ContinuousLinearMap.id_apply,show fderiv ℝ e (e.symm x) v = z
      from p.symm.chain x z] at u
    change ‖v‖ ≤ _
    linarith [norm_sub_norm_le z v,norm_sub_norm_le v z,norm_sub_rev z v]
  have bnd (i j) : Bdd (vol Ω) (pullA e.symm i j) 2 := by
    refine ⟨two_pos.le,(p.symm.pa i j).aestronglyMeasurable,Eventually.of_forall fun x => ?_⟩
    exact ((PiLp.norm_apply_le _ j).trans (a x (basisV i))).trans (by
      simp [basisV])
  have q := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin d) _ =>
    (dotv_le (bnd i) (p.symm.mv m hb)).trans
      (mul_le_mul_of_nonneg_left (p.symm.cost m hb) two_pos.le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  exact q
end

/-! ## The global tangential estimate and the strong resolvent -/

def adj (G : Block d) : Block d := fun i j => G j i
def leftA (f : Endo d) (G : Block d) (j : Fin d) :=
  ax (adj (pullA f)) (ax G (adj (pullA f) j))

def errA (f : Endo d) (G : Block d) : Block d :=
  fun i j => leftA f G j i - jac f * (G i j ∘ f)

def errB (f : Endo d) : Block d :=
  fun i j x => pullA f j i x - if i=j then jac f x else 0

def diffOp (f : Endo d) (v b : Grad d) :=
  ax (adj (pullA f)) v - times (pvec f b) (jac f)

lemma diffOp_b (f : Endo d) (b : Grad d) :
    diffOp f b b = ax (errB f) b + times (b - pvec f b) (jac f) := by
  funext i x
  simp [errB,diffOp,ax,times,adj,sub_mul,ite_mul,Finset.sum_sub_distrib]
  ring

lemma ax_combine (A G : Block d) (v : Grad d) (i) (x) :
    ax A (ax G v) i x = ∑ j, ax A (adj G j) i x * v j x := by
  simp only [ax,adj,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

lemma diffOp_a (f : Endo d) (G : Block d) (a : Grad d) :
    diffOp f (ax G (pullD f a)) (ax G a) = ax (errA f G) (pvec f a) := by
  let H : Block d := fun i j => ax G (adj (pullA f) j) i
  have e : ax G (pullD f a) = ax H (pvec f a) := by
    funext i x
    exact ax_combine _ _ _ _ _
  rw [e]
  funext i x
  rw [diffOp,Pi.sub_apply,Pi.sub_apply,ax_combine (adj (pullA f)) H]
  simp only [times,Pi.sub_apply,Pi.mul_apply,
    errA,leftA,H,adj,ax,pvec,Function.comp_apply,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dotv_ax (A : Block d) (a b : Grad d) (x) :
    dotv a (ax A b) x = dotv (ax (adj A) a) b x := by
  simp only [ax,adj,dotv,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section
variable {ρ : Sc d} {v w a b c : Grad d} {e : Space d ≃ₜ Space d}

lemma dotv_scaled (u v : Grad d) (r : Sc d) (x) :
    dotv (times u r) v x = r x * dotv u v x := by
  simp only [times,dotv,Pi.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Twin.defect (h : Twin Ω ρ e) (m : Domain Ω) (hv : Mv Ω v) (hb : Mv Ω b) (hc : Mv Ω c)
    (hw : Mv Ω (pullD e c)) (hr : Mv Ω (diffOp e v b)) :
    vdot Ω v (pullD e c) - vdot Ω b c =
      vdot Ω (diffOp e v b) (pvec e c) := by
  have y (x) : dotv v (pullD e c) x - jac e x * dotv b c (e x) =
      dotv (diffOp e v b) (pvec e c) x := by
    rw [diffOp,dotv_sub,dotv_scaled,pullD,dotv_ax];rfl
  rw [vdot_eq hv hw,vdot_eq hb hc,vdot_eq hr (h.mv m hc)]
  change (∫ x, dotv v (pullD e c) x ∂vol Ω) - (∫ x in Ω, dotv b c x) = _
  rw [h.change m (dotv b c),← integral_sub (dotv_int hv hw) (h.weight m (dotv_int hb hc))]
  exact integral_congr_ae (Eventually.of_forall y)

lemma bdd_jac (h : Twin Ω ρ e) : Bdd (vol Ω) (jac e) 2 := by
  exact ⟨two_pos.le,(ContinuousLinearMap.continuous_det.comp
      (h.cd.continuous_fderiv one_ne_zero)).aestronglyMeasurable,
    Eventually.of_forall fun x => by rw [abs_of_pos (h.pos x)];exact (h.det x).2.le⟩

abbrev Box (Ω : Set (Space d)) (G : Block d) (C : ℝ) :=
  ∀ i j, Bdd (vol Ω) (G i j) C

lemma errA_est {G : Block d} {C : ℝ} (h : Twin Ω ρ e) (m : Domain Ω)
    (r : Box Ω (errA e G) C) (hc : 0 ≤ C)
    (u : Mv Ω a) (w : Mv Ω c) (g : Cmat G)
    (uu : Mv Ω (pullD e a)) (ww : Mv Ω (pullD e c)) :
    |vdot Ω (ax G (pullD e a)) (pullD e c) - vdot Ω (ax G a) c| ≤
      C * (2 * cost Ω a) * (2 * cost Ω c) := by
  have y := h.mv m u
  have z := h.mv m w
  have k : Mv Ω (diffOp e (ax G (pullD e a)) (ax G a)) := by
    rw [diffOp_a];exact fun i => dotv_m (r i) y
  rw [h.defect m (ax_m m g uu) (ax_m m g u) w ww k]
  rw [diffOp_a] at k ⊢
  exact (vdot_le z (fun i => (dotv_le (r i) y).trans
    (mul_le_mul_of_nonneg_left (h.cost m u) hc)) k).trans
    (mul_le_mul_of_nonneg_left (h.cost m w)
      (mul_nonneg hc (mul_nonneg two_pos.le (cost_nn _ _))))
end

lemma n2_rev {E : Type} [MeasurableSpace E] (μ : Measure E) (f g : E → ℝ) :
    n2 μ (f-g) = n2 μ (g-f) := by
  rw [← neg_sub g f];exact lpNorm_neg _ _ _

lemma errB_est {ρ : Sc d} {b c : Grad d} {e : Space d ≃ₜ Space d}
    {C r K : ℝ} (h : Twin Ω ρ e) (m : Domain Ω)
    (bnd : Box Ω (errB e) C) (hc : 0 ≤ C) (trn : Transport Ω e r) (hr : 0 ≤ r)
    {B : Block d} (u : Sv Ω b B) (hb : ∀ i, cost Ω (B i) ≤ K) (hk : 0 ≤ K)
    (w : Mv Ω c) (ww : Mv Ω (pullD e c)) :
    |vdot Ω b (pullD e c) - vdot Ω b c| ≤ (C * cost Ω b + 2 * (r*K)) * (2 * cost Ω c) := by
  have y := h.mv m u.mv
  have z := h.mv m w
  have ma (i) : m2 (vol Ω) (ax (errB e) b i) := dotv_m (bnd i) u.mv
  have mb (i) := (u.mv i).sub (y i)
  have k : Mv Ω (diffOp e b b) := by
    rw [diffOp_b]
    exact fun i => (ma i).add ((bdd_jac h).mul (mb i) |>.ae_eq
      (Eventually.of_forall fun x => mul_comm _ _))
  rw [h.defect m u.mv u.mv w ww k]
  refine (vdot_le z (r:=C*cost Ω b + 2*(r*K)) ?_ k).trans
    (mul_le_mul_of_nonneg_left (h.cost m w)
      (add_nonneg (mul_nonneg hc (cost_nn _ _)) (by positivity)))
  intro i
  rw [diffOp_b,Pi.add_apply,times,mul_comm ((b - pvec e b) i)]
  refine (n2_add (ma i) _).trans (add_le_add (dotv_le (bnd i) u.mv)
    (((bdd_jac h).est (mb i)).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)))
  rw [n2_rev]
  exact (trn _ _ (u i)).trans (mul_le_mul_of_nonneg_left (hb i) hr)

section
lemma small_box (h : Domain Ω) (U : ℝ → Block d)
    (c : ∀ i j x, ContDiffAt ℝ 1 (fun z : ℝ × Space d => U z.1 i j z.2) (0,x))
    (e : ∀ i j x, U 0 i j x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in zplus, Box Ω (U s) (C*s) := by
  choose M _ hM using fun i j => small_bdd h (U:=fun z => U z.1 i j z.2) (c i j) (e i j)
  obtain ⟨C,hC,hb⟩ := finite_bound (fun p : Fin d × Fin d => M p.1 p.2)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hM i)),
    eventually_mem_nhdsWithin] with s hs sp i j
  exact (hs i j).of_le (mul_le_mul_of_nonneg_right (hb (i,j)) (show 0 < s from sp).le)

variable {ρ : Sc d} {F : Motion d} {X : Grad d} {G : Block d}

lemma Moves.p0 (h : Moves Ω ρ X F) (i j : Fin d) (x : Space d) :
    pullA (slice F 0) i j x = if i=j then 1 else 0 := by
  simp [pullA,h.slice0,fderiv_id,basisV,eq_comm]

lemma Moves.pc (h : Moves Ω ρ X F) (x : Space d) (i j : Fin d) :
    ContDiffAt ℝ 1 (fun z : ℝ × Space d => pullA (slice F z.1) i j z.2) (0,x) :=
  (EuclideanSpace.proj j : Space d →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (f:=fun z => DX F z (basisV i)) _ ((dx_cd (h.cd x)).clm_apply contDiffAt_const)

lemma Moves.errB_bound (h : Moves Ω ρ X F) (m : Domain Ω) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in zplus, Box Ω (errB (slice F s)) (C*s) := by
  refine small_box m (fun s => errB (slice F s)) ?_ ?_
  · intro i j x
    refine (h.pc x j i).sub ?_
    by_cases a : i=j
    · simp only [if_pos a];exact jac_cd (h.cd _)
    · simp only [if_neg a];exact contDiffAt_const
  · intro i j x
    have a : jac (slice F 0) x = 1 := h.jac0 x
    simp [errB,h.p0,eq_comm,a]

lemma Moves.errA_bound (h : Moves Ω ρ X F) (m : Domain Ω) (g : Cmat G) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in zplus, Box Ω (errA (slice F s) G) (C*s) := by
  refine small_box m (fun s => errA (slice F s) G) ?_ ?_
  · intro i j x
    refine ContDiffAt.sub ?_ ((jac_cd (h.cd x)).mul
      ((g i j).contDiffAt.comp (f:=F) _ ((h.cd x).of_le (by norm_num))))
    exact ContDiffAt.sum (s:=Finset.univ) fun k _ => (h.pc x k i).mul
      (ContDiffAt.sum (s:=Finset.univ) fun l _ => ((g k l).contDiffAt.comp (f:=Prod.snd) _ contDiffAt_snd).mul
        (h.pc x l j))
  · intro i j x
    have a : jac (slice F 0) x = 1 := h.jac0 x
    have p : slice F 0 x = x := h.fix x
    simp [errA,leftA,ax,adj,h.p0,a,p,ite_mul,mul_ite]
end

section
variable {ρ u φ g : Sc d} {a b c n : Grad d} {G B : Block d}
  {D : Prop} {e : Space d ≃ₜ Space d} {C R M K s : ℝ}

def residualC (Ω : Set (Space d)) (g : Sc d) (a b : Grad d) (C R M K : ℝ) :=
  4*C*cost Ω a + 2*(R * cost Ω b + 2*M*K) + n2 (vol Ω) g * M

lemma residual_bound (h : Geom Ω ρ n) (hg : Cmat G)
    (q : SEquation Ω ρ G D u a g b)
    (p : Twin Ω ρ e) (sp : 0 < s)
    (ra : Box Ω (errA e G) (C*s)) (ca : 0 ≤ C)
    (rb : Box Ω (errB e) (R*s)) (cb : 0 ≤ R)
    (tm : Transport Ω e (M*s)) (cm : 0 ≤ M)
    (vb : Sv Ω b B) (bd : ∀ i, cost Ω (B i) ≤ K) (ck : 0 ≤ K)
    (v : Sob Ω φ c) (vd : Side Ω ρ D φ) :
    |vdot Ω (ax G (pullD e a)) (pullD e c) -
      (dot2 Ω g (φ ∘ e) + vdot Ω b (pullD e c))| ≤
      residualC Ω g a b C R M K * s * cost Ω c := by
  have f := q.2.2.1
  have a1 := errA_est p h.m ra (by positivity) q.1.dm v.dm hg
    (p.sob h.domain q.1).dm (p.sob h.domain v).dm
  have b1 := errB_est p h.m rb (by positivity) tm (by positivity) vb bd ck v.dm
    (p.sob h.domain v).dm
  have g1 := (dot2_le f ((p.pull h.m v.m).sub v.m)).trans
    (mul_le_mul_of_nonneg_left (tm _ _ v) (n2_nn _ _))
  rw [dot2_flip,dot2_sub (p.pull h.m v.m) v.m f,dot2_flip _ g,dot2_flip φ g] at g1
  have eq := q.2.2.2.2 _ _ v vd
  rw [abs_le] at a1 b1 g1 ⊢
  unfold residualC
  constructor <;> linarith only [eq,a1,b1,g1]

lemma ax_diff (G : Block d) (a b : Grad d) : ax G (a-b) = ax G a - ax G b := by
  funext i x;simp [ax,mul_sub,Finset.sum_sub_distrib]

lemma diff_bound {A c : Grad d} (h : Geom Ω ρ n) (hg : Cmat G) (hp : PD Ω G)
    (q : SEquation Ω ρ G D u a g b) (w : Sob Ω φ (A-a)) (wd : Side Ω ρ D φ)
    (ha : Mv Ω A) {r : ℝ} (hr : 0 ≤ r)
    (hc : cost Ω c ≤ d * (2 * (2 * cost Ω (A-a))))
    (he : |vdot Ω (ax G A) (A-a) - (dot2 Ω g φ + vdot Ω b (A-a))| ≤ r * cost Ω c) :
    cost Ω (A-a) ≤ 4*(d:ℝ)^2 * r := by
  have e := pd_ax h.m hg hp w.dm
  rw [ax_diff,vdot_sub (ax_m h.m hg ha) (ax_m h.m hg q.1.dm) w.dm,
    q.2.2.2.2 _ _ w wd] at e
  have l := (cost_sq w.dm).trans (mul_le_mul_of_nonneg_left
    ((e.trans (le_abs_self _)).trans (he.trans (mul_le_mul_of_nonneg_left hc hr)))
      (Nat.cast_nonneg d))
  by_cases p : cost Ω (A-a) ≤ 0
  · exact p.trans (by positivity)
  · exact le_of_mul_le_mul_right (by linarith only [l]) (lt_of_not_ge p)
end

section
variable {ρ u g : Sc d} {a b n X : Grad d} {G : Block d} {D : Prop} {F : Motion d}

lemma tangent_estimate (h : Geom Ω ρ n) (hg : Cmat G) (hp : PD Ω G)
    (q : SEquation Ω ρ G D u a g b) (hx : Along Ω ρ X) (p : Moves Ω ρ X F) :
    ∃ L, 0 ≤ L ∧ ∀ᶠ s in zplus, cost Ω (pullD (slice F s) a - a) ≤ L*s := by
  have vb := q.2.2.2.1
  let B : Block d := fun i => (vb i).choose
  have hb : Sv Ω b B := fun i => (vb i).choose_spec
  obtain ⟨K,ck,bd⟩ := finite_bound fun i => cost Ω (B i)
  obtain ⟨C,ca,ea⟩ := p.errA_bound h.m hg
  obtain ⟨R,cb,eb⟩ := p.errB_bound h.m
  obtain ⟨M,cm,em⟩ := p.transport h hx
  have cr : 0 ≤ residualC Ω g a b C R M K := by
    have := n2_nn (vol Ω) g
    have := cost_nn Ω a
    have := cost_nn Ω b
    unfold residualC;positivity
  refine ⟨4*(d:ℝ)^2 * residualC Ω g a b C R M K,by positivity,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (p.fit h hx),
    eventually_mem_nhdsWithin,ea,eb,em] with s hs sp ra rb tm
  change 0 < s at sp
  obtain ⟨e,eq,t⟩ := hs.bi
  rw [← eq] at hs ra rb tm ⊢
  have pu := t.sob h.domain q.1
  have w := pu.sub q.1
  have wd : Side Ω ρ D (u ∘ e - u) := fun j =>
    Dir.sub h (t.dir h q.1.m (q.2.1 j)) (q.2.1 j) pu q.1
  have v := t.symm.sob h.domain w
  have vd : Side Ω ρ D ((u ∘ e - u) ∘ e.symm) := fun j => t.symm.dir h w.m (wd j)
  have a1 := residual_bound h hg q t sp ra ca rb cb tm cm hb bd ck v vd
  rw [t.round,show ((u ∘ e - u) ∘ e.symm) ∘ e = u ∘ e - u from
    funext (fun x => by simp)] at a1
  rw [mul_assoc]
  exact diff_bound h hg hp q w wd pu.dm (mul_nonneg cr sp.le)
    (t.inverse_cost hs.sm h.m w.dm) a1
end

lemma along_estimate {ρ : Sc d} {n : Grad d} {G : Block d}
    (h : Geom Ω ρ n) (hg : Cmat G) (hp : PD Ω G) : AlongEstimate Ω ρ G := by
  intro D u a g b q X hx
  obtain ⟨F,p⟩ := make_path h hx
  obtain ⟨L,hl,he⟩ := tangent_estimate h hg hp q hx p
  have hv := cm_ve h.m (fun i => (hx.1 i).continuous) q.1.dm
  suffices ∀ i, ∃ w, m2 (vol Ω) w ∧ IsWeakPartial Ω i (dotv X a) w by
    choose W wm wd using this
    exact ⟨W,hv,wm,wd⟩
  intro i
  refine derivative_of_bound h.m.op hv i hl (fun φ => ?_)
  have w := test_mem φ
  have dφ := test_mem (diffT h.m.op i φ)
  have e := ((p.d0 h hx q.1 dφ).tendsto_slope_zero.mono_left
    (nhdsGT_le_nhdsNE (0:ℝ))).norm
  rw [pair_mem]
  apply le_of_tendsto e
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds (p.fit h hx),
    eventually_mem_nhdsWithin] with s hs ft sp
  change 0 < s at sp
  obtain ⟨l,el,k⟩ := ft.bi
  simp only [zero_add,movingPair,p.slice0,Function.comp_id,← el] at hs ⊢
  have t := k.sob h.domain q.1
  have j := t.sub q.1
  rw [← dot2_sub t.m q.1.m dφ,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (inv_pos.mpr sp)]
  have ww : dot2 Ω (u ∘ l - u) (diffT h.m.op i φ) =
      -dot2 Ω ((pullD l a-a) i) φ := by
    rw [diffT_eq]
    exact j.der i φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [ww,abs_neg]
  refine (mul_le_mul_of_nonneg_left ((dot2_le (j.dm i) w).trans
    (mul_le_mul_of_nonneg_right ((n2_cost _ _ i).trans hs) (n2_nn _ _)))
    (inv_pos.mpr sp).le).trans_eq ?_
  change _ = L * ‖w.toLp φ‖
  rw [n2_to]
  field_simp

lemma strong_linear {ρ : Sc d} {n v : Grad d} {A : Block d} (h : Geom Ω ρ n)
    {K : ℝ} (hk : 0 ≤ K) (hu : Tang Ω v A) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ w B W, WeakRes Ω (lead (metricG K n)) (low (metricG K n) (adjustZ K n)) v t w B ∧
        energy Ω w B ≤ C^2 ∧ Full Ω B W :=
  linear_H2 h hk (sreg_of_along h (metric_c2 h.c K) (metric_pd hk (fun x _ => h.le x))
    (along_estimate h (metric_c1 h.c K) (metric_pd hk (fun x _ => h.le x)))) hu

/-! ## Natural boundary data, slip and the differentiated normal trace -/

section
def rdiv (U : Cube d) : Grad d := fun i => tr (U i)
def dlead (G A : Block d) (W : Cube d) : Cube d := fun i j => projD (G j) (A i) (W i)
def dz (Z : Cube d) (v : Grad d) (A : Block d) : Cube d := fun i j => projD (Z i j) v A

variable {ρ φ : Sc d} {n v f w : Grad d} {G A R B : Block d} {U W : Cube d}

lemma Full.h (hf : Full Ω A W) : Hmat Ω A := fun i => (hf i).hv
lemma Full.ma (hf : Full Ω A W) : Ma Ω A := hf.h.ma
lemma Full.mv (hf : Full Ω A W) : Mv Ω (rdiv W) := fun i => tr_m (hf i).ma

lemma Full.lead (hc : IsC31Domain Ω) (hg : Cmat G) (hw : Full Ω A W) :
    Full Ω (lead G A) (dlead G A W) :=
  fun i j => dotv_sob hc (hg j) (hw i)

lemma Sv.zv {Z : Cube d} (hc : IsC31Domain Ω) (hz : Ccube Z) (hv : Sv Ω v A) :
    Full Ω (zv Z v) (dz Z v A) :=
  fun i j => dotv_sob hc (hz i j) hv

lemma compact_along (h : Geom Ω ρ n) (i) (c : C1 φ) (s : tsupport φ ⊆ Ω) :
    Tang Ω (along i φ) (fun j => if j=i then J φ else 0) := by
  have a : Sv Ω (along i φ) (fun j => if j=i then J φ else 0) := by
    intro j
    by_cases b : j=i
    · simpa [along,b] using sob_c1 h.m c
    · simpa [along,b] using Sob.zero Ω
  refine tang_of_null h a ?_
  apply tendsto_const_nhds.congr'
  have e := h.collar (P:=fun x => φ x = 0) (fun x hx => by
    have k : x ∉ tsupport φ := fun t => hx.2 (h.m.op.interior_eq.symm ▸ s t)
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds k] with y hy
    exact image_eq_zero_of_notMem_tsupport hy)
  filter_upwards [eventually_mem_nhdsWithin,e] with r hr he
  symm
  refine (surf_eq (G:=0) hr h ?_).trans (by simp [surf])
  intro x hx
  simp [dotv,along,ite_apply,he x hx.1 hx.2]

lemma inner_pde (h : Geom Ω ρ n) (q : BaseWeak Ω G f v A) (hu : Full Ω (lead G A) U) (i) :
    rdiv U i + f i =ᵐ[vol Ω] 0 := by
  have := h.m.fin
  refine zero_of_tests h.m (((hu.mv i).add (q.2.1 i)).integrable (by norm_num)) ?_
  intro φ c _ s
  have p := c1_of_sm c
  have t : vdot Ω (lead G A i) (J φ) = dot2 Ω (f i) φ := by
    have l := q.2.2 _ _ (compact_along h i p s)
    have z (v : Grad d) : vdot Ω v 0 = 0 := by simp [vdot,dot2]
    have z' (g : Sc d) : dot2 Ω g 0 = 0 := by simp [dot2]
    unfold adot at l
    conv_rhs at l => unfold vdot along
    simpa only [apply_ite,z,z',Finset.sum_ite_eq',Finset.mem_univ,if_true] using l
  have eq : vdot Ω (lead G A i) (J φ) = -dot2 Ω (rdiv U i) φ := by
    rw [rdiv,tr_pair (hu i).ma (h.m.cm c.continuous),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => weak_of_sob h.domain (hu i j) p s j
  change dot2 Ω (rdiv U i + f i) φ = 0
  rw [dot2_add (hu.mv i) (q.2.1 i) (h.m.cm c.continuous)]
  linarith
end

section
variable {ρ : Sc d} {n v f w : Grad d} {G A R B : Block d} {U W : Cube d}

lemma ax_n_h (hc : IsC31Domain Ω) (hn : ∀ i, C1 (n i)) (hr : Hmat Ω R) :
    Hvec Ω (ax R n) := by
  intro i
  change H1 Ω (dotv (R i) n)
  rw [dotv_comm]
  obtain ⟨a,ha⟩ := (hr i).sv
  exact (dotv_sob hc hn ha).h1

lemma surf_rows (h : Geom Ω ρ n) (hr : Full Ω R U) (hw : Sv Ω w B) :
    Tendsto (fun r => surf Ω ρ r (dotv (ax R (J ρ)) w)) zplus
      (𝓝 (vdot Ω (rdiv U) w + adot Ω R B)) := by
  have y := tendsto_finsetSum Finset.univ (fun i _ => surf_pair h (hr i) (hw i))
  have e (i) : boundaryPair Ω (R i) (tr (U i)) (w i) (B i) =
      dot2 Ω (rdiv U i) (w i) + vdot Ω (R i) (B i) := rfl
  simp only [e,Finset.sum_add_distrib] at y
  apply y.congr
  intro r
  unfold surf
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    simp [dotv,ax,J,Finset.mul_sum,mul_comm]
  · exact fun i _ => surf_wt_int h (int_mul2
      (cm_ve h.m (p:=J ρ) (fun j => (h.g1 j).continuous) (hr.ma i)) (hw.mv i)) r

lemma natural_trace (h : Geom Ω ρ n) (q : BaseWeak Ω G f v A)
    (hu : Full Ω (lead G A) U) (hw : Tang Ω w B) :
    Tendsto (fun r => surf Ω ρ r (dotv (ax (lead G A) (J ρ)) w)) zplus (𝓝 0) := by
  have y := surf_rows h hu hw.1
  have e : vdot Ω (rdiv U) w + adot Ω (lead G A) B = 0 := by
    rw [q.2.2 _ _ hw,vdot,vdot,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [← dot2_add (hu.mv i) (q.2.1 i) (hw.1.mv i)]
    exact (integral_congr_ae ((inner_pde h q hu i).mono fun x hx =>
      show (rdiv U i + f i) x * w i x = (0:ℝ) by rw [hx];exact zero_mul _)).trans (by simp)
  rwa [e] at y
end

section
def slip (n : Grad d) (A : Block d) := ax (TP n) (ax A n)
def sideD (n v : Grad d) (A : Block d) := ax (TP n) (projD n v A)

lemma proj_apply (n v : Grad d) (i) (x) :
    ax (TP n) v i x = v i x - n i x * dotv n v x := TP_dot _ _ _ _

lemma ax_metr (K : ℝ) (n v : Grad d) (i) (x) :
    ax (metricG K n) v i x = (1+K)*v i x - K*n i x * dotv n v x :=
  metric_apply K n x (fun j => v j x) i

variable {ρ : Sc d} {n v f p : Grad d} {A : Block d} {U W : Cube d} {K : ℝ}

lemma normal_lead {x : Space d} (h : matched ρ n x) (A : Block d) (K : ℝ) (i) :
    ax (lead (metricG K n) A) (J ρ) i x = Real.sqrt (sqv (J ρ) x) * ax A n i x := by
  change dotv (ax (metricG K n) (A i)) (J ρ) x = _ * dotv (A i) n x
  rw [dotv_comm,matched_dot h,dotv_ax]
  have q : dotv n n x = 1 := by simpa [dotv,sqv,sq] using h.1
  have e : adj (metricG K n) = metricG K n := by
    ext i j x;simp [adj,metricG,eq_comm];ring
  rw [e,dotv_comm (A i)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [ax_metr,q];ring

lemma slip_h (h : Geom Ω ρ n) (ha : Hmat Ω A) :
    Hvec Ω (slip n A) :=
  (ax_n_h h.domain (fun i => c1_of_c2 (h.c i)) ha).ax h.domain
    (fun i j => c1_of_c2 (TP_c h.c i j))

lemma slip_dir (h : Geom Ω ρ n) (q : BaseWeak Ω (metricG K n) f v A) (ha : Full Ω A W)
    (i) : Dir Ω ρ (slip n A i) := by
  obtain ⟨p,hp⟩ := h.transverse
  have c : C1 (dotv n p) := ContDiff.sum fun j _ => (c1_of_c2 (h.c j)).mul (hp.1 j)
  have hu := (slip_h h ha.h i).choose_spec
  have t := tang_project h i (hu.coeff h.domain c)
  have z := natural_trace h q (ha.lead h.domain (metric_c1 h.c K)) t
  refine NullTr.dir ?_ h hu
  apply z.congr'
  filter_upwards [eventually_mem_nhdsWithin,hp.2,h.matching] with r hr ht hm
  refine surf_eq hr h ?_
  intro x hx
  have a := ht x hx
  rw [matched_dot (hm x hx)] at a
  rw [dotv_comm,dotv_scaled]
  have y : dotv (TP n i) (ax (lead (metricG K n) A) (J ρ)) x =
      Real.sqrt (sqv (J ρ) x) * slip n A i x := by
    change ∑ j, TP n i j x * ax (lead (metricG K n) A) (J ρ) j x =
      _ * ∑ j, TP n i j x * ax A n j x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [normal_lead (hm x hx)];ring
  rw [y,Pi.mul_apply,Pi.mul_apply]
  linear_combination (slip n A i x)^2 * a
end

section
def Flat (Ω : Set (Space d)) (ρ : Sc d) (w : Grad d) :=
  ∀ᶠ r in zplus, ∀ x ∈ layer Ω ρ (2*r), dotv (J ρ) w x = 0

variable {ρ f : Sc d} {w n a : Grad d} {B : Block d}

lemma Geom.wt_pd (h : Geom Ω ρ n) (r : ℝ) (i) (x) :
    pd i (wt ρ r) x =
    (r⁻¹ * deriv (deriv Real.smoothTransition) ((-r⁻¹)*ρ x - 1) * (-r⁻¹)) * pd i ρ x := by
  have df := (((h.sm.differentiable (by norm_num)) x).hasFDerivAt.const_smul (-r⁻¹)).sub_const 1
  have hd : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (sm_t.of_le (WithTop.coe_le_coe.mpr (le_top : (1+1:ℕ∞) ≤ ⊤) :
      (1:ℕ∞ω)+1 ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).deriv'
  have e := (((hd.differentiable (by norm_num)) _).hasDerivAt.comp_hasFDerivAt x df).const_smul r⁻¹
  change fderiv ℝ (r⁻¹ • (deriv Real.smoothTransition ∘ (fun x => ((-r⁻¹) • ρ) x - 1))) x
    (basisV i) = _
  rw [e.fderiv]
  simp only [smul_apply,Pi.smul_apply,smul_eq_mul,pd,coordinateDerivative,basisV]
  ring

lemma Flat.orth (q : Flat Ω ρ w) (h : Geom Ω ρ n) :
    ∀ᶠ r in zplus, ∀ x ∈ Ω, dotv (J (wt ρ r)) w x = 0 := by
  filter_upwards [eventually_mem_nhdsWithin,q] with r hr hw x hx
  by_cases b : -ρ x ≤ 2*r
  · have a := hw x ⟨hx,b⟩
    simp only [dotv,J,h.wt_pd,mul_assoc,← Finset.mul_sum] at a ⊢
    simp [a]
  · have y : wt ρ r =ᶠ[𝓝 x] 0 :=
      (h.sm.continuous.neg.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge b))).mono
        (fun _ hy => wt_zero hr hy)
    simp [dotv,J,pd,coordinateDerivative,y.fderiv_eq]

lemma Flat.tang (q : Flat Ω ρ w) (h : Geom Ω ρ n) (hw : Sv Ω w B) : Tang Ω w B := by
  apply tang_of_null h hw
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin,q] with r hr hw
  exact ((surf_eq (G:=0) hr h (fun x hx => by simp [hw x hx])).trans (by simp [surf])).symm

lemma flat_proj (h : Geom Ω ρ n) (i) (f : Sc d) : Flat Ω ρ (times (TP n i) f) := by
  filter_upwards [h.matching] with r hr x hx
  have a := hr x hx
  have e : dotv n n x = 1 := by simpa [sqv,dotv,sq] using a.1
  rw [dotv_times,matched_dot a,dotv_comm n,TP_dot,e,mul_one,sub_self,mul_zero,zero_mul]
end

section
variable {ρ f : Sc d} {w n a v : Grad d} {B A : Block d} {W : Cube d}

lemma Flat.ibp (q : Flat Ω ρ w) (h : Geom Ω ρ n) (hw : Sv Ω w B) (u : Sob Ω f a) :
    ∀ᶠ r in zplus, surf Ω ρ r (dotv w a) = -surf Ω ρ r (f * tr B) := by
  filter_upwards [q.orth h] with r hr
  have c := u.coeff h.domain (h.wt_c1 r)
  have g := (q.tang h hw).2 _ _ c
  change dot2 Ω (tr B) _ + vdot Ω w _ = 0 at g
  rw [vdot_eq hw.mv c.dm] at g
  have e (x) : dotv w (weighted f a (wt ρ r)) x =
      wt ρ r x * dotv w a x + f x * dotv (J (wt ρ r)) w x := by
    simp only [weighted,dotv,J,Pi.add_apply,Pi.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have y : surf Ω ρ r (dotv w a) = ∫ x in Ω, dotv w (weighted f a (wt ρ r)) x := by
    apply integral_congr_ae
    filter_upwards [h.m.ae] with x hx
    rw [e,hr x hx,mul_zero,add_zero]
  have k : surf Ω ρ r (f*tr B) = dot2 Ω (tr B) (wt ρ r * f) := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]; ring
  rw [y,k]
  exact eq_neg_of_add_eq_zero_right g

lemma projD_h (h : Geom Ω ρ n) (hv : Sv Ω v A) (ha : Hmat Ω A) :
    Hvec Ω (projD n v A) := by
  have eq : projD n v A = ax (adj A) n + corr n v := by
    ext j x
    simp [projD_eq,ax,adj,mul_comm]
  have hh : Hmat Ω (adj A) := fun i j => ha j i
  rw [eq]
  exact fun i => ((ax_n_h h.domain (fun i => c1_of_c2 (h.c i)) hh) i).add
    (corr_h h.domain h.c hv.hv i)

lemma side_dir (h : Geom Ω ρ n) (hv : Tang Ω v A) (ha : Hmat Ω A) (i) :
    Dir Ω ρ (sideD n v A i) := by
  have c := (projD_h h hv.1 ha).ax h.domain (G:=TP n) (fun i j => c1_of_c2 (TP_c h.c i j))
  have w := (c i).choose_spec
  have t := (tang_project h i w).1
  have b := (flat_proj h i _).ibp h t (normal_sob h hv.1)
  have l := ((normal_dir h hv).pair h (normal_sob h hv.1).m (tr_m t.ma)).neg
  rw [neg_zero] at l
  apply NullTr.dir _ h w
  apply l.congr'
  filter_upwards [b] with r hr
  rw [← hr]
  have E : dotv (times (TP n i) (sideD n v A i)) (projD n v A) =
      sideD n v A i * sideD n v A i := by
    funext x
    rw [dotv_scaled]
    rfl
  exact congrArg (surf Ω ρ r) E
end

/-! ## Preservation of the solenoidal constraint -/

section
def skewField (G : Block d) (Z : Cube d) (v : Grad d) (A : Block d) :=
  lead G A - adj (lead G A) + zv Z v
def skewGrad (G : Block d) (Z : Cube d) (v : Grad d) (A : Block d) (W : Cube d) : Cube d :=
  fun i j => dlead G A W i j - dlead G A W j i + dz Z v A i j
abbrev Mfield (K : ℝ) (n v : Grad d) (A : Block d) :=
  skewField (metricG K n) (adjustZ K n) v A
abbrev Mgrad (K : ℝ) (n v : Grad d) (A : Block d) (W : Cube d) :=
  skewGrad (metricG K n) (adjustZ K n) v A W

variable {v n : Grad d} {ρ : Sc d} {A : Block d} {W : Cube d}

lemma skew_full (h : Geom Ω ρ n) (hv : Sv Ω v A) (ha : Full Ω A W) (K : ℝ) :
    Full Ω (Mfield K n v A) (Mgrad K n v A W) := by
  have a := ha.lead h.domain (metric_c1 h.c K)
  have b := hv.zv h.domain (adjust_c1 h.c K)
  exact fun i j => ((a i j).sub (a j i)).add (b i j)

lemma z_formula (K : ℝ) (n v : Grad d) (i j) (x) :
    zv (adjustZ K n) v i j x = (1+K)*(n i x*corr n v j x - n j x*corr n v i x) := by
  simp [zv,adjustZ,corr,mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

lemma M_skew (K : ℝ) (n v : Grad d) (A : Block d) (i j) :
    Mfield K n v A i j = - Mfield K n v A j i := by
  ext x
  simp only [Mfield,skewField,adj,Pi.add_apply,Pi.sub_apply,z_formula,Pi.neg_apply]
  ring

lemma Mnormal (K : ℝ) (n v : Grad d) (A : Block d) (x : Space d) (hs : sqv n x = 1) (i) :
    dotv n (Mfield K n v A i) x =
      slip n A i x - (1+K)*sideD n v A i x := by
  have r (i j) : lead (metricG K n) A i j x = (1+K)*A i j x - K*n j x*ax A n i x := by
    change ax (metricG K n) (A i) j x = _
    rw [ax_metr,dotv_comm]; rfl
  have b (j) : projD n v A j x = dotv n (adj A j) x + corr n v j x := projD_eq _ _ _ _ _
  have a : ∑ j, n j x * n j x = 1 := by simpa [sqv,sq] using hs
  have e (j) : n j x * Mfield K n v A i j x =
      (1+K)* (n j x * A i j x) - K * ax A n i x * (n j x * n j x) -
      (1+K)*(n j x*A j i x) + K*n i x*(n j x*ax A n j x) +
      (1+K)*n i x*(n j x*corr n v j x) - (1+K)*corr n v i x*(n j x*n j x) := by
    simp only [Mfield,skewField,adj,Pi.add_apply,Pi.sub_apply,z_formula,r]
    ring
  have b' : dotv n (projD n v A) x = dotv n (ax A n) x + dotv n (corr n v) x := by
    simp only [dotv,b,adj,ax,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [slip,sideD,proj_apply,proj_apply,b',b]
  have u : ∑ j, n j x * A i j x = ax A n i x := by simp [ax,mul_comm]
  simp only [dotv,adj,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    a,u]
  ring
end

section
variable {ρ : Sc d} {v n f : Grad d} {A : Block d} {W : Cube d} {K : ℝ}

lemma surf_sub {a b : Sc d} (h : Geom Ω ρ n) (u : Integrable a (vol Ω))
    (w : Integrable b (vol Ω)) (r) :
    surf Ω ρ r (a-b) = surf Ω ρ r a - surf Ω ρ r b := by
  simp only [surf,Pi.sub_apply,mul_sub,integral_sub (surf_wt_int h u r) (surf_wt_int h w r)]

lemma M_tangent (h : Geom Ω ρ n) (q : BaseWeak Ω (metricG K n) f v A)
    (hw : Full Ω A W) (i) :
    Tang Ω (Mfield K n v A i) (Mgrad K n v A W i) := by
  have t := skew_full h q.1.1 hw K i
  have u := normal_sob h t
  have a := slip_dir h q hw i
  have b := side_dir h q.1 hw.h i
  have ma := (slip_h h hw.h i).m
  have mb : m2 (vol Ω) (sideD n v A i) :=
    (((projD_h h q.1.1 hw.h).ax h.domain (G:=TP n)
      (fun i j => c1_of_c2 (TP_c h.c i j))) i).m
  have l := (a.pair h ma u.m).sub (b.pair h mb (u.m.const_smul (1+K)))
  rw [sub_zero] at l
  refine tang_dir h t (NullTr.dir ?_ h u)
  apply l.congr'
  filter_upwards [eventually_mem_nhdsWithin,h.matching] with r hr hm
  rw [← surf_sub h (ma.integrable_mul u.m) (mb.integrable_mul (u.m.const_smul (1+K)))]
  refine surf_eq hr h ?_
  intro x hx
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Mnormal K n v A x (hm x hx).1 i]
  ring
end

section
def dtr (W : Cube d) : Grad d := ∑ i, W i i
def hessSymm (W : Cube d) (x : Space d) :=
  ∀ i j k, W i j k x = W i k j x

variable {v : Grad d} {A : Block d} {W : Cube d}

lemma tr_sob (hw : Full Ω A W) : Sob Ω (tr A) (dtr W) := by
  rw [show tr A = ∑ i, A i i by ext;simp [tr]]
  exact Sob.sum fun i => hw i i

lemma hess_symm (m : Domain Ω) (hv : Sv Ω v A) (hw : Full Ω A W) :
    ∀ᵐ x ∂vol Ω, hessSymm W x :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun k => sob_pd_comm m (hv i) (hw i) j k

lemma skew_identity (G : Block d) (Z : Cube d) (v : Grad d) (A : Block d)
    (W : Cube d) (x) (hs : hessSymm W x) (i) :
    rdiv (skewGrad G Z v A W) i x + ax G (dtr W) i x + low G Z v A i x =
      rdiv (dlead G A W) i x := by
  have a : ax G (dtr W) i x = ∑ j, ∑ k, G i k x * W j k j x := by
    simp only [dtr,ax,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs j j k]
  rw [a]
  unfold rdiv tr low
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [skewGrad,Pi.add_apply,Pi.sub_apply,dz,dlead,projD_eq,corr,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
end

lemma skew_green {R : Block d} {U : Cube d} (hc : IsC31Domain Ω)
    (hr : ∀ i, Tang Ω (R i) (U i)) (hs : ∀ i j, R i j = -R j i) :
    Green Ω (rdiv U) 0 := by
  have full : Full Ω R U := fun i => (hr i).1
  refine green_of_smooth hc full.mv MemLp.zero ?_
  intro φ c _
  have p := c2_infty c
  have a (i) : dot2 Ω (rdiv U i) (pd i φ) =
      -∑ j, dot2 Ω (R i j) (pd j (pd i φ)) :=
    eq_neg_of_add_eq_zero_left ((hr i).2 _ _ (sob_c1 (Domain.ofC hc) (pd_of_c2 p i)))
  have b (i j) : dot2 Ω (R i j) (pd j (pd i φ)) = -dot2 Ω (R j i) (pd i (pd j φ)) := by
    rw [hs i j,pd_comm p i j];simp [dot2,integral_neg]
  have z : ∑ i, ∑ j, dot2 Ω (R i j) (pd j (pd i φ)) =
      -∑ i, ∑ j, dot2 Ω (R i j) (pd j (pd i φ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => b i j
  change dot2 Ω 0 φ + ∑ i, dot2 Ω (rdiv U i) (pd i φ) = 0
  rw [show dot2 Ω 0 φ = 0 by simp [dot2]]
  simp only [a,Finset.sum_neg_distrib]
  linarith

lemma dot2_zero {f : Sc d} (hf : f =ᵐ[vol Ω] 0) (g : Sc d) :
    dot2 Ω f g = 0 :=
  integral_eq_zero_of_ae (hf.mono fun x hx => by simp [hx])

lemma zero_grad_pair {v a : Grad d} {f : Sc d} (hv : Green Ω v 0) (hf : Sob Ω f a) :
    vdot Ω v a = 0 := by
  have e : dot2 Ω 0 f + vdot Ω v a = 0 := hv _ _ hf
  simpa only [dot2_zero (EventuallyEq.rfl : (0:Sc d) =ᵐ[vol Ω] 0),zero_add] using e

lemma vdot_add {u v w : Grad d} (hu : Mv Ω u) (hv : Mv Ω v) (hw : Mv Ω w) :
    vdot Ω (u+v) w = vdot Ω u w + vdot Ω v w := by
  simp only [vdot,Pi.add_apply,dot2_add (hu _) (hv _) (hw _),Finset.sum_add_distrib]

lemma vdot_zero {u : Grad d} (e : ∀ i, u i =ᵐ[vol Ω] 0) (w : Grad d) :
    vdot Ω u w = 0 := Finset.sum_eq_zero fun i _ => dot2_zero (e i) _

section
def remLow (K : ℝ) (n : Grad d) := low (metricG K n) (adjustZ K n)
def diffQ (t : ℝ) (u v : Grad d) := t⁻¹ • (u-v)
def blockQ (t : ℝ) (D A : Block d) := t⁻¹ • (D-A)

structure Response (Ω : Set (Space d)) (ρ : Sc d) (K t : ℝ) (n u : Grad d) (D : Block d)
    (v : Grad d) (A : Block d) (W : Cube d) : Prop where
  geo : Geom Ω ρ n
  pos : 0 ≤ K
  tm : 0 < t
  input : Tang Ω u D
  zero : tr D =ᵐ[vol Ω] 0
  eq : WeakRes Ω (lead (metricG K n)) (remLow K n) u t v A
  full : Full Ω A W

variable {ρ : Sc d} {n u v : Grad d} {D A : Block d} {W : Cube d} {K t : ℝ}

abbrev answerForce (t K : ℝ) (n u v : Grad d) (A : Block d) :=
  force t (remLow K n) u v A

lemma Response.base (p : Response Ω ρ K t n u D v A W) : BaseWeak Ω (metricG K n) (answerForce t K n u v A) v A :=
  to_base p.tm (p.geo.ell p.pos).lower p.input.1.mv p.eq

lemma Response.qsob (p : Response Ω ρ K t n u D v A W) : Sv Ω (diffQ t u v) (blockQ t D A) :=
  fun i => ((p.input.1 i).sub (p.eq.1.1 i)).smul _

lemma Response.balance (p : Response Ω ρ K t n u D v A W) (i) :
    rdiv (Mgrad K n v A W) i + ax (metricG K n) (dtr W) i + diffQ t u v i =ᵐ[vol Ω] 0 := by
  have q := p.base
  have g := p.full.lead p.geo.domain (metric_c1 p.geo.c K)
  filter_upwards [inner_pde p.geo q g i,hess_symm p.geo.m q.1.1 p.full] with x hx hs
  have b := skew_identity (metricG K n) (adjustZ K n) v A W x hs i
  change rdiv (dlead (metricG K n) A W) i x + (diffQ t u v i x - remLow K n v A i x) = 0 at hx
  change rdiv (skewGrad (metricG K n) (adjustZ K n) v A W) i x +
    ax (metricG K n) (dtr W) i x + diffQ t u v i x = 0
  unfold remLow at hx
  linarith only [b,hx]

lemma Response.sol (p : Response Ω ρ K t n u D v A W) : tr A =ᵐ[vol Ω] 0 := by
  have h := p.geo
  have a := tr_sob p.full
  have hv := p.base.1
  have m := skew_full h hv.1 p.full K
  have y := zero_grad_pair (skew_green h.domain
    (M_tangent h p.base p.full) (M_skew K n v A)) a
  have g := metric_c1 h.c K
  have b := ax_m h.m g a.dm
  have q := vdot_zero (u:=rdiv (Mgrad K n v A W) + ax (metricG K n) (dtr W) + diffQ t u v)
    p.balance (dtr W)
  rw [vdot_add (u:=rdiv (Mgrad K n v A W) + ax (metricG K n) (dtr W)) (fun i => (m.mv i).add (b i)) p.qsob.mv a.dm,vdot_add m.mv b a.dm,y,
    zero_add,diffQ,vdot_smul,vdot_sub p.input.1.mv hv.1.mv a.dm] at q
  have e : dot2 Ω (tr D) (tr A) + vdot Ω u (dtr W) = 0 := p.input.2 _ _ a
  rw [dot2_zero p.zero,zero_add] at e
  have z : dot2 Ω (tr A) (tr A) + vdot Ω v (dtr W) = 0 := hv.2 _ _ a
  rw [e,zero_sub,← eq_neg_of_add_eq_zero_left z] at q
  have nn := (vdot_nn (Ω:=Ω) (dtr W)).trans (pd_ax h.m g (metric_pd p.pos
    (fun x _ => h.le x)) a.dm)
  have nn' : dot2 Ω (tr A) (tr A) = 0 := by
    apply le_antisymm _ (dot_nn _)
    exact nonpos_of_mul_nonpos_right (by linarith only [nn,q] :
      t⁻¹ * dot2 Ω (tr A) (tr A) ≤ 0) (inv_pos.mpr p.tm)
  have r := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg ((tr A) x))
    (int_mul2 a.m a.m)).mp nn'
  exact r.mono (fun x hx => mul_self_eq_zero.mp hx)
end

/-! ## Uniform estimates along a family of resolvents -/

section
def ld (g : Sc d) : Grad d := fun i x => lineDeriv ℝ g x (basisV i)
variable {f g : Sc d}

lemma lip_sob (m : Domain Ω) {C : ℝ≥0} (hg : LipschitzWith C g) :
    Sob Ω g (ld g) ∧ ∀ i, Bdd (vol Ω) (ld g i) C := by
  have b (i) : Bdd (vol Ω) (ld g i) C := by
    refine ⟨C.coe_nonneg,(hg.memLp_lineDeriv (μ:=vol Ω) (basisV i)).1,Eventually.of_forall ?_⟩
    intro x
    simpa [ld,basisV,PiLp.norm_single,Real.norm_eq_abs] using
      norm_lineDeriv_le_of_lipschitz ℝ hg (x₀:=x) (v:=basisV i)
  have := m.fin
  refine ⟨⟨m.cm hg.continuous,fun i =>
    (hg.memLp_lineDeriv (μ:=vol Ω) (basisV i)).mono_exponent le_top,?_⟩,b⟩
  intro i φ c hc hs
  obtain ⟨D,k⟩ := c.lipschitzWith_of_hasCompactSupport hc (by simp)
  have a := hg.integral_lineDeriv_mul_eq (μ:=volume) k hc (basisV i)
  change (∫ x in Ω, g x * pd i φ x) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs (pd_supp φ i ht))),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)),mul_zero])]
  unfold ld
  rw [a]
  simp only [(cd_c1 (c1_of_sm c) _).lineDeriv_eq_fderiv,map_neg,mul_neg,integral_neg,
    neg_neg,pd,coordinateDerivative,mul_comm]
  try rfl

lemma local_sob (m : Domain Ω) (g' : LocallyLipschitz g) :
    ∃ a C, Sob Ω g a ∧ ∀ i, Bdd (vol Ω) (a i) C := by
  obtain ⟨_,k⟩ := g'.locallyLipschitzOn.exists_lipschitzOnWith_of_compact m.bd.isCompact_closure
  obtain ⟨u,l,e⟩ := k.extend_real
  obtain ⟨h,b⟩ := lip_sob m l
  exact ⟨_,_,h.cg (m.ae.mono fun x hx => (e (subset_closure hx)).symm)
    (fun _ => EventuallyEq.rfl),b⟩
end

section
variable {I J : Type} {S T f g : I → ℝ}

def Major (S f : I → ℝ) := ∃ C, 0 ≤ C ∧ ∀ i, |f i| ≤ C*S i

lemma Major.refl (h : ∀ i, 0 ≤ S i) : Major S S :=
  ⟨1,zero_le_one,fun i => by rw [abs_of_nonneg (h i),one_mul]⟩

lemma Major.const (c : ℝ) : Major (1 : I → ℝ) (fun _ => c) :=
  ⟨|c|,abs_nonneg c,fun i => by simp⟩

lemma Major.le (h : Major S f) (e : ∀ i, |g i| ≤ f i) : Major S g := by
  obtain ⟨C,c,h⟩ := h
  exact ⟨C,c,fun i => (e i).trans ((le_abs_self _).trans (h i))⟩

lemma Major.mono (h : Major S f) (e : ∀ i, S i ≤ T i) : Major T f := by
  obtain ⟨C,c,h⟩ := h
  exact ⟨C,c,fun i => (h i).trans (mul_le_mul_of_nonneg_left (e i) c)⟩

lemma Major.add (h : Major S f) (k : Major S g) : Major S (fun i => f i + g i) := by
  obtain ⟨C,c,h⟩ := h
  obtain ⟨D,d,k⟩ := k
  exact ⟨C+D,by positivity,fun i => (abs_add_le _ _).trans
    ((add_le_add (h i) (k i)).trans_eq (add_mul _ _ _).symm)⟩

lemma Major.mul (h : Major 1 f) (k : Major S g) : Major S (fun i => f i * g i) := by
  obtain ⟨C,c,h⟩ := h
  obtain ⟨D,d,k⟩ := k
  refine ⟨C*D,by positivity,fun i => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (by simpa using h i) (k i) (abs_nonneg _) c

lemma Major.right (h : Major S f) (k : Major 1 g) : Major S (fun i => f i * g i) := by
  simp_rw [mul_comm (f _)]
  exact k.mul h

lemma Major.sum [Fintype J] {a : J → I → ℝ} (h : ∀ j, Major S (a j)) :
    Major S (fun i => ∑ j, a j i) := by
  choose c hc e using h
  refine ⟨∑ j, c j,Finset.sum_nonneg fun j _ => hc j,fun i => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => e j i))

structure LB (Ω : Set (Space d)) (S : I → ℝ) (u : I → Sc d) : Prop where
  m : ∀ i, m2 (vol Ω) (u i)
  b : Major S (fun i => n2 (vol Ω) (u i))

variable {u v : I → Sc d}

lemma lb_of {c : I → ℝ} (hm : ∀ i, m2 (vol Ω) (u i)) (hc : Major S c)
    (he : ∀ i, n2 (vol Ω) (u i) ≤ c i) : LB Ω S u :=
  ⟨hm,hc.le fun i => by rw [abs_of_nonneg (n2_nn _ _)]; exact he i⟩

lemma LB.mono (h : LB Ω S u) (e : ∀ i, S i ≤ T i) : LB Ω T u := ⟨h.m,h.b.mono e⟩

lemma LB.add (h : LB Ω S u) (k : LB Ω S v) : LB Ω S (fun i => u i + v i) :=
  lb_of (fun i => (h.m i).add (k.m i)) (h.b.add k.b) (fun i => n2_add (h.m i) _)

lemma LB.sub (h : LB Ω S u) (k : LB Ω S v) : LB Ω S (fun i => u i - v i) := by
  refine lb_of (fun i => (h.m i).sub (k.m i)) (h.b.add k.b) (fun i => ?_)
  rw [sub_eq_add_neg]
  exact (n2_add (h.m i) _).trans_eq (by rw [show n2 (vol Ω) (-v i) = _ from lpNorm_neg (v i) _ _])

lemma LB.sum [Fintype J] {a : J → I → Sc d} (h : ∀ j, LB Ω S (a j)) :
    LB Ω S (fun i x => ∑ j, a j i x) :=
  lb_of (fun i => memLp_finsetSum _ (fun j _ => (h j).m i)) (Major.sum fun j => (h j).b)
    (fun i => n2_sum (fun j => (h j).m i))

lemma LB.bmul (h : LB Ω S u) {C : ℝ} (b : ∀ i, Bdd (vol Ω) (v i) C) :
    LB Ω S (fun i => v i * u i) :=
  lb_of (fun i => (b i).mul (h.m i)) ((Major.const C).mul h.b) (fun i => (b i).est (h.m i))

lemma LB.coeff (h : LB Ω S u) (m : Domain Ω) {g : Sc d} (c : Continuous g) :
    LB Ω S (fun i => g * u i) := h.bmul (v:=fun _ => g) (fun _ => (m.cb c).choose_spec)
end

section
variable {I J : Type} {S : I → ℝ} {u v : I → Sc d}

lemma LB.dot (h : LB Ω 1 u) (k : LB Ω S v) :
    Major S (fun i => dot2 Ω (u i) (v i)) :=
  (h.b.mul k.b).le (fun i => dot2_le (h.m i) (k.m i))

lemma LB.dotR (h : LB Ω S u) (k : LB Ω 1 v) :
    Major S (fun i => dot2 Ω (u i) (v i)) :=
  (h.b.right k.b).le (fun i => dot2_le (h.m i) (k.m i))

lemma LB.const {f : Sc d} (k : m2 (vol Ω) f) : LB Ω (1:I → ℝ) (fun _ => f) :=
  ⟨fun _ => k,Major.const _⟩

lemma LB.cg (h : LB Ω S u) (he : ∀ i, u i =ᵐ[vol Ω] v i) : LB Ω S v :=
  lb_of (fun i => (h.m i).ae_eq (he i)) h.b (fun i => (n2_cg (he i)).symm.le)

structure HS (Ω : Set (Space d)) (S : I → ℝ) (u : I → Sc d) : Prop where
  l : LB Ω 1 u
  d : ∃ a : I → Grad d, (∀ i, Sob Ω (u i) (a i)) ∧ ∀ j, LB Ω S (fun i => a i j)

lemma HS.add (h : HS Ω S u) (k : HS Ω S v) : HS Ω S (fun i => u i + v i) := by
  obtain ⟨a,w,b⟩ := h.d
  obtain ⟨a',w',b'⟩ := k.d
  exact ⟨h.l.add k.l,fun i => a i + a' i,fun i => (w i).add (w' i),fun j => (b j).add (b' j)⟩

lemma HS.sub (h : HS Ω S u) (k : HS Ω S v) : HS Ω S (fun i => u i - v i) := by
  obtain ⟨a,w,b⟩ := h.d
  obtain ⟨a',w',b'⟩ := k.d
  exact ⟨h.l.sub k.l,fun i => a i - a' i,fun i => (w i).sub (w' i),fun j => (b j).sub (b' j)⟩

lemma HS.sum [Fintype J] {a : J → I → Sc d} (h : ∀ j, HS Ω S (a j)) :
    HS Ω S (fun i x => ∑ j, a j i x) := by
  choose b w k using fun j => (h j).d
  refine ⟨LB.sum fun j => (h j).l,fun i => ∑ j, b j i,fun i => ?_,fun j => ?_⟩
  · rw [show (fun x => ∑ j, a j i x) = ∑ j, a j i by ext;simp]
    exact Sob.sum (fun j => w j i)
  · exact (LB.sum (fun l => k l j)).cg (fun i => Eventually.of_forall fun x => by simp)

lemma HS.lip (h : HS Ω S u) (hc : IsC31Domain Ω) (s : ∀ i, 1 ≤ S i)
    {g : Sc d} (c : LocallyLipschitz g) : HS Ω S (fun i => g * u i) := by
  obtain ⟨a,C,w,k⟩ := local_sob (Domain.ofC hc) c
  obtain ⟨b,r,y⟩ := h.d
  have z := h.l.coeff (Domain.ofC hc) c.continuous
  have e (j) := ((h.l.mono (T:=S) s).bmul (v:=fun _ => a j) (fun _ => k j)).add
    ((y j).coeff (Domain.ofC hc) c.continuous)
  exact ⟨z,fun i j => a j * u i + g * b i j,
    fun i => w.prod (r i) hc (z.m i) (fun j => (e j).m i),e⟩
end

section
def massW (Ω : Set (Space d)) (W : Cube d) := ∑ i, adot Ω (W i) (W i)
def height (Ω : Set (Space d)) (W : Cube d) := Real.sqrt (massW Ω W)

lemma massW_nn (Ω : Set (Space d)) (W : Cube d) : 0 ≤ massW Ω W :=
  Finset.sum_nonneg fun _ _ => adot_nn _

lemma height_sq (Ω : Set (Space d)) (W : Cube d) :
    height Ω W ^ 2 = massW Ω W := Real.sq_sqrt (massW_nn _ _)

lemma sub_vdot (Ω : Set (Space d)) (a : Grad d) (i) :
    dot2 Ω (a i) (a i) ≤ vdot Ω a a :=
  Finset.single_le_sum (f:=fun i => dot2 Ω (a i) (a i)) (fun _ _ => dot_nn _) (Finset.mem_univ _)

lemma sub_adot (Ω : Set (Space d)) (A : Block d) (i j) :
    dot2 Ω (A i j) (A i j) ≤ adot Ω A A :=
  (sub_vdot _ _ _).trans (Finset.single_le_sum (f:=fun k => vdot Ω (A k) (A k))
    (fun _ _ => vdot_nn _) (Finset.mem_univ i))

lemma sub_mass (Ω : Set (Space d)) (W : Cube d) (i j k) :
    dot2 Ω (W i j k) (W i j k) ≤ massW Ω W :=
  (sub_adot _ _ _ _).trans (Finset.single_le_sum (f:=fun l => adot Ω (W l) (W l))
    (fun _ _ => adot_nn _) (Finset.mem_univ i))

/- A family of resolvent responses. The index can range over all sufficiently
small t. Bounds expressed with Major, LB, TL and SB use constants independent
of this index. The thickness of a boundary layer tends to zero at fixed t. -/
structure Run (d : ℕ) (I : Type) where
  Ω : Set (Space d)
  ρ : Sc d
  n : Grad d
  K : ℝ
  u : Grad d
  D : Block d
  t : I → ℝ
  v : I → Grad d
  A : I → Block d
  W : I → Cube d
  geo : Geom Ω ρ n
  hk : 0 ≤ K
  good : ∀ i, Response Ω ρ K (t i) n u D (v i) (A i) (W i)
  small : ∀ i, t i ≤ 1
  bound : ∃ C, 0 ≤ C ∧ ∀ i, energy Ω (v i) (A i) ≤ C^2

variable {I : Type} (r : Run d I)

def Run.scale (i : I) := 1 + height r.Ω (r.W i)
lemma Run.one (i : I) : 1 ≤ r.scale i := le_add_of_nonneg_right (Real.sqrt_nonneg _)
lemma Run.hn (i : I) : 0 ≤ r.scale i := zero_le_one.trans (r.one i)

lemma Run.lw (j k l) : LB r.Ω r.scale (fun i => r.W i j k l) := by
  refine lb_of (fun i => ((r.good i).full j k).dm l) (Major.refl r.hn) (fun i => ?_)
  have b := sub_mass r.Ω (r.W i) j k l
  rw [dot2_norm (((r.good i).full j k).dm l)] at b
  exact ((Real.le_sqrt (n2_nn _ _) (massW_nn _ _)).mpr b).trans
    (le_add_of_nonneg_left zero_le_one)

lemma Run.la (j k) : LB r.Ω 1 (fun i => r.A i j k) := by
  obtain ⟨C,c,e⟩ := r.bound
  refine lb_of (fun i => (r.good i).full.ma j k) (Major.const C) (fun i => ?_)
  have b := sub_adot r.Ω (r.A i) j k
  rw [dot2_norm ((r.good i).full.ma j k)] at b
  have l := e i
  unfold energy at l
  nlinarith [vdot_nn (Ω:=r.Ω) (r.v i)]

lemma Run.lv (j) : LB r.Ω 1 (fun i => r.v i j) := by
  obtain ⟨C,c,e⟩ := r.bound
  refine lb_of (fun i => (r.good i).base.1.1.mv j) (Major.const C) (fun i => ?_)
  have b := sub_vdot r.Ω (r.v i) j
  rw [dot2_norm ((r.good i).base.1.1.mv j)] at b
  have l := e i
  unfold energy at l
  nlinarith [adot_nn (Ω:=r.Ω) (r.A i)]

lemma Run.ha (j k) : HS r.Ω r.scale (fun i => r.A i j k) :=
  ⟨r.la j k,fun i => r.W i j k,fun i => (r.good i).full j k,r.lw j k⟩

lemma Run.hv (j) : HS r.Ω r.scale (fun i => r.v i j) :=
  ⟨r.lv j,fun i => r.A i j,fun i => (r.good i).base.1.1 j,
    fun k => (r.la j k).mono r.one⟩
end

section
def termG (G A : Block d) : Grad d :=
  fun i x => ∑ j, ∑ k, pd j (G j k) x * A i k x
def lowerV (K : ℝ) (n v : Grad d) (A : Block d) :=
  remLow K n v A - termG (metricG K n) A
def secondV (G : Block d) (W : Cube d) : Grad d :=
  fun i x => ∑ j, ∑ k, G j k x * W i k j x

lemma div_split (G A : Block d) (W : Cube d) : rdiv (dlead G A W) = secondV G W + termG G A := by
  funext i x
  simp [rdiv,tr,dlead,projD_eq,corr,secondV,termG,Finset.sum_add_distrib]

lemma Response.pde {ρ : Sc d} {n u v : Grad d} {D A : Block d} {W : Cube d} {K t : ℝ}
    (p : Response Ω ρ K t n u D v A W) (i) :
    diffQ t u v i =ᵐ[vol Ω] lowerV K n v A i - secondV (metricG K n) W i := by
  have e := inner_pde p.geo p.base (p.full.lead p.geo.domain (metric_c1 p.geo.c K)) i
  rw [div_split] at e
  filter_upwards [e] with x hx
  change secondV (metricG K n) W i x + termG (metricG K n) A i x +
      (diffQ t u v i x - remLow K n v A i x) = 0 at hx
  simp only [lowerV,Pi.sub_apply]
  linarith

lemma adjust_reg {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n) (K : ℝ) (i j k) :
    C11 (adjustZ K n i j k) :=
  (c11_of_c2 (C21.const (1+K)).c).mul
    (((c11_of_c2 (h.c i)).mul ((h.reg k).reg j)).sub
      ((c11_of_c2 (h.c j)).mul ((h.reg k).reg i)))

variable {I : Type} (r : Run d I)

abbrev Run.G := metricG r.K r.n
abbrev Run.L (i : I) := lowerV r.K r.n (r.v i) (r.A i)
abbrev Run.H (i : I) := diffQ (r.t i) r.u (r.v i)
abbrev Run.B (i : I) := blockQ (r.t i) r.D (r.A i)

lemma Run.dgc (i j k) : C1 (pd k (r.G i j)) :=
  pd_of_c2 (metric_c2 r.geo.c r.K i j) k

lemma Run.lower (j) : HS r.Ω r.scale (fun i => r.L i j) := by
  let Z := adjustZ r.K r.n
  have p := r.geo.domain
  have a (k l) : HS r.Ω r.scale (fun i =>
      pd k (r.G j l) * r.A i k l -
      (pd k (Z j k l) * r.v i l + Z j k l * r.A i l k)) :=
    ((r.ha k l).lip p r.one (r.dgc j l k).locallyLipschitz).sub
      (((r.hv l).lip p r.one ((adjust_reg r.geo r.K j k l).lip k)).add
      ((r.ha l k).lip p r.one (adjust_c1 r.geo.c r.K j k l).locallyLipschitz))
  have b (k l) := (r.ha j l).lip p r.one (r.dgc k l k).locallyLipschitz
  exact (HS.sum fun k => HS.sum (a k)).sub (HS.sum fun k => HS.sum (b k))

lemma Run.lsecond (j) : LB r.Ω r.scale (fun i => secondV r.G (r.W i) j) :=
  LB.sum fun k => LB.sum fun l => (r.lw j l k).coeff r.geo.m
    (metric_c1 r.geo.c r.K k l).continuous

lemma Run.lh (j) : LB r.Ω r.scale (fun i => r.H i j) :=
  (((r.lower j).l.mono r.one).sub (r.lsecond j)).cg (fun i => ((r.good i).pde j).symm)
end

section
variable {I J : Type} {S : I → ℝ} {f g : I → ℝ → ℝ}

def Mark (S : I → ℝ) (f : I → ℝ → ℝ) :=
  ∃ C, 0 ≤ C ∧ ∀ i, ∀ᶠ r in zplus, |f i r| ≤ C * S i

lemma mark_of_limit {t : I → ℝ} (ht : Major S t) (s : ∀ i, 1 ≤ S i)
    (h : ∀ i, Tendsto (f i) zplus (𝓝 (t i))) : Mark S f := by
  obtain ⟨C,c,q⟩ := ht
  refine ⟨C+1,by positivity,fun i => ?_⟩
  exact ((h i).abs.eventually (gt_mem_nhds
    (show |t i| < (C+1)*S i by nlinarith [q i,s i]))).mono fun _ hr => le_of_lt hr

lemma Mark.zero (s : ∀ i, 1 ≤ S i) (h : ∀ i, Tendsto (f i) zplus (𝓝 0)) : Mark S f :=
  mark_of_limit ((Major.const (I:=I) 0).mono (T:=S) s) s h

lemma Mark.add (u : Mark S f) (v : Mark S g) : Mark S (fun i r => f i r + g i r) := by
  obtain ⟨C,hc,e⟩ := u
  obtain ⟨D,hd,b⟩ := v
  refine ⟨C+D,by positivity,fun i => ?_⟩
  filter_upwards [e i,b i] with r hr hr'
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hr hr')

lemma Mark.sub (u : Mark S f) (v : Mark S g) : Mark S (fun i r => f i r - g i r) := by
  have h : Mark S (fun i r => -g i r) := by simpa [Mark] using v
  simp_rw [sub_eq_add_neg]
  exact u.add h

lemma Mark.sum [Fintype J] {a : J → I → ℝ → ℝ} (u : ∀ j, Mark S (a j)) :
    Mark S (fun i r => ∑ j, a j i r) := by
  choose C hc e using u
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hc j,fun i => ?_⟩
  filter_upwards [eventually_all.mpr (fun j => e j i)] with r hr
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hr j))

lemma Mark.cg (u : Mark S f) (e : ∀ i, f i =ᶠ[zplus] g i) : Mark S g := by
  obtain ⟨C,c,h⟩ := u
  exact ⟨C,c,fun i => ((e i).and (h i)).mono fun _ hr => hr.1 ▸ hr.2⟩

lemma Mark.out (u : Mark S f) {v : I → ℝ} (e : ∀ i, Tendsto (f i) zplus (𝓝 (v i))) :
    Major S v := by
  obtain ⟨C,c,h⟩ := u
  exact ⟨C,c,fun i => le_of_tendsto (e i).abs (h i)⟩
end

section
variable {I J : Type} {S : I → ℝ} {u v : I → Sc d} {ρ : Sc d} {n : Grad d}

structure TL (Ω : Set (Space d)) (ρ : Sc d) (S : I → ℝ) (u : I → Sc d) : Prop where
  m : ∀ i, m2 (vol Ω) (u i)
  t : Mark S (fun i r => surf Ω ρ r (u i * u i))

lemma HS.trace (u' : HS Ω S u) (s : ∀ i, 1 ≤ S i) (h : Geom Ω ρ n) : TL Ω ρ S u := by
  obtain ⟨p,hp⟩ := h.transverse
  obtain ⟨a,e,b⟩ := u'.d
  have w (j) : LB Ω S (fun i => tder p (u i) (a i) j j) :=
    ((b j).coeff h.m (hp.1 j).continuous).add ((u'.l.mono s).coeff h.m (pd_c1 (hp.1 j) j))
  have y : LB Ω S (fun i => tr (tder p (u i) (a i))) := LB.sum w
  have z (j) := (u'.l.coeff h.m (hp.1 j).continuous).dot (b j)
  exact ⟨u'.l.m,mark_of_limit ((y.dotR u'.l).add (Major.sum z)) s
    (fun i => trace_lim h hp (e i) (e i))⟩

lemma HS.const (m : Domain Ω) (s : ∀ i, 1 ≤ S i) {f : Sc d} (c : C1 f) :
    HS Ω S (fun _ => f) :=
  ⟨LB.const (m.cm c.continuous),fun _ => J f,fun _ => sob_c1 m c,
    fun j => (LB.const (m.cm (pd_c1 c j))).mono s⟩

lemma TL.pair (a : TL Ω ρ S u) (b : TL Ω ρ S v) (h : Geom Ω ρ n) :
    Mark S (fun i r => surf Ω ρ r (u i * v i)) := by
  obtain ⟨C,c,p⟩ := a.t
  obtain ⟨D,y,q⟩ := b.t
  refine ⟨C+D,by positivity,fun i => ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,p i,q i] with r hr hp hq
  have w := trace_cauchy h hr (a.m i) (b.m i)
  rw [add_mul]
  have e := (le_abs_self _).trans (abs_mul (surf Ω ρ r (u i*u i))
    (surf Ω ρ r (v i*v i))).le
  have k := (w.trans e).trans (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp))
  rw [abs_le]
  constructor <;> nlinarith [show 0 ≤ C*S i from (abs_nonneg _).trans hp,
    show 0 ≤ D*S i from (abs_nonneg _).trans hq]
end

/-! ## Commutation of derivatives and the energy identity -/

section
variable {ρ f g φ : Sc d} {n a b : Grad d}

lemma curl_pair (hc : IsC31Domain Ω) (u : Sob Ω f a) (v : Sob Ω g b)
    (w : C1 φ) (s : tsupport φ ⊆ Ω) (i j) :
    dot2 Ω (a i) (weighted g b φ j) = dot2 Ω (a j) (weighted g b φ i) := by
  have h := Domain.ofC hc
  have k := v.coeff hc w
  obtain ⟨F,c,_,_,l⟩ := u.seq hc
  refine tendsto_nhds_unique_of_eventuallyEq ((l i).pair (Cvg.const (k.dm j)))
    ((l j).pair (Cvg.const (k.dm i))) ?_
  filter_upwards with p
  have q (i) := sob_c1 h (pd_of_c2 (c2_infty (c p)) i)
  have hj := (q i).ibp v hc w s j
  have hi := (q j).ibp v hc w s i
  unfold J at hj hi
  rw [pd_comm (c2_infty (c p))] at hj
  exact hj.trans hi.symm

lemma curl_surf (h : Geom Ω ρ n) (u : Sob Ω f a) (v : Sob Ω g b) (i j) :
    Tendsto (fun r => surf Ω ρ r (pd j ρ * (g * a i) - pd i ρ * (g * a j))) zplus
      (𝓝 (dot2 Ω (b j) (a i) - dot2 Ω (b i) (a j))) := by
  have h₁ := int_mul2 (v.dm j) (u.dm i)
  have h₂ := int_mul2 (v.dm i) (u.dm j)
  refine ((h.eta_int h₁).sub (h.eta_int h₂)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have t := curl_pair h.domain u v (h.eta_c1 r) (h.eta_supp hr) i j
  have e (i j) : dot2 Ω (a i) (weighted g b (eta ρ r) j) =
      (∫ x in Ω, eta ρ r x * (b j x * a i x)) - surf Ω ρ r (pd j ρ * (g*a i)) := by
    unfold dot2 surf
    simp only [Pi.mul_apply]
    rw [← integral_sub (int_cont_mul h.m (h.eta_c1 r).continuous (int_mul2 (v.dm j) (u.dm i)))
      (surf_wt_int h (int_cont_mul h.m (h.g1 j).continuous (int_mul2 v.m (u.dm i))) r)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [weighted,Pi.add_apply,Pi.mul_apply,h.eta_pd]
    ring
  rw [e,e] at t
  rw [surf_sub (a:=pd j ρ * (g*a i)) (b:=pd i ρ * (g*a j)) h (int_cont_mul h.m (h.g1 j).continuous (int_mul2 v.m (u.dm i)))
    (int_cont_mul h.m (h.g1 i).continuous (int_mul2 v.m (u.dm j)))]
  linarith only [t]
end

section
def face (ρ c g w : Sc d) (k : Fin d) :=
  pd k ρ * (c * g * w)

variable {ρ c f g : Sc d} {n a b : Grad d}

lemma dot2_transfer (c g w : Sc d) :
    dot2 Ω (c*g) w = dot2 Ω (c*w) g := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply]; ring

lemma face_i (h : Geom Ω ρ n) (hc : C1 c)
    (u : m2 (vol Ω) g) (w : m2 (vol Ω) f) (k) :
    Integrable (face ρ c g f k) (vol Ω) :=
  int_cont_mul h.m (h.g1 k).continuous (int_mul2 (h.m.cm_mul hc.continuous u) w)

lemma one_swap (h : Geom Ω ρ n) (hc : C1 c) (u : Sob Ω f a) (v : Sob Ω g b) (j k) :
    Tendsto (fun r => surf Ω ρ r (face ρ c g (a j) k)
      - surf Ω ρ r (face ρ c g (a k) j)) zplus
      (𝓝 (dot2 Ω (c*b k) (a j) +
        (dot2 Ω (pd k c*g) (a j) - dot2 Ω (pd j c*g) (a k)) -
        dot2 Ω (c*a k) (b j))) := by
  have l := curl_surf h u (v.coeff h.domain hc) j k
  have ee (i) := h.m.cm_mul (pd_c1 hc i) v.m
  have e (i) := h.m.cm_mul hc.continuous (v.dm i)
  have t (r) := surf_sub h (face_i h hc v.m (u.dm j) k) (face_i h hc v.m (u.dm k) j) r
  have y : dot2 Ω (weighted g b c k) (a j) - dot2 Ω (weighted g b c j) (a k) =
      dot2 Ω (c*b k) (a j) + (dot2 Ω (pd k c*g) (a j) - dot2 Ω (pd j c*g) (a k))
        - dot2 Ω (c*a k) (b j) := by
    rw [weighted,weighted,dot2_add (e k) (ee k) (u.dm j),dot2_add (e j) (ee j) (u.dm k),
      dot2_transfer c (b j) (a k)]
    ring
  rw [y] at l
  exact l.congr t

section
variable {J : Type} [Fintype J] {F : J → Sc d}

lemma surface_sum (h : Geom Ω ρ n) (q : ∀ j, Integrable (F j) (vol Ω)) (r) :
    (∑ j, surf Ω ρ r (F j)) = surf Ω ρ r (fun x => ∑ j, F j x) := by
  unfold surf
  simp_rw [Finset.mul_sum]
  exact (integral_finsetSum _ (fun j _ => surf_wt_int h (q j) r)).symm

lemma dot2_sum (q : ∀ j, m2 (vol Ω) (F j)) (a : m2 (vol Ω) g) :
    (∑ j, dot2 Ω (F j) g) = dot2 Ω (fun x => ∑ j, F j x) g := by
  unfold dot2
  simp_rw [Finset.sum_mul]
  exact (integral_finsetSum _ (fun j _ => int_mul2 (q j) a)).symm
end
end

section
def middle (ρ : Sc d) (G : Block d) (W : Cube d) (i j : Fin d) (f : Sc d) : Sc d :=
  fun x => ∑ k, ∑ l, face ρ (G k l) f (W i l j) k x

def cellBulk (Ω : Set (Space d)) (G : Block d) (W : Cube d) (i j : Fin d) (b : Grad d) :=
  ∑ k, ∑ l, dot2 Ω (G k l * b k) (W i l j)
def cellErr (Ω : Set (Space d)) (G : Block d) (W : Cube d) (i j : Fin d) (f : Sc d) :=
  ∑ k, ∑ l, (dot2 Ω (pd k (G k l) * f) (W i l j) - dot2 Ω (pd j (G k l) * f) (W i l k))

variable {ρ f : Sc d} {n b : Grad d} {A G : Block d} {W : Cube d}

lemma middle_int (h : Geom Ω ρ n) (c : Cmat G) (u : Full Ω A W)
    (v : m2 (vol Ω) f) (i j) : Integrable (middle ρ G W i j f) (vol Ω) :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    face_i h (c k l) v ((u i l).dm j) k

lemma multi_swap (h : Geom Ω ρ n) (c : Cmat G) (u : Full Ω A W)
    (v : Sob Ω f b) (i j) :
    Tendsto (fun r => surf Ω ρ r (middle ρ G W i j f) -
      surf Ω ρ r (fun x => pd j ρ x * secondV G W i x * f x)) zplus
      (𝓝 (cellBulk Ω G W i j b + cellErr Ω G W i j f - dot2 Ω (secondV G W i) (b j))) := by
  have y := tendsto_finsetSum Finset.univ (fun k _ => tendsto_finsetSum Finset.univ
    (fun l _ => one_swap h (c k l) (u i l) v j k))
  have m (k l) := h.m.cm_mul (c k l).continuous ((u i l).dm k)
  have e : (∑ k, ∑ l, dot2 Ω (G k l * W i l k) (b j)) = dot2 Ω (secondV G W i) (b j) := by
    simp_rw [fun k => dot2_sum (m k) (v.dm j)]
    exact dot2_sum (fun k => memLp_finsetSum _ (fun l _ => m k l)) (v.dm j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,e] at y
  simp only [cellErr,Finset.sum_sub_distrib]
  apply y.congr
  intro r
  have a (k l t s) := face_i h (c k l) v.m ((u i l).dm t) s
  have z (k) := surface_sum h (fun l => a k l j k) r
  have w (k) := surface_sum h (fun l => a k l k j) r
  simp_rw [z,w]
  rw [surface_sum h (fun k => integrable_finsetSum _ (fun l _ => a k l j k)) r,
      surface_sum h (fun k => integrable_finsetSum _ (fun l _ => a k l k j)) r]
  congr 2
  funext x
  simp only [face,Pi.mul_apply,secondV,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
end

def nu (ρ : Sc d) (n : Grad d) := dotv (J ρ) n
def dirW (n : Grad d) (W : Cube d) : Block d := fun i j => dotv n (W i j)
def wall (ρ : Sc d) (n : Grad d) (P : Block d) (W : Cube d) : Sc d :=
  fun x => nu ρ n x * ∑ i, ∑ j, P i j x * dirW n W i j x

lemma nu_eq {ρ : Sc d} {n : Grad d} {x} (a : matched ρ n x) :
    nu ρ n x = Real.sqrt (sqv (J ρ) x) := by
  have y : dotv n n x = 1 := by simpa [sqv,sq,dotv] using a.1
  rw [nu,matched_dot a,y,mul_one]

lemma middle_match {ρ : Sc d} {n : Grad d} {x} (a : matched ρ n x) {W : Cube d}
    (hs : hessSymm W x) (K : ℝ) (i j) (f : Sc d) :
    middle ρ (metricG K n) W i j f x = nu ρ n x * (f x * dirW n W i j x) := by
  let H : Block d := fun i l => W i l j
  have y := normal_lead a H K i
  rw [nu_eq a]
  have e : dirW n W i j x = ax H n i x := by
    unfold dirW dotv ax
    exact Finset.sum_congr rfl (fun l _ => by
      change n l x * W i j l x = W i l j x * n l x
      rw [hs i j l,mul_comm])
  rw [e,mul_left_comm,← y]
  simp only [middle,face,Pi.mul_apply,ax,lead,J,H,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma single_wall {ρ f : Sc d} {n b : Grad d} {A G : Block d} {W : Cube d}
    (h : Geom Ω ρ n) (c : Cmat G) (u : Full Ω A W)
    (v : Sob Ω f b) (i j) {g : Grad d} (p : Sob Ω (secondV G W i) g) :
    Tendsto (fun r => surf Ω ρ r (middle ρ G W i j f)) zplus
      (𝓝 (cellBulk Ω G W i j b + cellErr Ω G W i j f + dot2 Ω (g j) f)) := by
  have e := (multi_swap h c u v i j).add (surf_pd h p v j)
  simp only [sub_add_cancel] at e
  convert e using 2
  ring

section
def densityE (G : Block d) (V W : Cube d) (x : Space d) :=
  ∑ i, ∑ j, ∑ k, ∑ l, G k l x * V i j k x * W i l j x

def errorE (Ω : Set (Space d)) (G P : Block d) (W : Cube d) :=
  ∑ i, ∑ j, cellErr Ω G W i j (P i j)

variable {ρ : Sc d} {n v : Grad d} {P A G B : Block d} {W V : Cube d} {K : ℝ}

lemma dens_int (m : Domain Ω) (c : Cmat G) (u : Full Ω A W) (w : Full Ω P V) :
    Integrable (densityE G V W) (vol Ω) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      int_mul2 (m.cm_mul (c k l).continuous ((w i j).dm k)) ((u i l).dm j)

lemma dens_sum (m : Domain Ω) (c : Cmat G) (u : Full Ω A W) (w : Full Ω P V) :
    (∫ x in Ω, densityE G V W x) = ∑ i, ∑ j, cellBulk Ω G W i j (V i j) := by
  have a (i j k l) : Integrable (fun x => G k l x * V i j k x * W i l j x) (vol Ω) :=
    int_mul2 (m.cm_mul (c k l).continuous ((w i j).dm k)) ((u i l).dm j)
  have b (i j k) := integrable_finsetSum Finset.univ (fun l _ => a i j k l)
  have p (i j) := integrable_finsetSum Finset.univ (fun k _ => b i j k)
  have q (i) := integrable_finsetSum Finset.univ (fun j _ => p i j)
  unfold densityE
  rw [integral_finsetSum _ (fun i _ => q i)]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum _ (fun j _ => p i j)]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_finsetSum _ (fun k _ => b i j k)]
  unfold cellBulk
  apply Finset.sum_congr rfl; intro k _
  rw [integral_finsetSum _ (fun l _ => a i j k l)]
  rfl

lemma wall_limit (h : Geom Ω ρ n) (hv : Sv Ω v A) (u : Full Ω A W) (w : Full Ω P V)
    (p : Sv Ω (secondV (metricG K n) W) B) :
    Tendsto (fun r => surf Ω ρ r (wall ρ n P W)) zplus
      (𝓝 ((∫ x in Ω, densityE (metricG K n) V W x) + errorE Ω (metricG K n) P W +
        adot Ω B P)) := by
  have c := metric_c1 h.c K
  have y := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    single_wall h c u (w i j) i j (p i)
  simp only [Finset.sum_add_distrib] at y
  rw [dens_sum h.m c u w]
  refine y.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,h.matching] with r hr hm
  have a (i j) := middle_int h c u (w.ma i j) i j
  simp_rw [fun i => surface_sum h (a i) r]
  rw [surface_sum h (fun i => integrable_finsetSum _ (fun j _ => a i j)) r]
  apply integral_congr_ae
  filter_upwards [h.m.ae,hess_symm h.m hv u] with x hx hs
  by_cases b : -ρ x ≤ 2*r
  · simp only [wall,Finset.mul_sum,middle_match (hm x ⟨hx,b⟩) hs]
  · rw [wt_zero hr (lt_of_not_ge b),zero_mul,zero_mul]
end

/-! ## Reduction to two wall estimates -/

section
variable {I : Type} (r : Run d I) {P : I → Block d} {V : I → Cube d}

lemma Major.sub {S f g : I → ℝ} (h : Major S f) (k : Major S g) :
    Major S (fun i => f i - g i) := by
  have y : Major S (fun i => -g i) := by simpa [Major] using k
  simp_rw [sub_eq_add_neg];exact h.add y

lemma Run.error (c : ∀ j k, LB r.Ω 1 (fun i => P i j k)) :
    Major r.scale (fun i => errorE r.Ω r.G (P i) (r.W i)) :=
  Major.sum fun j => Major.sum fun k => Major.sum fun l => Major.sum fun m =>
    (((c j k).coeff r.geo.m (r.dgc l m l).continuous).dot (r.lw j m k)).sub
      (((c j k).coeff r.geo.m (r.dgc l m k).continuous).dot (r.lw j m l))

lemma adot_sub {A B P : Block d} (ha : Ma Ω A) (hb : Ma Ω B) (hp : Ma Ω P) :
    adot Ω (A-B) P = adot Ω A P - adot Ω B P := by
  simp only [adot,Pi.sub_apply,vdot_sub (ha _) (hb _) (hp _),Finset.sum_sub_distrib]

lemma Run.dlow :
    ∃ R : I → Block d, (∀ i, Sv r.Ω (r.L i) (R i)) ∧
      ∀ j k, LB r.Ω r.scale (fun i => R i j k) := by
  choose a h b using fun j => (r.lower j).d
  exact ⟨fun i j => a j i,fun i j => h j i,b⟩

/- The same integration by parts is used for the linear and normalized stresses.
The volume term pairs the derivative of the stress with the Hessian in
the metric G. Subtract the upper bound on the signed wall contribution
before passing to an estimate uniform in the resolvent parameter. -/
lemma Run.energy_est (w : ∀ i, Full r.Ω (P i) (V i)) (c : ∀ j k, LB r.Ω 1 (fun i => P i j k))
    (E F : I → ℝ)
    (b : Mark r.scale (fun i z => surf r.Ω r.ρ z (wall r.ρ r.n (P i) (r.W i)) - F i))
    (q : ∃ C, 0 ≤ C ∧ ∀ i, E i + F i ≤ (∫ x in r.Ω, densityE r.G (V i) (r.W i) x) + C*r.scale i) :
    ∃ C, 0 ≤ C ∧ ∀ i, E i - C * r.scale i ≤ adot r.Ω (P i) (r.B i) := by
  obtain ⟨R,p,y⟩ := r.dlow
  have a (i) : Sv r.Ω (secondV r.G (r.W i)) (R i - r.B i) := by
    intro j
    have e := (r.good i).pde j
    exact ((p i j).sub ((r.good i).qsob j)).cg
      (e.mono fun x hx => by
        change r.L i j x - diffQ (r.t i) r.u (r.v i) j x = _
        rw [hx,Pi.sub_apply]
        exact sub_sub_cancel _ _)
      (fun _ => EventuallyEq.rfl)
  have t (i) := (wall_limit r.geo (r.good i).base.1.1 (r.good i).full (w i) (a i)).sub
    (tendsto_const_nhds (x:=F i))
  obtain ⟨C,hC,bc⟩ := b.out t
  obtain ⟨D,hD,bd⟩ := (r.error c).add (Major.sum (fun j => Major.sum
    (fun k => (y j k).dotR (c j k))))
  obtain ⟨M,hM,he⟩ := q
  refine ⟨C+D+M,by positivity,fun i => ?_⟩
  have e := (le_abs_self _).trans (bc i)
  simp only [Run.B] at e
  rw [adot_sub (p i).ma (r.good i).qsob.ma (w i).ma] at e
  have flip : adot r.Ω (P i) (r.B i) = adot r.Ω (r.B i) (P i) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => dot2_flip _ _
  rw [flip]
  have l : -(D*r.scale i) ≤ errorE r.Ω r.G (P i) (r.W i) + adot r.Ω (R i) (P i) :=
    (abs_le.mp (bd i)).1
  have t1 := he i
  simp only [Run.G] at l t1
  simp only [Run.B]
  linarith only [e,l,t1]
end

section
lemma dot2_ae {f g : Sc d} (e : f =ᵐ[vol Ω] g) (w : Sc d) :
    dot2 Ω f w = dot2 Ω g w :=
  integral_congr_ae (e.mono fun x hx => congrArg (· * w x) hx)

lemma bulk_lower {v n : Grad d} {A : Block d} {W : Cube d} {ρ : Sc d} {K : ℝ}
    (h : Geom Ω ρ n) (hk : 0 ≤ K) (hv : Sv Ω v A) (u : Full Ω A W) :
    height Ω W^2 ≤ ∫ x in Ω, densityE (metricG K n) W W x := by
  have c := metric_c1 h.c K
  rw [height_sq,dens_sum h.m c u u]
  unfold massW adot
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
    (pd_ax h.m c (metric_pd hk (fun x _ => h.le x)) (u i j).dm).trans_eq ?_)
  unfold vdot cellBulk
  rw [Finset.sum_comm (f:=fun k l => dot2 Ω (metricG K n k l * W i j k) (W i l j))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have e (k) := h.m.cm_mul (c k l).continuous ((u i j).dm k)
  rw [dot2_sum e ((u i l).dm j)]
  have s : metricG K n = adj (metricG K n) := by
    ext j k x;simp [adj,metricG,eq_comm];ring
  have y : ax (metricG K n) (W i j) l = fun x => ∑ k, (metricG K n k l * W i j k) x := by
    conv_lhs => rw [s]
    rfl
  rw [y,dot2_flip,dot2_flip _ (W i l j)]
  exact dot2_ae (sob_pd_comm h.m (hv i) (u i) j l) _

abbrev WallCost {I : Type} (r : Run d I) (P : I → Block d) (F : I → ℝ) :=
  Mark r.scale (fun i z => surf r.Ω r.ρ z (wall r.ρ r.n (P i) (r.W i)) - F i)

variable {I : Type} (r : Run d I)

lemma Run.linear (e : WallCost r r.A 0) :
    ∃ C, 0 ≤ C ∧ ∀ i, height r.Ω (r.W i)^2 - C * r.scale i ≤ adot r.Ω (r.A i) (r.B i) := by
  apply r.energy_est (fun i => (r.good i).full) r.la _ _ e
  exact ⟨0,le_rfl,fun i => by simpa using bulk_lower r.geo r.hk (r.good i).base.1.1 (r.good i).full⟩
end

section
def vf (v : Grad d) : Field d := fun x i => v i x
def bf (A : Block d) : Gradient d := fun x i j => A i j x
def stressB (t : ℝ) (A : Block d) : Block d := fun i j x => stress t (bf A x) i j

variable {v n u : Grad d} {A D : Block d} {W : Cube d} {K t : ℝ} {ρ : Sc d}

lemma prod_adot {B : Block d} (a : Ma Ω A) (b : Ma Ω B) :
    (∫ x in Ω, prod (bf A) (bf B) x) = adot Ω A B := (addot a b).symm

lemma Sv.toH1 (h : Sv Ω v A) : IsH1WithGradient Ω (vf v) (bf A) :=
  ⟨h.mv,fun i j => ⟨h.ma i j,(h i).der j⟩⟩

lemma Response.admissible (p : Response Ω ρ K t n u D v A W) :
    HasZeroDivergenceAndNormalTrace Ω (vf v) := by
  intro φ c _
  have w := sob_c1 p.geo.m (c1_of_sm c)
  have e : dot2 Ω (tr A) φ + vdot Ω v (J φ) = 0 := p.base.1.2 _ _ w
  rw [dot2_zero p.sol,zero_add,vdot_eq p.base.1.1.mv w.dm] at e
  exact e

lemma Response.second (p : Response Ω ρ K t n u D v A W) :
    SecondBound Ω (bf A) (height Ω W^2) := by
  intro i j k
  have a := p.full i j
  refine ⟨_,a.dm k,a.der k,?_⟩
  rw [height_sq]
  simpa only [dot2,sq] using sub_mass Ω W i j k

variable {I : Type} (r : Run d I)

def Run.st (i : I) := stressB (r.t i) (r.A i)

lemma Run.ls (j k) : LB r.Ω 1 (fun i => r.st i j k) := by
  have := r.geo.m.fin
  have a (i) : m2 (vol r.Ω) (r.st i j k) :=
    sq_stress (A:=bf (r.A i)) (r.good i).full.ma (r.good i).tm j k
  have e := r.geo.m.cm (continuous_const (y:=(1:ℝ)))
  refine lb_of a (Major.const (n2 (vol r.Ω) 1)) (fun i => n2_le (a i) e ?_)
  filter_upwards with x
  have b := (r.good i).tm
  have y := b.trans_le (eps_le_rad b.le (bf (r.A i) x))
  change |bf (r.A i) x j k / _| ≤ |(1:ℝ)|
  rw [abs_one,abs_div,abs_of_pos y,div_le_one y]
  exact (entry_bound _ _ _).trans (frob_le_rad _ _)

lemma Run.work_b (f : Field d) (h : ∀ j, m2 (vol r.Ω) (fun x => f x j)) :
    Major r.scale (fun i => ∫ x in r.Ω, work f (vf (r.H i)) x) := by
  have e := Major.sum fun j => (LB.const (h j)).dot (r.lh j)
  convert e using 1
  funext i
  unfold work
  rw [integral_finsetSum]
  · rfl
  · exact fun j _ => int_mul2 (h j) ((r.lh j).m i)
end

def StressGoal {I : Type} (r : Run d I) :=
  ∃ (V : I → Cube d) (F : I → ℝ), (∀ i, Full r.Ω (r.st i) (V i)) ∧ WallCost r r.st F ∧
    ∃ C, 0 ≤ C ∧ ∀ i, F i ≤ (∫ x in r.Ω, densityE r.G (V i) (r.W i) x) + C * r.scale i

def Criterion (d : ℕ) (K : ℝ) :=
  ∀ (I : Type) (r : Run d I), r.K = K → WallCost r r.A 0 ∧ StressGoal r

lemma estimates_of_criterion {K : ℝ} (hk : 0 ≤ K) (q : Criterion d K)
    (hc : IsC31Domain Ω) : ResolventEstimates Ω := by
  obtain ⟨ρ,n,h⟩ := geometry hc
  intro u D f hu hn hf
  let v₀ : Grad d := fun i x => u x i
  let A₀ : Block d := fun i j x => D x i j
  obtain ⟨ha,he⟩ := from_h1 hc hu hn
  obtain ⟨L,t₀,l,t,e⟩ := strong_linear h hk ha
  let I := {s : ℝ // 0 < s ∧ s ≤ min t₀ 1}
  choose v A W w a b using fun i : I => e i i.2.1 (le_trans i.2.2 (min_le_left _ _))
  let r : Run d I := ⟨Ω,ρ,n,K,v₀,A₀,Subtype.val,v,A,W,h,hk,
    fun i => ⟨h,hk,i.2.1,ha,he,w i,b i⟩,fun i => i.2.2.trans (min_le_right _ _),L,l,a⟩
  obtain ⟨wa,V,F,sv,wb,c,m,x⟩ := q I r rfl
  obtain ⟨α,y,p⟩ := r.linear wa
  obtain ⟨β,z,k⟩ := r.energy_est sv r.ls (fun _ => 0) F wb ⟨c,m,fun i => by simpa using x i⟩
  obtain ⟨γ,j,g⟩ := r.work_b f hf
  refine ⟨α+β+γ,min t₀ 1,by positivity,lt_min t one_pos,fun s hs hs' => ?_⟩
  let i : I := ⟨s,hs,hs'⟩
  have u' := r.good i
  have b' := u'.qsob
  have h' := u'.base.1.1
  refine ⟨vf (r.v i),vf (r.H i),bf (r.A i),bf (r.B i),height Ω (r.W i),h'.toH1,
    u'.admissible,b'.mv,b'.ma,?_,?_,u'.second,?_,?_,?_⟩
  · filter_upwards with x j
    exact (mul_inv_cancel_left₀ hs.ne' (u x j - r.v i j x)).symm
  · filter_upwards with x j k
    exact (mul_inv_cancel_left₀ hs.ne' (D x j k - r.A i j k x)).symm
  · rw [prod_adot h'.ma b'.ma]
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show α ≤ α + β + γ by linarith) (r.hn i)) _) (p i)
  · change -((α+β+γ)*r.scale i) ≤ ∫ x in r.Ω, prod (bf (r.st i)) (bf (r.B i)) x
    rw [prod_adot (sv i).ma b'.ma]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (show β ≤ α+β+γ by linarith) (r.hn i))) (by simpa only [zero_sub] using k i)
  · exact ((le_abs_self _).trans (g i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (r.hn i))

theorem complete_of_criterion
    (est : ∀ d, d = 2 ∨ d = 3 → ∃ K, 0 ≤ K ∧ Criterion d K) :

    ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin d, ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w := by
  apply complete_of_estimates
  intro d hd Ω hc
  obtain ⟨_,a,b⟩ := est d hd
  exact estimates_of_criterion a b hc

/-! ## Tangential integration by parts in the layer -/

section
variable {I J : Type} {S : I → ℝ} {ρ : Sc d} {n : Grad d} {u v : I → Sc d}

structure SB (Ω : Set (Space d)) (ρ : Sc d) (S : I → ℝ) (u : I → Sc d) : Prop where
  m : ∀ i, Integrable (u i) (vol Ω)
  t : Mark S (fun i r => surf Ω ρ r (u i))

lemma TL.prod (a : TL Ω ρ S u) (b : TL Ω ρ S v) (h : Geom Ω ρ n) :
    SB Ω ρ S (fun i => u i * v i) :=
  ⟨fun i => (a.m i).integrable_mul (b.m i),a.pair b h⟩

lemma SB.add (a : SB Ω ρ S u) (b : SB Ω ρ S v) (h : Geom Ω ρ n) :
    SB Ω ρ S (fun i => u i + v i) := by
  refine ⟨fun i => (a.m i).add (b.m i),(a.t.add b.t).cg fun i => Eventually.of_forall ?_⟩
  intro r
  simp only [surf,Pi.add_apply,mul_add,integral_add (surf_wt_int h (a.m i) r)
    (surf_wt_int h (b.m i) r)]

lemma SB.sub (a : SB Ω ρ S u) (b : SB Ω ρ S v) (h : Geom Ω ρ n) :
    SB Ω ρ S (fun i => u i - v i) :=
  ⟨fun i => (a.m i).sub (b.m i),(a.t.sub b.t).cg fun i =>
    Eventually.of_forall fun r => (surf_sub h (a.m i) (b.m i) r).symm⟩

lemma SB.sum [Fintype J] (h : Geom Ω ρ n) {a : J → I → Sc d}
    (b : ∀ j, SB Ω ρ S (a j)) : SB Ω ρ S (fun i x => ∑ j, a j i x) :=
  ⟨fun i => integrable_finsetSum _ (fun j _ => (b j).m i),
    (Mark.sum fun j => (b j).t).cg (fun i => Eventually.of_forall fun r =>
    surface_sum h (fun j => (b j).m i) r)⟩

lemma SB.cg (a : SB Ω ρ S u) (e : ∀ i, u i =ᵐ[vol Ω] v i) : SB Ω ρ S v :=
  ⟨fun i => (a.m i).congr (e i),a.t.cg (fun i => Eventually.of_forall fun r =>
    integral_congr_ae ((e i).mono fun x hx => congrArg (wt ρ r x * ·) hx))⟩

lemma SB.zero (s : ∀ i, 1 ≤ S i)
    (m : ∀ i, Integrable (u i) (vol Ω))
    (h : ∀ i, Tendsto (fun r => surf Ω ρ r (u i)) zplus (𝓝 0)) : SB Ω ρ S u :=
  ⟨m,Mark.zero s h⟩

lemma TL.add (a : TL Ω ρ S u) (b : TL Ω ρ S v) (h : Geom Ω ρ n) :
    TL Ω ρ S (fun i => u i + v i) := by
  refine ⟨fun i => (a.m i).add (b.m i),?_⟩
  simp only [add_mul,mul_add]
  exact ((((a.prod a h).add (b.prod a h) h).add ((a.prod b h).add (b.prod b h) h) h)).t

lemma TL.sub (a : TL Ω ρ S u) (b : TL Ω ρ S v) (h : Geom Ω ρ n) :
    TL Ω ρ S (fun i => u i - v i) := by
  refine ⟨fun i => (a.m i).sub (b.m i),?_⟩
  simp only [sub_mul,mul_sub]
  exact ((((a.prod a h).sub (b.prod a h) h).sub ((a.prod b h).sub (b.prod b h) h) h)).t

lemma TL.sum [Fintype J] (h : Geom Ω ρ n) {a : J → I → Sc d}
    (b : ∀ j, TL Ω ρ S (a j)) : TL Ω ρ S (fun i x => ∑ j, a j i x) := by
  refine ⟨fun i => memLp_finsetSum _ (fun j _ => (b j).m i),?_⟩
  have y := (SB.sum h fun j => SB.sum h fun k => (b j).prod (b k) h).t
  refine y.cg fun i => Eventually.of_forall fun r => integral_congr_ae (Eventually.of_forall ?_)
  intro x
  simp only [Pi.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
end

section
variable {I : Type} {S : I → ℝ} {ρ : Sc d} {n : Grad d} {u v : I → Sc d}

lemma TL.bmul (a : TL Ω ρ S u) (h : Geom Ω ρ n) {C : ℝ}
    (b : ∀ i, Bdd (vol Ω) (v i) C) : TL Ω ρ S (fun i => v i * u i) := by
  obtain ⟨M,hM,e⟩ := a.t
  refine ⟨fun i => (b i).mul (a.m i),C^2 * M,by positivity,fun i => ?_⟩
  filter_upwards [e i,eventually_mem_nhdsWithin] with r hr rp
  rw [mul_assoc (C^2) M]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hr) (sq_nonneg _))
  unfold surf
  rw [← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((surf_wt_int h ((a.m i).integrable_mul (a.m i)) r).const_mul _) ?_
  filter_upwards [(b i).b] with x hx
  simp only [Pi.mul_apply,Real.norm_eq_abs]
  rw [← sq,← sq,abs_mul,abs_of_nonneg (wt_nn rp ρ x),abs_of_nonneg (sq_nonneg _),mul_pow]
  have k := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at k
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (sq_nonneg (u i x)))
    (wt_nn rp ρ x)).trans_eq (by ring)

lemma TL.coeff (a : TL Ω ρ S u) (h : Geom Ω ρ n)
    {g : Sc d} (c : Continuous g) : TL Ω ρ S (fun i => g * u i) :=
  a.bmul (v:=fun _ => g) h (fun _ => (h.m.cb c).choose_spec)

lemma sb_dir (h : Geom Ω ρ n) (s : ∀ i, 1 ≤ S i)
    (a : ∀ i, Dir Ω ρ (u i)) (b : ∀ i, m2 (vol Ω) (u i)) (k : ∀ i, m2 (vol Ω) (v i)) :
    SB Ω ρ S (fun i => u i * v i) :=
  SB.zero s (fun i => (b i).integrable_mul (k i)) (fun i => (a i).pair h (b i) (k i))

lemma flat_zero (h : Geom Ω ρ n) (s : ∀ i, 1 ≤ S i)
    {A : I → Grad d} (a : ∀ i, Dir Ω ρ (u i)) (b : ∀ i, Sob Ω (u i) (A i))
    (k : ∀ i, H1 Ω (v i)) (j) :
    SB Ω ρ S (fun i => v i * dotv (TP n j) (A i)) := by
  refine SB.zero s (fun i => int_mul2 (k i).m
    (cm_ve h.m (fun l => (TP_c h.c j l).continuous) (b i).dm)) ?_
  intro i
  have w := (tang_project h j (k i).choose_spec).1
  have e := (flat_proj h j _).ibp h w (b i)
  have l := ((a i).pair h (b i).m (tr_m w.ma)).neg
  rw [neg_zero] at l
  apply l.congr'
  filter_upwards [e] with r hr
  rw [← hr,show dotv (times (TP n j) (v i)) (A i) = v i * dotv (TP n j) (A i) from
    funext (dotv_scaled _ _ _)]
end

section
def tangentRow (ρ : Sc d) (n : Grad d) (j : Fin d) : Grad d := fun k => nu ρ n * TP n j k
def cdiv (p : Grad d) : Sc d := fun x => ∑ k, pd k (p k) x

lemma trace_tder (p : Grad d) (g : Sc d) (b : Grad d) :
    tr (tder p g b) = dotv p b + cdiv p * g := by
  funext x
  simp [tr,tder,weighted,cdiv,dotv,Finset.sum_mul,Finset.sum_add_distrib]

lemma trow_dot (ρ : Sc d) (n : Grad d) (j) (v : Grad d) (x) :
    dotv (tangentRow ρ n j) v x = nu ρ n x * dotv (TP n j) v x := by
  simp [tangentRow,dotv,Finset.mul_sum,mul_assoc]

variable {ρ : Sc d} {n : Grad d}

lemma Geom.nu_c (h : Geom Ω ρ n) : C1 (nu ρ n) :=
  ContDiff.sum (s:=Finset.univ) fun i _ => (h.g1 i).mul (c1_of_c2 (h.c i))

lemma trow_c (h : Geom Ω ρ n) (j k) : C1 (tangentRow ρ n j k) :=
  h.nu_c.mul (c1_of_c2 (TP_c h.c j k))

lemma trow_flat (h : Geom Ω ρ n) (j) (g : Sc d) : Flat Ω ρ (times (tangentRow ρ n j) g) := by
  rw [show times (tangentRow ρ n j) g = times (TP n j) (nu ρ n*g) by
    ext k x;simp [times,tangentRow];ring]
  exact flat_proj h j _

variable {I : Type} {S : I → ℝ} {f g : I → Sc d} {a b : I → Grad d}

lemma flat_swap (h : Geom Ω ρ n) (u : ∀ i, Sob Ω (f i) (a i)) (v : ∀ i, Sob Ω (g i) (b i))
    (x : TL Ω ρ S f) (y : TL Ω ρ S g) (j) :
    SB Ω ρ S (fun i z => nu ρ n z * (g i z * dotv (TP n j) (a i) z +
      f i z * dotv (TP n j) (b i) z)) := by
  let p := tangentRow ρ n j
  have c : Continuous (cdiv p) := continuous_finsetSum _ fun k _ => pd_c1 (trow_c h j k) k
  let A := fun i => dotv (times p (g i)) (a i)
  let B := fun i => f i * tr (tder p (g i) (b i))
  let D := fun i => f i * (cdiv p * g i)
  have w (i) := times_sv h.domain (trow_c h j) (v i)
  have ma (i) : Integrable (A i) (vol Ω) := dotv_int (w i).mv (u i).dm
  have mb (i) : Integrable (B i) (vol Ω) := int_mul2 (u i).m (tr_m (w i).ma)
  have md : SB Ω ρ S D := x.prod (y.coeff h c) h
  have q : SB Ω ρ S (fun i => A i + B i) := by
    refine ⟨fun i => (ma i).add (mb i),0,le_rfl,fun i => ?_⟩
    filter_upwards [(trow_flat h j (g i)).ibp h (w i) (u i)] with r hr

    change surf Ω ρ r (A i) = -surf Ω ρ r (B i) at hr
    have e : surf Ω ρ r (A i + B i) = surf Ω ρ r (A i) + surf Ω ρ r (B i) := by
      simp only [surf,Pi.add_apply,mul_add,integral_add (surf_wt_int h (ma i) r)
        (surf_wt_int h (mb i) r)]
    rw [e,hr,neg_add_cancel,abs_zero,zero_mul]
  refine (q.sub md h).cg (fun i => Eventually.of_forall fun z => ?_)
  simp only [A,B,D,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,dotv_scaled,trace_tder,p,trow_dot]
  ring
end

section
def qc (n : Grad d) (A : Block d) := dotv n (ax A n)
def bc (n : Grad d) (A : Block d) := ax (TP n) (ax (adj A) n)
def rowD (n : Grad d) (A : Block d) (W : Cube d) : Block d :=
  fun i => projD n (A i) (W i)
def qcD (n : Grad d) (A : Block d) (W : Cube d) :=
  projD n (ax A n) (rowD n A W)
def slipD (n : Grad d) (A : Block d) (W : Cube d) :=
  rowD n A W - tder n (qc n A) (qcD n A W)
def bcD (n : Grad d) (A : Block d) (W : Cube d) : Block d :=
  fun i => projD (TP n i) (ax (adj A) n) (fun j => projD n (adj A j) (fun l => W l j))
def cv (n v : Grad d) := ax (TP n) (corr n v)
def cvD (n v : Grad d) (A : Block d) : Block d :=
  fun i => projD (TP n i) (corr n v) (fun j => projD (fun k => pd j (n k)) v A)

lemma slip_eq (n : Grad d) (A : Block d) : slip n A = ax A n - times n (qc n A) := by
  ext i x
  exact proj_apply n (ax A n) i x

lemma sideD_eq (n v : Grad d) (A : Block d) :
    sideD n v A = bc n A + cv n v := by
  ext i x
  simp [sideD,bc,cv,ax,projD_eq,adj,mul_add,Finset.sum_add_distrib,mul_comm]

variable {ρ : Sc d} {n v : Grad d} {A : Block d} {W : Cube d}

lemma Geom.nc (h : Geom Ω ρ n) (i) : C1 (n i) := c1_of_c2 (h.c i)

lemma Geom.tc (h : Geom Ω ρ n) : Cmat (TP n) := fun i j => c1_of_c2 (TP_c h.c i j)

lemma row_sob (h : Geom Ω ρ n) (u : Full Ω A W) : Sv Ω (ax A n) (rowD n A W) := by
  intro i
  change Sob Ω (dotv (A i) n) _
  rw [dotv_comm]
  exact normal_sob h (u i)

lemma qc_sob (h : Geom Ω ρ n) (u : Full Ω A W) : Sob Ω (qc n A) (qcD n A W) :=
  normal_sob h (row_sob h u)

lemma slip_sob (h : Geom Ω ρ n) (u : Full Ω A W) : Sv Ω (slip n A) (slipD n A W) := by
  rw [slip_eq]
  exact fun i => (row_sob h u i).sub (times_sv h.domain h.nc (qc_sob h u) i)

lemma bc_sob (h : Geom Ω ρ n) (u : Full Ω A W) : Sv Ω (bc n A) (bcD n A W) :=
  fun i => dotv_sob h.domain (h.tc i)
    (row_sob h (A:=adj A) (W:=fun j l => W l j) (fun j l => u l j))

lemma cv_sob (h : Geom Ω ρ n) (u : Sv Ω v A) : Sv Ω (cv n v) (cvD n v A) :=
  fun i => dotv_sob h.domain (h.tc i) (v:=corr n v)
    (fun j => dotv_sob h.domain (p:=fun k => pd j (n k))
      (fun k => pd_of_c2 (h.c k) j) u)

lemma sideD_sob (h : Geom Ω ρ n) (hv : Sv Ω v A) (u : Full Ω A W) :
    Sv Ω (sideD n v A) (bcD n A W + cvD n v A) := by
  rw [sideD_eq]
  exact fun i => (bc_sob h u i).add (cv_sob h hv i)
end

/-! ## Freezing the frame in the boundary integrals -/

def plane (W : Cube d) (j : Fin d) : Block d := fun i k => W i k j
def bgrad (n : Grad d) (V : Cube d) (a : Fin d) : Grad d :=
  fun j => bc n (plane V j) a
def brem (n : Grad d) (P : Block d) (a : Fin d) : Grad d :=
  fun j x => (∑ l, TP n a l x * corr n (adj P l) j x) +
    corr (TP n a) (ax (adj P) n) j x

lemma bcD_eq (n : Grad d) (P : Block d) (V : Cube d) (a) :
    bcD n P V a = bgrad n V a + brem n P a := by
  funext j x
  simp only [bcD,bgrad,brem,projD_eq,bc,plane,ax,adj,Pi.add_apply,mul_add,
    Finset.sum_add_distrib,add_assoc]
  simp [mul_comm]

lemma qc_transpose (n : Grad d) (A : Block d) : qc n (adj A) = qc n A := by
  ext x
  simp only [qc,dotv,ax,adj,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma bc_formula (n : Grad d) (A : Block d) (i) (x) :
    bc n A i x = (∑ j, n j x*A j i x) - qc n A x * n i x := by
  rw [bc,proj_apply,← qc_transpose]
  simp [qc,ax,adj,mul_comm]

lemma projH (n : Grad d) (A : Block d) (W : Cube d) {x : Space d} (hs : hessSymm W x) (i j) :
    dirW n W i j x =
      slipD n A W i j x + n i x*qcD n A W j x +
      (pd j (n i) x*qc n A x - corr n (A i) j x) := by
  simp only [slipD,rowD,tder,weighted,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,projD_eq]
  unfold dirW dotv
  have a : ∑ k, n k x * W i k j x = ∑ k, n k x * W i j k x :=
    Finset.sum_congr rfl fun k _ => by rw [hs i k j]
  rw [a];ring

def adjustP (n : Grad d) (P : Block d) : Block d :=
  fun i j => P i j - if i=j then qc n P else 0

def rframe (n : Grad d) (A : Block d) (i : Fin d) : Grad d :=
  fun j => pd j (n i) * qc n A - corr n (A i) j

lemma ap_n (n : Grad d) (P : Block d) (i) (x) :
    ∑ j, adjustP n P i j x * n j x = slip n P i x := by
  simp [adjustP,slip_eq,ax,times,mul_sub,mul_ite,ite_apply,Finset.sum_sub_distrib,mul_comm]

lemma nap (n : Grad d) (P : Block d) (j) (x) :
    ∑ i, adjustP n P i j x * n i x = bc n P j x := by
  rw [bc_formula]
  simp [adjustP,mul_sub,mul_ite,ite_apply,Finset.sum_sub_distrib,mul_comm]

lemma strip_trace (n : Grad d) (P H : Block d) (x) (ht : tr H x = 0) :
    ∑ i, ∑ j, P i j x * H i j x =
    (∑ i, slip n P i x * dotv n (H i) x) +
      ∑ i, ∑ j, adjustP n P i j x * dotv (TP n j) (H i) x := by
  have y (i) : ∑ j, adjustP n P i j x * dotv (TP n j) (H i) x =
      (∑ j, P i j x * H i j x) - qc n P x * H i i x -
      slip n P i x * dotv n (H i) x := by
    simp only [TP_dot,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,ap_n]
    simp [adjustP,sub_mul,ite_apply,ite_mul,Finset.sum_sub_distrib]
  simp_rw [y,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold tr at ht
  rw [ht]
  ring

lemma tangent_projH (n : Grad d) (A : Block d) (W : Cube d) {x} (hs : hessSymm W x) (i j) :
    dotv (TP n j) (dirW n W i) x =
      dotv (TP n j) (slipD n A W i) x +
      dotv (TP n j) (rframe n A i) x +
      n i x * dotv (TP n j) (qcD n A W) x := by
  simp only [dotv,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [projH n A W hs]
  simp only [rframe,Pi.sub_apply,Pi.mul_apply]
  ring

lemma wall_project (n : Grad d) (P A : Block d) (W : Cube d) {x} (hs : hessSymm W x)
    (ht : tr (dirW n W) x = 0) :
    ∑ i, ∑ j, P i j x * dirW n W i j x =
    (∑ i, slip n P i x * dotv n (dirW n W i) x) +
    (∑ i, ∑ j, adjustP n P i j x *
      (dotv (TP n j) (slipD n A W i) x + dotv (TP n j) (rframe n A i) x)) +
    ∑ j, bc n P j x * dotv (TP n j) (qcD n A W) x := by
  rw [strip_trace _ _ _ _ ht,add_assoc]
  congr 1
  have e (i j) : adjustP n P i j x * dotv (TP n j) (dirW n W i) x =
      adjustP n P i j x * (dotv (TP n j) (slipD n A W i) x + dotv (TP n j) (rframe n A i) x)
      + adjustP n P i j x * n i x * dotv (TP n j) (qcD n A W) x := by
    rw [tangent_projH n A W hs];ring
  simp_rw [e,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,nap]

section
lemma Response.trW {ρ : Sc d} {K t : ℝ} {n u v : Grad d} {A D : Block d} {W : Cube d}
    (p : Response Ω ρ K t n u D v A W) :
    ∀ᵐ x ∂vol Ω, ∀ k, ∑ i, W i i k x = 0 := by
  have a : Sob Ω (tr A) (0:Grad d) :=
    (Sob.zero Ω).cg p.sol.symm (fun _ => EventuallyEq.rfl)
  refine ae_all_iff.mpr (fun k => ?_)
  filter_upwards [sob_unique p.geo.m (tr_sob p.full) a k] with x hx
  simpa [dtr,Finset.sum_apply] using hx

lemma Response.trH {ρ : Sc d} {K t : ℝ} {n u v : Grad d} {A D : Block d} {W : Cube d}
    (p : Response Ω ρ K t n u D v A W) :
    ∀ᵐ x ∂vol Ω, tr (dirW n W) x = 0 := by
  filter_upwards [p.trW] with x hx
  unfold tr dirW dotv
  rw [Finset.sum_comm];simp [← Finset.mul_sum,hx]

structure WallField {I : Type} (r : Run d I) (P : I → Block d) (V : I → Cube d) : Prop where
  full : ∀ i, Full r.Ω (P i) (V i)
  tl : ∀ j k, TL r.Ω r.ρ r.scale (fun i => P i j k)
  dir : ∀ i j, Dir r.Ω r.ρ (slip r.n (P i) j)

variable {I : Type} {r : Run d I} {P : I → Block d} {V : I → Cube d}

lemma Run.fieldA (r : Run d I) : WallField r r.A r.W :=
  ⟨fun i => (r.good i).full,fun j k => (r.ha j k).trace r.one r.geo,
    fun i => slip_dir r.geo (r.good i).base (r.good i).full⟩

lemma WallField.row (w : WallField r P V) (j) : TL r.Ω r.ρ r.scale
    (fun i => ax (P i) r.n j) := by
  have e (i) : ax (P i) r.n j = dotv r.n (P i j) := dotv_comm _ _
  simp_rw [e]
  exact TL.sum r.geo fun k => (w.tl j k).coeff r.geo (r.geo.nc k).continuous

lemma WallField.q (w : WallField r P V) :
    TL r.Ω r.ρ r.scale (fun i => qc r.n (P i)) :=
  TL.sum r.geo fun j => (w.row j).coeff r.geo (r.geo.nc j).continuous

lemma WallField.b (w : WallField r P V) (j) :
    TL r.Ω r.ρ r.scale (fun i => bc r.n (P i) j) := by
  have e (i) : bc r.n (P i) j = dotv r.n (adj (P i) j) - r.n j * qc r.n (P i) := by
    ext x
    rw [bc_formula];simp [adj,dotv,mul_comm]
  simp_rw [e]
  exact (TL.sum r.geo fun k => (w.tl k j).coeff r.geo (r.geo.nc k).continuous).sub
    (w.q.coeff r.geo (r.geo.nc j).continuous) r.geo

lemma WallField.ap (w : WallField r P V) (j k) :
    TL r.Ω r.ρ r.scale (fun i => adjustP r.n (P i) j k) := by
  by_cases h : j=k
  · simp only [adjustP,if_pos h];exact (w.tl j k).sub w.q r.geo
  · simp only [adjustP,if_neg h,sub_zero];exact w.tl j k

lemma WallField.ap_h (w : WallField r P V) (j k) (i) :
    H1 r.Ω (adjustP r.n (P i) j k) := by
  by_cases h : j=k
  · rw [adjustP,if_pos h]
    exact (w.full i j k).h1.sub (qc_sob r.geo (w.full i)).h1
  · rw [adjustP,if_neg h,sub_zero];exact (w.full i j k).h1
end

section
variable {I : Type} {r : Run d I} {P : I → Block d} {V : I → Cube d} {a : I → Grad d}

lemma TL.dot (r : Run d I) (c : ∀ j, TL r.Ω r.ρ r.scale (fun i => a i j))
    {p : Grad d} (b : ∀ j, Continuous (p j)) :
    TL r.Ω r.ρ r.scale (fun i => dotv p (a i)) :=
  TL.sum r.geo (fun j => (c j).coeff r.geo (b j))

lemma TL.proj (r : Run d I) (c : ∀ j, TL r.Ω r.ρ r.scale (fun i => a i j)) (k) :
    TL r.Ω r.ρ r.scale (fun i => dotv (TP r.n k) (a i)) :=
  TL.dot r c (fun j => (r.geo.tc k j).continuous)

lemma Run.rframe_t (r : Run d I) (j k) :
    TL r.Ω r.ρ r.scale (fun i => rframe r.n (r.A i) j k) :=
  (r.fieldA.q.coeff r.geo (pd_c1 (r.geo.nc j) k)).sub
    (TL.sum r.geo fun l => (r.fieldA.tl j l).coeff r.geo (pd_c1 (r.geo.nc l) k)) r.geo

lemma WallField.brem_t (w : WallField r P V) (j k) :
    TL r.Ω r.ρ r.scale (fun i => brem r.n (P i) j k) := by
  have row (l) : TL r.Ω r.ρ r.scale (fun i => ax (adj (P i)) r.n l) := by
    have e (i) : ax (adj (P i)) r.n l = dotv r.n (adj (P i) l) := dotv_comm _ _
    simp_rw [e]
    exact TL.sum r.geo fun m => (w.tl m l).coeff r.geo (r.geo.nc m).continuous
  have c (l) : TL r.Ω r.ρ r.scale (fun i => corr r.n (adj (P i) l) k) :=
    TL.sum r.geo fun m => (w.tl m l).coeff r.geo (pd_c1 (r.geo.nc m) k)
  exact (TL.sum r.geo fun l => (c l).coeff r.geo (r.geo.tc j l).continuous).add
    (TL.sum r.geo fun l => (row l).coeff r.geo (pd_c1 (r.geo.tc j l) k)) r.geo

lemma Run.cv_t (r : Run d I) (j k) :
    TL r.Ω r.ρ r.scale (fun i => cvD r.n (r.v i) (r.A i) j k) := by
  have u (l) := (r.hv l).trace r.one r.geo
  have a (l) : TL r.Ω r.ρ r.scale (fun i => corr r.n (r.v i) l) :=
    TL.sum r.geo fun m => (u m).coeff r.geo (pd_c1 (r.geo.nc m) l)
  have b (l) : TL r.Ω r.ρ r.scale
      (fun i => projD (fun m => pd l (r.n m)) (r.v i) (r.A i) k) := by
    have e (i) : projD (fun m => pd l (r.n m)) (r.v i) (r.A i) k =
        fun x => (∑ m, pd l (r.n m) x * r.A i m k x) +
        corr (fun m => pd l (r.n m)) (r.v i) k x :=
      funext (projD_eq _ _ _ _)
    simp_rw [e]
    exact (TL.sum r.geo fun m => (r.fieldA.tl m k).coeff r.geo (pd_c1 (r.geo.nc m) l)).add
      (TL.sum r.geo fun m => (u m).coeff r.geo (pd_c1 (pd_of_c2 (r.geo.c m) l) k)) r.geo
  have y := (TL.sum r.geo fun l => (b l).coeff r.geo (r.geo.tc j l).continuous).add
    (TL.sum r.geo fun l => (a l).coeff r.geo (pd_c1 (r.geo.tc j l) k)) r.geo
  have e (i) : cvD r.n (r.v i) (r.A i) j k = fun x =>
      (∑ l, TP r.n j l x * projD (fun m => pd l (r.n m)) (r.v i) (r.A i) k x)
      + corr (TP r.n j) (corr r.n (r.v i)) k x :=
    funext fun x => projD_eq _ _ _ _ _
  simp_rw [e]
  exact y
end

/-! ## The linear wall estimate and reduction of the nonlinear term -/

section
variable {I : Type} {r : Run d I} {P : I → Block d} {V : I → Cube d} {a : I → Sc d}

lemma WallField.normal (w : WallField r P V) (j) :
    SB r.Ω r.ρ r.scale (fun i x => nu r.ρ r.n x *
      (slip r.n (P i) j x * dotv r.n (dirW r.n (r.W i) j) x)) := by
  have m (i) : m2 (vol r.Ω) (dotv r.n (dirW r.n (r.W i) j)) :=
    cm_ve r.geo.m (fun k => (r.geo.c k).continuous)
      (fun k => cm_ve r.geo.m (fun l => (r.geo.c l).continuous) ((r.good i).full j k).dm)
  exact (sb_dir r.geo r.one (fun i => w.dir i j)
    (fun i => (slip_sob r.geo (w.full i) j).m)
    (fun i => r.geo.m.cm_mul r.geo.nu_c.continuous (m i))).cg
      (fun _ => Eventually.of_forall fun _ => by simp only [Pi.mul_apply];ring)

lemma WallField.remainder (w : WallField r P V) (j k) :
    SB r.Ω r.ρ r.scale (fun i x => nu r.ρ r.n x * (adjustP r.n (P i) j k x *
      (dotv (TP r.n k) (slipD r.n (r.A i) (r.W i) j) x +
       dotv (TP r.n k) (rframe r.n (r.A i) j) x))) := by
  have u := flat_zero r.geo r.one
    (fun i => slip_dir r.geo (r.good i).base (r.good i).full j)
    (fun i => slip_sob r.geo (r.good i).full j)
    (fun i => (w.ap_h j k i).coeff r.geo.domain r.geo.nu_c) k
  have y := ((w.ap j k).coeff r.geo r.geo.nu_c.continuous).prod
    (TL.proj r (a:=fun i => rframe r.n (r.A i) j) (r.rframe_t j) k) r.geo
  exact (u.add y r.geo).cg (fun _ => Eventually.of_forall fun _ => by
    simp only [Pi.add_apply,Pi.mul_apply];ring)

lemma bgrad_bound (r : Run d I) (u : TL r.Ω r.ρ r.scale a) (v : ∀ i, H1 r.Ω (a i))
    (j k) : SB r.Ω r.ρ r.scale (fun i => a i * dotv (TP r.n j) (bgrad r.n (r.W i) k)) := by
  have b := flat_zero r.geo r.one
    (fun i => side_dir r.geo (r.good i).base.1 (r.good i).full.h k)
    (fun i => sideD_sob r.geo (r.good i).base.1.1 (r.good i).full k) v j
  have c := u.prod (TL.proj r (a:=fun i => brem r.n (r.A i) k)
    (r.fieldA.brem_t k) j) r.geo
  have g := u.prod (TL.proj r (a:=fun i => cvD r.n (r.v i) (r.A i) k) (r.cv_t k) j) r.geo
  refine ((b.sub c r.geo).sub g r.geo).cg (fun i => Eventually.of_forall fun x => ?_)
  have y (p q v : Grad d) : dotv p (q+v) x = dotv p q x + dotv p v x := by
    simp [dotv,mul_add,Finset.sum_add_distrib]
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,bcD_eq,y]
  ring
end

section
def qwall (ρ : Sc d) (n : Grad d) (A : Block d) (V : Cube d) (x : Space d) :=
  nu ρ n x * (qc n A x * ∑ j, dotv (TP n j) (bgrad n V j) x)

variable {I : Type} {r : Run d I} {P : I → Block d} {V : I → Cube d}

lemma WallField.part (w : WallField r P V) (j) :
    SB r.Ω r.ρ r.scale (fun i x => nu r.ρ r.n x *
      (bc r.n (P i) j x * dotv (TP r.n j) (qcD r.n (r.A i) (r.W i)) x +
      qc r.n (r.A i) x * dotv (TP r.n j) (bgrad r.n (V i) j) x)) := by
  have a := flat_swap r.geo (fun i => qc_sob r.geo (r.good i).full)
    (fun i => bc_sob r.geo (w.full i) j) r.fieldA.q (w.b j) j
  have y := (r.fieldA.q.coeff r.geo r.geo.nu_c.continuous).prod
    (TL.proj r (a:=fun i => brem r.n (P i) j) (w.brem_t j) j) r.geo
  refine (a.sub y r.geo).cg (fun i => Eventually.of_forall fun x => ?_)
  have e (p q v : Grad d) : dotv p (q+v) x = dotv p q x + dotv p v x := by
    simp [dotv,mul_add,Finset.sum_add_distrib]
  simp only [Pi.sub_apply,Pi.mul_apply,bcD_eq,e]
  ring

/- Use the slip trace to discard the tangential part of A n on the wall,
and the zero divergence to remove its normal derivative. Tangential
integration by parts leaves one term, qwall, with a derivative of the
normal row of the stress. -/
lemma WallField.reduce (w : WallField r P V) :
    SB r.Ω r.ρ r.scale (fun i => wall r.ρ r.n (P i) (r.W i) +
      qwall r.ρ r.n (r.A i) (V i)) := by
  have a := SB.sum r.geo w.normal
  have b := SB.sum r.geo (fun j => SB.sum r.geo (w.remainder j))
  have c := SB.sum r.geo w.part
  refine ((a.add b r.geo).add c r.geo).cg (fun i => ?_)
  filter_upwards [(r.good i).trH,hess_symm r.geo.m (r.good i).base.1.1
    (r.good i).full] with x ht hs
  simp only [Pi.add_apply,wall,qwall,wall_project r.n (P i) (r.A i) _ hs ht,
    ← Finset.mul_sum,Finset.sum_add_distrib]
  ring

lemma Run.linear_wall (r : Run d I) : WallCost r r.A 0 := by
  have h (i) := (qc_sob r.geo (r.good i).full).h1.coeff r.geo.domain r.geo.nu_c
  have b := SB.sum r.geo fun j => bgrad_bound r
    (r.fieldA.q.coeff r.geo r.geo.nu_c.continuous) h j j
  have k : SB r.Ω r.ρ r.scale (fun i => qwall r.ρ r.n (r.A i) (r.W i)) := by
    refine b.cg (fun i => Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,qwall,← Finset.mul_sum,mul_assoc]
  unfold WallCost
  simp only [Pi.zero_apply,sub_zero]
  simpa only [add_sub_cancel_right] using (r.fieldA.reduce.sub k r.geo).t
end

/-! ## Sobolev composition and the regularized constitutive law -/

section
variable {u f : Sc d} {U F : ℕ → Sc d} {C : ℝ}

lemma cvg_dom (a : ∀ k, m2 (vol Ω) (F k)) (b : m2 (vol Ω) f)
    (c : m2 (vol Ω) u) (e : ∀ k, ∀ᵐ x ∂vol Ω, |F k x - f x| ≤ |u x|)
    (l : ∀ᵐ x ∂vol Ω, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Cvg (vol Ω) F f := by
  have t : Tendsto (fun k => ∫ x in Ω, (F k x - f x)^2) atTop (𝓝 (∫ _ in Ω, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
      (fun k => ((a k).sub b).integrable_sq.1) c.integrable_sq
    · intro k
      filter_upwards [e k] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,Pi.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    · filter_upwards [l] with x hx
      simpa using (hx.sub_const (f x)).pow 2
  have y : Tendsto (fun k => n2 (vol Ω) (F k-f)^2) atTop (𝓝 0) := by
    simp_rw [fun k => n2_eq ((a k).sub b)]
    rw [integral_zero] at t
    exact t
  exact ⟨b,a,by simpa only [Real.sqrt_sq (n2_nn _ _),Real.sqrt_zero] using y.sqrt⟩

lemma cvg_mult (a : ∀ k, Bdd (vol Ω) (F k) C) (b : Bdd (vol Ω) f C)
    (l : ∀ᵐ x ∂vol Ω, Tendsto (fun k => F k x) atTop (𝓝 (f x))) (v : Cvg (vol Ω) U u) :
    Cvg (vol Ω) (fun k => F k * U k) (f*u) := by
  have y : Cvg (vol Ω) (fun k => F k*u) (f*u) := by
    refine cvg_dom (fun k => (a k).mul v.m) (b.mul v.m) (v.m.const_mul (C+C)) ?_ ?_
    · intro k
      filter_upwards [(a k).b,b.b] with x hx hy
      simp only [Pi.mul_apply,← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (((abs_sub _ _).trans (add_le_add hx hy)).trans (le_abs_self _)) (abs_nonneg _)
    · filter_upwards [l] with x hx
      exact hx.mul_const _
  have z : Cvg (vol Ω) (fun k => F k*(U k-u)) 0 := by
    refine ⟨MemLp.zero,fun k => (a k).mul ((v.seq k).sub v.m),?_⟩
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using v.lim.const_mul C : Tendsto (fun k => C*n2 (vol Ω) (U k-u)) atTop (𝓝 0))
      (fun _ => n2_nn _ _) (fun k => (a k).est ((v.seq k).sub v.m))
  simpa only [mul_sub,sub_add_cancel,zero_add] using z.add y
end

section
section
variable {E H J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : Space d → E} {a : Fin d → Space d → E}

def VS (Ω : Set (Space d)) (f : Space d → E) (a : Fin d → Space d → E) :=
  ∀ L : E →L[ℝ] ℝ, Sob Ω (L ∘ f) (fun j => L ∘ a j)

lemma VS.scalar {f : Sc d} {a : Grad d} (h : Sob Ω f a) : VS Ω f a := by
  intro L
  have e (t : ℝ) : L t = L 1 * t := by
    simpa only [smul_eq_mul,mul_one,mul_comm] using L.map_smul t (1:ℝ)
  convert h.smul (L 1) using 1 <;> first | rfl | (ext;exact e _)

lemma VS.prod {g : Space d → H} {b : Fin d → Space d → H}
    (u : VS Ω f a) (v : VS Ω g b) :
    VS Ω (fun x => (f x,g x)) (fun j x => (a j x,b j x)) := by
  intro L
  have t := (u (L.comp (.inl ℝ E H))).add (v (L.comp (.inr ℝ E H)))
  have e (x : E) (y : H) : L (x,y) = L (x,0) + L (0,y) := by rw [← map_add];simp
  convert t using 1 <;> first | rfl | (ext;exact e _ _)

lemma VS.pi [Fintype J] {f : Space d → J → E} {a : Fin d → Space d → J → E}
    (u : ∀ i, VS Ω (fun x => f x i) (fun j x => a j x i)) : VS Ω f a := by
  classical
  intro L
  let l := fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : J => E) i)
  have e (x : J → E) : L x = ∑ i, l i (x i) := by
    simp only [l,ContinuousLinearMap.comp_apply,← map_sum]
    congr 1;ext i;simp [Pi.single_apply]
  have y := Sob.sum (s:=Finset.univ) fun i => u i (l i)
  simp only [Function.comp_def,e]
  convert y using 1 <;> first | rfl | (ext; simp [Finset.sum_apply])

lemma VS.approx (h : VS Ω f a) (hc : IsC31Domain Ω) (l : E →L[ℝ] ℝ) :
    ∃ F : ℕ → Sc d, (∀ k, C1 (F k)) ∧
      (∀ j, Cvg (vol Ω) (fun k => pd j (F k)) (l ∘ a j)) ∧
      ∀ᵐ x ∂vol Ω, Tendsto (fun k => F k x) atTop (𝓝 (l (f x))) := by
  obtain ⟨F,c,_,v,dv⟩ := (h l).seq hc
  obtain ⟨s,hs,t⟩ := v.inMeasure.exists_seq_tendsto_ae
  exact ⟨fun k => F (s k),fun k => c1_of_sm (c _),fun j => (dv j).comp hs.tendsto_atTop,t⟩
end
end

section
section
variable {E : Type} [NormedAddCommGroup E]
  {f : Space d → E} {U : ℕ → Space d → E} {u : Sc d} {F : ℕ → Sc d}
  {g : E → ℝ} {C : ℝ}

lemma composed_bdd (c : Continuous g) (b : ∀ x, |g x| ≤ C) (e : ∀ k, Continuous (U k))
    (l : ∀ᵐ x ∂vol Ω, Tendsto (fun k => U k x) atTop (𝓝 (f x))) :
    (∀ k, Bdd (vol Ω) (g ∘ U k) C) ∧ Bdd (vol Ω) (g ∘ f) C ∧
    ∀ᵐ x ∂vol Ω, Tendsto (fun k => g (U k x)) atTop (𝓝 (g (f x))) := by
  have z := (abs_nonneg _).trans (b 0)
  have a (k) := (c.comp (e k)).aestronglyMeasurable (μ:=vol Ω)
  have y := l.mono (fun x hx => (c.tendsto (f x)).comp hx)
  exact ⟨fun k => ⟨z,a k,Eventually.of_forall fun _ => b _⟩,
    ⟨z,aestronglyMeasurable_of_tendsto_ae atTop a y,Eventually.of_forall fun _ => b _⟩,y⟩

lemma composed_cvg (m : Domain Ω) (c : Continuous g) (b : ∀ x, |g x| ≤ C)
    (e : ∀ k, Continuous (U k))
    (l : ∀ᵐ x ∂vol Ω, Tendsto (fun k => U k x) atTop (𝓝 (f x))) :
    Cvg (vol Ω) (fun k => g ∘ U k) (g ∘ f) := by
  obtain ⟨a,w,y⟩ := composed_bdd c b e l
  have := m.fin
  refine cvg_dom (fun k => MemLp.of_bound (a k).m C (a k).b)
    (MemLp.of_bound w.m C w.b) (m.cm (continuous_const (y:=C+C))) ?_ y
  exact fun _ => Eventually.of_forall fun _ =>
    ((abs_sub _ _).trans (add_le_add (b _) (b _))).trans (le_abs_self _)

lemma composed_dcvg (c : Continuous g) (b : ∀ x, |g x| ≤ C)
    (e : ∀ k, Continuous (U k))
    (l : ∀ᵐ x ∂vol Ω, Tendsto (fun k => U k x) atTop (𝓝 (f x))) (p : Cvg (vol Ω) F u) :
    Cvg (vol Ω) (fun k => (g ∘ U k) * F k) ((g ∘ f) * u) := by
  obtain ⟨a,w,y⟩ := composed_bdd c b e l
  exact cvg_mult a w y p

variable [NormedSpace ℝ E]

lemma expand_grad {J : Type} [Fintype J] (P : J → E) {b : J → Sc d}
    (hb : ∀ i, C1 (b i)) (hc : ContDiff ℝ 1 g) (j : Fin d) (x : Space d) :
    pd j (g ∘ fun x => ∑ i, b i x • P i) x =
      ∑ i, fderiv ℝ g (∑ k, b k x • P k) (P i) * pd j (b i) x := by
  have de := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => ((cd_c1 (hb i) x).hasFDerivAt.smul_const (P i)))
  have z := (hc.differentiable one_ne_zero _).hasFDerivAt.comp
    (f:=fun x => ∑ i, b i x • P i) x de
  unfold pd coordinateDerivative
  rw [z.fderiv,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
  simp [ContinuousLinearMap.smulRight_apply,mul_comm]
end
end

section
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Space d → E} {a : Fin d → Space d → E} {g : E → ℝ}

lemma VS.comp_b (u : VS Ω f a) (h : IsC31Domain Ω) (c : ContDiff ℝ 1 g)
    {C : ℝ} (b : ∀ x, |g x| ≤ C)
    (w : ∀ v, ∃ M, ∀ x, |fderiv ℝ g x v| ≤ M) :
    Sob Ω (g ∘ f) (fun j x => fderiv ℝ g (f x) (a j x)) := by
  let p := Module.finBasis ℝ E
  let e (i) := (p.coord i).toContinuousLinearMap
  choose H hH l y using fun i => u.approx h (e i)
  let U := fun k x => ∑ i, H i k x • p i
  have z (k) : ContDiff ℝ 1 (U k) :=
    ContDiff.sum (s:=Finset.univ) fun i _ => (hH i k).smul contDiff_const
  have lU : ∀ᵐ x ∂vol Ω, Tendsto (fun k => U k x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.mpr y] with x hx
    have a := tendsto_finsetSum Finset.univ fun i _ => (hx i).smul_const (p i)
    rw [show (∑ i, e i (f x) • p i) = f x from p.sum_repr _] at a
    exact a
  have m := Domain.ofC h
  have hq := composed_cvg m c.continuous b (fun k => (z k).continuous) lU
  refine sob_limit m (fun k => sob_c1 m (c.comp (z k))) hq ?_
  intro j
  have p1 (i) := composed_dcvg
    ((c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=p i)))
    (w (p i)).choose_spec (fun k => (z k).continuous) lU (l i j)
  have q := Cvg.sum p1
  have e1 (k) : J (g ∘ U k) j = fun x =>
      ∑ i, fderiv ℝ g (U k x) (p i) * pd j (H i k) x :=
    funext (expand_grad p (fun i => hH i k) c j)
  have e2 (x) : fderiv ℝ g (f x) (a j x) = ∑ i, fderiv ℝ g (f x) (p i) * e i (a j x) := by
    conv_lhs => rw [← p.sum_repr (a j x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
  simp_rw [e1,e2]
  exact q
end
end

section
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Space d → E} {a : Fin d → Space d → E} {g : E → ℝ}

lemma VS.comp_of_bounded (u : VS Ω f a) (h : IsC31Domain Ω) (c : ContDiff ℝ 1 g)
    {C : ℝ} (b : ∀ x, ‖f x‖ ≤ C) :
    Sob Ω (g ∘ f) (fun j x => fderiv ℝ g (f x) (a j x)) := by
  let χ : ContDiffBump (0:E) := ⟨|C|+1,|C|+2,by positivity,by linarith⟩
  have z : HasCompactSupport ((⇑χ) * g) := χ.hasCompactSupport.mul_right
  have d : ContDiff ℝ 1 ((⇑χ) * g) := χ.contDiff.mul c
  obtain ⟨M,m⟩ := z.exists_bound_of_continuous d.continuous
  have v := u.comp_b h d (C:=M) m (fun x =>
    (z.fderiv_apply ℝ x).exists_bound_of_continuous
      ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have e (x) : (⇑χ) * g =ᶠ[𝓝 (f x)] g := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x:=f x) (by
      rw [Metric.mem_ball,dist_zero_right]
      exact ((b x).trans (le_abs_self _)).trans_lt (lt_add_one _))] with y hy
    simp [hy]
  exact v.cg (Eventually.of_forall fun x => (e x).eq_of_nhds)
    (fun j => Eventually.of_forall fun x => by simp only [(e x).fderiv_eq])

lemma cont_image_bound (c : Continuous g) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖z‖ ≤ M → |g z| ≤ C := by
  obtain ⟨a,h⟩ := (isCompact_closedBall (0:E) M).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|a|,abs_nonneg _,fun z hz => (h z (by
    rw [Metric.mem_closedBall,dist_zero_right];exact hz)).trans (le_abs_self _)⟩

lemma d_at_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (c : ContDiff ℝ 1 f) (x y : F) :
    HasDerivAt (fun t : ℝ => f (x + t • y)) (fderiv ℝ f x y) 0 := by
  have a : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have k := (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    (f:=fun t : ℝ => x + t • y) _ a
  simp only [zero_smul,add_zero] at k
  exact k
end
end

section
def tailR (t : ℝ) (A : Mat d) := t / rad t A
def ds (t : ℝ) (A H : Mat d) : Mat d :=
  fun i j => (H i j - stress t A i j * pair (stress t A) H) / rad t A
def dtail (t : ℝ) (A H : Mat d) := -(tailR t A * pair (stress t A) H) / rad t A

variable {t s : ℝ} {B : ℝ → Mat d} {H : Mat d}

lemma rad_pos (ht : 0 < t) (A : Mat d) : 0 < rad t A := ht.trans_le (eps_le_rad ht.le A)

lemma rad_eq (t : ℝ) (A : Mat d) : rad t A ^ 2 = pair A A + t^2 :=
  Real.sq_sqrt (add_nonneg (pair_pos _) (sq_nonneg _))

lemma stress_abs (ht : 0 < t) (A : Mat d) (i j) : |stress t A i j| ≤ 1 := by
  rw [stress,abs_div,abs_of_pos (rad_pos ht A),div_le_one (rad_pos ht A)]
  exact (entry_bound A i j).trans (frob_le_rad _ _)

lemma tail_abs (ht : 0 < t) (A : Mat d) : |tailR t A| ≤ 1 := by
  rw [tailR,abs_div,abs_of_pos (rad_pos ht A),abs_of_pos ht,div_le_one (rad_pos ht A)]
  exact eps_le_rad ht.le A

lemma stress_pair_abs (ht : 0 < t) (A H : Mat d) :
    |pair (stress t A) H| ≤ frobeniusNorm H := by
  refine abs_le.mpr ⟨?_,stress_le ht _ _⟩
  have k := stress_le ht A (-H)
  simp only [pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,frobeniusNorm,neg_sq] at k
  exact neg_le.mp k

lemma rad_c (ht : 0 < t) : ContDiff ℝ 1 (rad (d:=d) t) := by
  unfold rad pair
  exact ContDiff.sqrt (by fun_prop) fun A =>
    (add_pos_of_nonneg_of_pos (pair_pos A) (sq_pos_of_pos ht)).ne'

lemma stress_c (ht : 0 < t) (i j : Fin d) : ContDiff ℝ 1 (fun A : Mat d => stress t A i j) :=
  ContDiff.div (by fun_prop) (rad_c ht) (fun A => (rad_pos ht A).ne')

lemma tail_c (ht : 0 < t) : ContDiff ℝ 1 (tailR (d:=d) t) :=
  contDiff_const.div (rad_c ht) (fun A => (rad_pos ht A).ne')

lemma rad_der (ht : 0 < t) (h : HasDerivAt B H s) :
    HasDerivAt (fun y => rad t (B y)) (pair (stress t (B s)) H) s := by
  have k (i j) := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  have p : HasDerivAt (fun y => pair (B y) (B y)) (2 * pair (B s) H) s := by
    unfold pair
    simp only [Finset.mul_sum]
    have a := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (k i j).mul (k i j)
    convert a using 1 <;> try rfl
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [pair_stress,show pair (B s) H / rad t (B s) =
    (2*pair (B s) H)/(2*rad t (B s)) by ring]
  exact (p.add_const (t^2)).sqrt (add_pos_of_nonneg_of_pos (pair_pos _) (sq_pos_of_pos ht)).ne'

lemma ds_der (ht : 0 < t) (h : HasDerivAt B H s) :
    HasDerivAt (fun y => stress t (B y)) (ds t (B s) H) s := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  have k := (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).div (rad_der ht h) (rad_pos ht _).ne'
  convert k using 1 <;> try rfl
  simp only [ds,stress]
  have z := rad_pos ht (B s)
  field_simp

lemma tail_der (ht : 0 < t) (h : HasDerivAt B H s) :
    HasDerivAt (fun y => tailR t (B y)) (dtail t (B s) H) s := by
  convert (hasDerivAt_const s t).div (rad_der ht h) (rad_pos ht _).ne' using 1 <;> try rfl
  unfold dtail tailR
  ring
end

section
lemma line_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)

variable {A : Block d} {W : Cube d} {t : ℝ}

lemma ds_fd (ht : 0 < t) (B H : Mat d) (i j) :
    fderiv ℝ (fun A : Mat d => stress t A i j) B H = ds t B H i j := by
  have e := ds_der ht (line_d B H)
  simp only [zero_smul,add_zero] at e
  exact (d_at_zero _ (stress_c ht i j) B H).unique
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp e i) j)

lemma tail_fd (ht : 0 < t) (B H : Mat d) :
    fderiv ℝ (tailR t) B H = dtail t B H := by
  have e := tail_der ht (line_d B H)
  simp only [zero_smul,add_zero] at e
  exact (d_at_zero _ (tail_c ht) B H).unique e

lemma ds_bound (ht : 0 < t) (B H : Mat d) (i j) :
    |ds t B H i j| ≤ (frobeniusNorm H + frobeniusNorm H) / t := by
  have a := stress_abs ht B i j
  rw [ds,abs_div,abs_of_pos (rad_pos ht _)]
  refine div_le_div₀ (by unfold frobeniusNorm;positivity) ?_ ht (eps_le_rad ht.le _)
  refine (abs_sub _ _).trans (add_le_add (entry_bound _ _ _) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans (stress_pair_abs ht _ _)

def stressGrad (t : ℝ) (A : Block d) (W : Cube d) : Cube d :=
  fun i j k x => ds t (bf A x) (bf (plane W k) x) i j

lemma Full.vs (u : Full Ω A W) : VS Ω (bf A) (fun k => bf (plane W k)) :=
  VS.pi fun i => VS.pi fun j => VS.scalar (u i j)

lemma stress_full (ht : 0 < t) (hc : IsC31Domain Ω) (u : Full Ω A W) :
    Full Ω (stressB t A) (stressGrad t A W) := by
  intro i j
  have q := u.vs.comp_b hc (stress_c ht i j) (C:=1) (fun B => stress_abs ht B i j)
    (fun H => ⟨_,fun B => by rw [ds_fd ht];exact ds_bound ht B H i j⟩)
  simp only [ds_fd ht] at q
  exact q

lemma tail_sob (ht : 0 < t) (hc : IsC31Domain Ω) (u : Full Ω A W) :
    Sob Ω (tailR t ∘ bf A) (fun k x => dtail t (bf A x) (bf (plane W k) x)) := by
  have b (H : Mat d) : ∃ M, ∀ B, |fderiv ℝ (tailR t) B H| ≤ M := by
    refine ⟨frobeniusNorm H / t, fun B => ?_⟩
    rw [tail_fd ht,dtail,abs_div,abs_of_pos (rad_pos ht _),abs_neg,abs_mul]
    exact div_le_div₀ (Real.sqrt_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (tail_abs ht B)).trans
      (stress_pair_abs ht B H)) ht (eps_le_rad ht.le _)
  have q := u.vs.comp_b hc (tail_c ht) (tail_abs ht) b
  simp only [tail_fd ht] at q
  exact q
end

section
lemma Dir.bmul {f g ρ : Sc d} {n : Grad d} {C : ℝ} {a : Grad d}
    (hf : Dir Ω ρ f) (h : Geom Ω ρ n) (u : m2 (vol Ω) f)
    (p : Sob Ω g a) (w : ∀ x, |g x| ≤ C*|f x|) :
    Dir Ω ρ g := by
  have t := (hf.const_mul (C^2))
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun r => layerSize_nn _ _ _ r) (fun r => ?_)
  rw [layerSize,layerSize,mul_left_comm (C^2),← integral_const_mul (C^2)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (h.strip_int p.m r) ((h.strip_int u r).const_mul _) fun x => ?_) (sq_nonneg _)
  by_cases k : x ∈ layer Ω ρ r
  · simp only [strip,indicator_of_mem k]
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (w x) 2
  · simp [strip,k]

lemma stress_slip {t : ℝ} (ht : 0 < t) (A : Block d) (n : Grad d) (i x) :
    |slip n (stressB t A) i x| ≤ t⁻¹ * |slip n A i x| := by
  have e : slip n (stressB t A) i x = slip n A i x / rad t (bf A x) := by
    simp only [slip,ax,stressB,stress,bf,← mul_div_assoc,div_mul_eq_mul_div,← Finset.sum_div]
  rw [e,abs_div,abs_of_pos (rad_pos ht _),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) ht (eps_le_rad ht.le _)

variable {I : Type} (r : Run d I)

def Run.V (i : I) := stressGrad (r.t i) (r.A i) (r.W i)

lemma Run.stF (i) : Full r.Ω (r.st i) (r.V i) :=
  stress_full (r.good i).tm r.geo.domain (r.good i).full

lemma Run.stTL (j k) : TL r.Ω r.ρ r.scale (fun i => r.st i j k) := by
  have a := (HS.const (f:=1) r.geo.m r.one contDiff_const).trace r.one r.geo
  have b (i) : Bdd (vol r.Ω) (r.st i j k) 1 :=
    ⟨zero_le_one,((r.ls j k).m i).1,Eventually.of_forall fun x =>
      stress_abs (r.good i).tm _ j k⟩
  simpa only [mul_one] using a.bmul r.geo b

lemma Run.fieldS : WallField r r.st r.V :=
  ⟨r.stF,r.stTL,fun i j => (r.fieldA.dir i j).bmul r.geo (slip_sob r.geo (r.good i).full j).m
    (slip_sob r.geo (r.stF i) j) (stress_slip (r.good i).tm _ _ j)⟩
end

/-! ## Compact state variables and frame localization -/

section
abbrev Row (d : ℕ) := Fin d → ℝ
abbrev Datum (d : ℕ) := Row d × Mat d × ℝ

def state (t : ℝ) (n : Row d) (A : Mat d) : Datum d := (n,stress t A,tailR t A)
def stepZ (t : ℝ) (A H : Mat d) : Datum d := (0,ds t A H,dtail t A H)
def posZ (t : ℝ) (n : Grad d) (A : Block d) (x : Space d) :=
  state t (vf n x) (bf A x)
def basisW (W : Cube d) (x : Space d) (k) := bf (plane W k) x
def moveZ (n : Grad d) (k : Fin d) (x : Space d) : Datum d := (fun j => pd k (n j) x,0,0)
def gradZ (t : ℝ) (n : Grad d) (A : Block d) (W : Cube d) (k) (x : Space d) :=
  moveZ n k x + stepZ t (bf A x) (basisW W x k)

lemma stepZ_der {t : ℝ} (ht : 0 < t) (n : Row d) (A H : Mat d) :
    HasDerivAt (fun s : ℝ => state t n (A + s • H)) (stepZ t A H) 0 := by
  have e := ds_der ht (line_d A H)
  have k := tail_der ht (line_d A H)
  simp only [zero_smul,add_zero] at e k
  exact (hasDerivAt_const _ _).prodMk (e.prodMk k)

variable {ρ : Sc d} {t : ℝ} {n : Grad d} {A : Block d} {W : Cube d}

lemma state_vs (ht : 0 < t) (h : Geom Ω ρ n) (u : Full Ω A W) :
    VS Ω (posZ t n A) (gradZ t n A W) := by
  have f := (stress_full ht h.domain u).vs
  have g : VS Ω (vf n) (fun k x j => pd k (n j) x) :=
    VS.pi fun j => VS.scalar (sob_c1 h.m (h.nc j))
  have e (k x) : gradZ t n A W k x =
      ((fun j => pd k (n j) x),ds t (bf A x) (basisW W x k),dtail t (bf A x) (basisW W x k)) :=
    by simp [gradZ,moveZ,stepZ]
  rw [show gradZ t n A W = _ from funext (fun k => funext (e k))]
  exact g.prod (f.prod (VS.scalar (tail_sob ht h.domain u)))

lemma state_bound (ht : 0 < t) (h : Geom Ω ρ n) (A : Block d) (x) :
    ‖posZ t n A x‖ ≤ 1 := by
  rw [posZ,state,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => stress_abs ht _ _ _,tail_abs ht _⟩
  have e := (Finset.single_le_sum (f:=fun k => n k x ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (h.le x)
  rw [Real.norm_eq_abs,abs_le]
  change -1 ≤ n i x ∧ n i x ≤ 1
  constructor <;> nlinarith
end

section
variable {I : Type} (r : Run d I)

abbrev Run.Z (i) := posZ (r.t i) r.n (r.A i)
abbrev Run.DZ (i) := gradZ (r.t i) r.n (r.A i) (r.W i)

lemma Run.zle (i x) : ‖r.Z i x‖ ≤ 1 := state_bound (r.good i).tm r.geo _ x
lemma Run.zcomp {g : Datum d → ℝ} (h : ContDiff ℝ 1 g) (i) :
    Sob r.Ω (g ∘ r.Z i) (fun j x => fderiv ℝ g (r.Z i x) (r.DZ i j x)) :=
  (state_vs (r.good i).tm r.geo (r.good i).full).comp_of_bounded
    r.geo.domain h (r.zle i)
lemma Run.zb {g : Datum d → ℝ} (h : ContDiff ℝ 1 g) :
    ∃ C, ∀ i, Bdd (vol r.Ω) (g ∘ r.Z i) C := by
  obtain ⟨C,c,b⟩ := cont_image_bound h.continuous 1
  exact ⟨C,fun i => ⟨c,(r.zcomp h i).m.1,Eventually.of_forall fun x => b _ (r.zle i x)⟩⟩
lemma Run.ztl {g : Datum d → ℝ} (h : ContDiff ℝ 1 g) :
    TL r.Ω r.ρ r.scale (fun i => g ∘ r.Z i) := by
  have a := (HS.const (f:=1) r.geo.m r.one contDiff_const).trace r.one r.geo
  simpa only [mul_one] using a.bmul r.geo (r.zb h).choose_spec

def adjustWall (g : Fin d → Fin d → Datum d → ℝ) (n : Grad d)
    (z : Space d → Datum d) (W : Cube d) (x : Space d) :=
  ∑ j, ∑ k, g j k (z x) * dotv (TP n j) (bgrad n W k) x

lemma Run.adjustB {g : Fin d → Fin d → Datum d → ℝ} (h : ∀ j k, ContDiff ℝ 1 (g j k)) :
    SB r.Ω r.ρ r.scale
      (fun i => nu r.ρ r.n * adjustWall g r.n (r.Z i) (r.W i)) := by
  have q (j k) := bgrad_bound r
    ((r.ztl (h j k)).coeff r.geo r.geo.nu_c.continuous)
    (fun i => ((r.zcomp (h j k) i).coeff r.geo.domain r.geo.nu_c).h1) j k
  refine (SB.sum r.geo fun j => SB.sum r.geo (q j)).cg
    (fun i => Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,adjustWall,Finset.mul_sum,mul_assoc]
end

structure FrameCut (Ω : Set (Space d)) (n : Grad d) (θ : Sc d) : Prop where
  c : C1 θ
  bd : ∀ x, θ x ∈ Icc (0:ℝ) 1
  localize : ∀ x, θ x ≠ 0 → sqv n x = 1
  cover : Near Ω (fun x => θ x = 1)

lemma Geom.frame {ρ : Sc d} {n : Grad d} (h : Geom Ω ρ n) :
    ∃ θ, FrameCut Ω n θ := by
  have hK := h.m.bd.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s:=Ω))
  obtain ⟨θ,ct,e,s⟩ := cutoff_on _ (interior {x | sqv n x = 1}) hK isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr ((h.near x hx).mono fun _ a => a.2.1))
  refine ⟨Real.smoothTransition ∘ θ,(sm_t.comp ct).of_le (by simp),
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro x hx
    have a : x ∈ tsupport θ := subset_tsupport _ (fun h' => hx
      (Real.smoothTransition.zero_of_nonpos (le_of_eq h')))
    exact interior_subset (s:={x | sqv n x = 1}) (s a)
  · intro x hx
    filter_upwards [e x hx] with y hy
    exact Real.smoothTransition.one_of_one_le (ge_of_eq hy)

/-! ## A sufficient pointwise flux inequality -/

abbrev JetW (d : ℕ) := Fin d → Mat d
def frameOK (n : Row d) : Prop := ∑ i, (n i)^2 = 1
def jetOK (W : JetW d) : Prop :=
  (∀ i j k, W j i k = W k i j) ∧ (∀ j, ∑ i, W j i i = 0)
def tp (n : Row d) : Mat d := fun i j => (if i=j then 1 else 0) - n i*n j
def gm (K : ℝ) (n : Row d) : Mat d :=
  fun i j => (if i=j then 1+K else 0) - K*n i*n j
def mulR (A : Mat d) (v : Row d) : Row d := fun i => ∑ j, A i j * v j
def tran (A : Mat d) : Mat d := fun i j => A j i
def qval (n : Row d) (A : Mat d) := ∑ i, n i * mulR A n i
def brow (n : Row d) (A : Mat d) := mulR (tp n) (mulR (tran A) n)
def srow (n : Row d) (A : Mat d) := mulR (tp n) (mulR A n)
def diffE (K t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) :=
  ∑ i, ∑ j, ∑ k, ∑ l, gm K n k l * ds t A (W k) i j * W l i j

lemma point_jet {ρ : Sc d} {n v u : Grad d} {D A : Block d} {W : Cube d} {K t : ℝ}
    (p : Response Ω ρ K t n u D v A W) :
    ∀ᵐ x ∂vol Ω, jetOK (basisW W x) := by
  filter_upwards [p.trW,hess_symm p.geo.m p.base.1.1 p.full] with x hx hs
  exact ⟨fun i j k => hs i k j,hx⟩

lemma diffE_eq {W : Cube d} {x} (hw : hessSymm W x) (K t : ℝ) (n : Grad d) (A : Block d) :
    densityE (metricG K n) (stressGrad t A W) W x = diffE K t (vf n x) (bf A x) (basisW W x) := by
  unfold densityE diffE
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hw i l j];rfl

def radialPart (F H : Mat d) : Mat d := fun i j => H i j - F i j * pair F H
def aAdjust (g : Mat d) (n : Row d) (W : JetW d) :=
  ∑ i, ∑ j, g i j * ∑ k, tp n i k * brow n (W k) j
def aMain (n : Row d) (F : Mat d) (W : JetW d) :=
  qval n F * ∑ j, ∑ k, tp n j k * brow n (radialPart F (W k)) j

lemma qc_slot (n : Grad d) (P : Block d) (x) : qc n P x = qval (vf n x) (bf P x) := rfl

lemma qval_stress (t : ℝ) (n : Row d) (A : Mat d) :
    qval n (stress t A) = qval n A / rad t A := by
  simp only [qval,mulR,stress,div_mul_eq_mul_div,← mul_div_assoc,← Finset.sum_div]

lemma brow_ds (t : ℝ) (n : Row d) (A H : Mat d) (j) :
    brow n (ds t A H) j = brow n (radialPart (stress t A) H) j / rad t A := by
  simp only [brow,mulR,tran,ds,radialPart,div_mul_eq_mul_div,← mul_div_assoc,← Finset.sum_div]

abbrev Tab (d : ℕ) := Fin d → Fin d → Fin d → Fin d → Datum d → ℝ
abbrev GTab (d : ℕ) := Fin d → Fin d → Datum d → ℝ
def tableAt (g : GTab d) (z : Datum d) : Mat d := fun i j => g i j z
def edgeQ (Q : Tab d) (z : Datum d) (W : JetW d) :=
  ∑ k, ∑ l, ∑ i, ∑ j, Q k l i j z * (z.1 k * W l i j - z.1 l * W k i j)
def coreQ (Q : Tab d) (z : Datum d) (D : Fin d → Datum d) (W : JetW d) :=
  ∑ k, ∑ l, ∑ i, ∑ j,
    (fderiv ℝ (Q k l i j) z (D k) * W l i j - fderiv ℝ (Q k l i j) z (D l) * W k i j)
def bulkQ (Q : Tab d) (t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) :=
  coreQ Q (state t n A) (fun k => stepZ t A (W k)) W
def edgeErr (Q : Tab d) (g : GTab d) (z : Datum d) (W : JetW d) :=
  edgeQ Q z W + aMain z.1 z.2.1 W - aAdjust (tableAt g z) z.1 W

/- It suffices to match the boundary integrand on the slip subspace and
bound the alternating derivative on compatible jets. The coefficients
depend only on the bounded state (normal, normalized stress, t divided by
the regularized length). The symbol g here parametrizes a boundary
correction matrix and is unrelated to the constant yield stress. -/
structure FluxTask (K : ℝ) (Q : Tab d) (g : GTab d) : Prop where
  c : ∀ k l i j, ContDiff ℝ 1 (Q k l i j)
  cg : ∀ i j, ContDiff ℝ 1 (g i j)
  edge : ∀ t, 0 < t → ∀ n, frameOK n → ∀ A, srow n A = 0 → ∀ W,
    edgeErr Q g (state t n A) W = 0
  bulk : ∀ t, 0 < t → ∀ n, frameOK n → ∀ A W, jetOK W →
    bulkQ Q t n A W ≤ diffE K t n A W

lemma qwall_main (ρ : Sc d) (n : Grad d) (t : ℝ) (A : Block d) (W : Cube d) (x) :
    qwall ρ n A (stressGrad t A W) x = nu ρ n x *
      aMain (vf n x) (stress t (bf A x)) (basisW W x) := by
  have a (j k) : bgrad n (stressGrad t A W) j k x =
      brow (vf n x) (ds t (bf A x) (basisW W x k)) j := rfl
  simp only [qwall,dotv,a,brow_ds,aMain,qval_stress,qc_slot,← mul_div_assoc,
    div_mul_eq_mul_div,← Finset.sum_div]
  rfl

lemma adj_eq (g : GTab d) (z : Space d → Datum d) (n : Grad d) (W : Cube d) (x) :
    adjustWall g n z W x = aAdjust (tableAt g (z x)) (vf n x) (basisW W x) := rfl

/-! ## Stability of the boundary identity under a slip error -/

section
variable {Q : Tab d} {g : GTab d} {K : ℝ}

lemma FluxTask.cerr (h : FluxTask K Q g) :
    ContDiff ℝ 1 (fun x : Datum d × JetW d => edgeErr Q g x.1 x.2) := by
  have c := h.c
  have b := h.cg
  unfold edgeErr edgeQ aMain aAdjust tableAt qval brow radialPart mulR tran tp pair
  fun_prop

lemma brow_smul (n : Row d) (t : ℝ) (H : Mat d) :
    brow n (t • H) = t • brow n H := by
  ext
  simp only [brow,mulR,tran,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp only [mul_left_comm,mul_comm]

lemma rad_smul (F : Mat d) (t : ℝ) (H : Mat d) :
    radialPart F (t • H) = t • radialPart F H := by
  ext
  simp only [radialPart,pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]
  simp only [mul_left_comm]

lemma edge_smul (Q : Tab d) (g : GTab d) (z : Datum d) (W : JetW d) (a : ℝ) :
    edgeErr Q g z (a • W) = a * edgeErr Q g z W := by
  simp only [edgeErr,edgeQ,aMain,aAdjust,Pi.smul_apply,brow_smul,rad_smul,smul_eq_mul,
    mul_sub,mul_add,Finset.mul_sum]
  simp only [mul_assoc,mul_left_comm,mul_comm]
end

section
variable {Q : Tab d} {g : GTab d} {K : ℝ}

lemma FluxTask.lerr (h : FluxTask K Q g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z y : Datum d, ‖z‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ W,
      |edgeErr Q g z W - edgeErr Q g y W| ≤ C * ‖z-y‖ * ‖W‖ := by
  obtain ⟨C,c⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 1) h.cerr.locallyLipschitz.locallyLipschitzOn
  refine ⟨C,C.coe_nonneg,?_⟩
  intro z y hz hy W
  by_cases w : W = 0
  · have e (u : Datum d) := edge_smul Q g u W 0
    simp [w] at e
    simp [w,e]
  let V := ‖W‖⁻¹ • W
  have v : ‖V‖ = 1 := norm_smul_inv_norm w
  have a := c.norm_sub_le (x:=(z,V)) (y:=(y,V))
    (by rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,v];exact max_le hz le_rfl)
    (by rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,v];exact max_le hy le_rfl)
  have b := mul_le_mul_of_nonneg_right a (norm_nonneg W)
  have e : ‖W‖ • V = W := smul_inv_smul₀ (norm_ne_zero_iff.mpr w) W
  conv_lhs => rw [← e,edge_smul Q g z V,edge_smul Q g y V,← mul_sub,abs_mul,abs_norm,mul_comm]
  simpa [Prod.norm_def, Real.norm_eq_abs] using b
end

def outerN (v n : Row d) : Mat d := fun i j => v i * n j

lemma tp_mul (n v : Row d) (i) : mulR (tp n) v i = v i - n i * ∑ j, n j * v j := by
  simp [mulR,tp,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

lemma outer_small {n : Row d} (hn : frameOK n) (v : Row d) :
    frobeniusNorm (outerN v n) ≤ ∑ i, |v i| := by
  have a : pair (outerN v n) (outerN v n) = ∑ i, (v i)^2 := by
    unfold pair outerN
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = (v i)^2 * ∑ j, (n j)^2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [show _ = _ from hn,mul_one]
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
  rw [norm_sq,a,sq (∑ i, _),Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i => |v i|) (fun i _ =>
    abs_nonneg _) hi) (abs_nonneg _)

lemma outer_proj {n : Row d} (hn : frameOK n) (A : Mat d) :
    srow n (A - outerN (srow n A) n) = 0 := by
  have h (i) : mulR (A - outerN (srow n A) n) n i = n i * qval n A := by
    change ∑ j, (A i j - srow n A i * n j) * n j = _
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,← sq]
    rw [show _ = _ from hn,mul_one]
    change mulR A n i - mulR (tp n) (mulR A n) i = _
    rw [tp_mul,sub_sub_cancel];rfl
  ext i
  rw [srow,tp_mul,h]
  simp only [h,← mul_assoc,← sq,← Finset.sum_mul,show _ = _ from hn]
  simp

lemma frameOK.state_le {t : ℝ} (ht : 0 < t) {n : Row d} (hn : frameOK n) (A : Mat d) :
    ‖state t n A‖ ≤ 1 := by
  rw [state,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => stress_abs ht _ _ _,tail_abs ht _⟩
  rw [Real.norm_eq_abs,abs_le]
  have h := (Finset.single_le_sum (f:=fun i => (n i)^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_of_eq hn)
  constructor <;> nlinarith

lemma state_le_sub {t : ℝ} (ht : 0 < t) (n : Row d) (A H : Mat d) :
    ‖state t n A - state t n (A-H)‖ ≤ (2/t)*frobeniusNorm H := by
  let B := fun s : ℝ => A-H + s • H
  suffices a : ‖state t n (B 1) - state t n (B 0)‖ ≤
      ((frobeniusNorm H + frobeniusNorm H)/t)*1 by
    simpa only [B,one_smul,zero_smul,sub_add_cancel,add_zero,mul_one,
      div_mul_eq_mul_div,two_mul] using a
  refine seg_est (f:=fun s => state t n (B s)) (g:=fun s => stepZ t (B s) H) zero_le_one ?_
  intro s _
  have h : HasDerivAt B H s := by
    simpa [B] using ((hasDerivAt_id' s).smul_const H).const_add (A-H)
  refine ⟨(hasDerivAt_const _ _).prodMk ((ds_der ht h).prodMk (tail_der ht h)),?_⟩
  have p : 0 ≤ frobeniusNorm H := Real.sqrt_nonneg _
  have e := div_nonneg (add_nonneg p p) ht.le
  rw [stepZ,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,norm_zero]
  refine ⟨e,(pi_norm_le_iff_of_nonneg e).mpr fun i =>
      (pi_norm_le_iff_of_nonneg e).mpr fun j => ds_bound ht _ _ _ _,?_⟩
  rw [Real.norm_eq_abs,dtail,abs_div,abs_of_pos (rad_pos ht _),abs_neg,abs_mul]
  exact div_le_div₀ (add_nonneg p p) (((mul_le_of_le_one_left (abs_nonneg _)
    (tail_abs ht _)).trans (stress_pair_abs ht _ _)).trans (le_add_of_nonneg_right p))
    ht (eps_le_rad ht.le _)

lemma FluxTask.small {K t : ℝ} {Q : Tab d} {g : GTab d} (h : FluxTask K Q g) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Row d, frameOK n → ∀ A W,
      |edgeErr Q g (state t n A) W| ≤ C * (∑ i, |srow n A i|) * ‖W‖ := by
  obtain ⟨C,c,b⟩ := h.lerr
  refine ⟨C*(2/t),by positivity,?_⟩
  intro n hn A W
  let H := outerN (srow n A) n
  have a := b _ _ (hn.state_le ht A) (hn.state_le ht (A-H)) W
  rw [h.edge t ht n hn _ (outer_proj hn A),sub_zero] at a
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((state_le_sub ht n A H).trans
    (mul_le_mul_of_nonneg_left (outer_small hn _) (by positivity))) c

lemma Dir.absval {ρ f : Sc d} (h : Dir Ω ρ f) : Dir Ω ρ |f| := by
  unfold Dir layerSize strip at *
  simpa only [Pi.abs_apply,sq_abs] using h

lemma dir_est {ρ f g : Sc d} {n v : Grad d} (h : Geom Ω ρ n)
    (hg : m2 (vol Ω) g) (hv : Mv Ω v) (hd : ∀ j, Dir Ω ρ (v j))
    (e : ∀ x, frameOK (vf n x) → |f x| ≤ (∑ j, |v j x|) * g x) :
    Tendsto (fun r => surf Ω ρ r f) zplus (𝓝 0) := by
  have m (j) := (hv j).abs.integrable_mul hg
  have t := tendsto_finsetSum Finset.univ fun j _ => (hd j).absval.pair h (hv j).abs hg
  simp only [Finset.sum_const_zero] at t
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ t
  filter_upwards [eventually_mem_nhdsWithin,h.matching] with r hr he
  rw [Function.comp_apply,surface_sum h m,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (surf_wt_int h (integrable_finsetSum _ fun j _ => m j) r) ?_
  filter_upwards [h.m.ae] with x hx
  simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.abs_apply,← Finset.sum_mul,
    abs_mul,abs_of_nonneg (wt_nn hr _ _)]
  by_cases a : -ρ x ≤ 2*r
  · exact mul_le_mul_of_nonneg_left (e x (he x ⟨hx,a⟩).1) (wt_nn hr _ _)
  · rw [wt_zero hr (not_le.mp a),zero_mul,zero_mul]

section
variable {I : Type} (r : Run d I) {Q : Tab d} {g : GTab d}

def Run.edge (Q : Tab d) (i) (x) := nu r.ρ r.n x * edgeQ Q (r.Z i x) (basisW (r.W i) x)

lemma Run.err_lim (h : FluxTask r.K Q g) (i) :
    Tendsto (fun s => surf r.Ω r.ρ s
      (r.edge Q i + qwall r.ρ r.n (r.A i) (r.V i) -
        nu r.ρ r.n * adjustWall g r.n (r.Z i) (r.W i))) zplus (𝓝 0) := by
  obtain ⟨C,c,e⟩ := h.small (r.good i).tm
  have a : MemLp (basisW (r.W i)) 2 (vol r.Ω) :=
    memLp_pi_iff.mpr fun k => memLp_pi_iff.mpr fun l =>
      memLp_pi_iff.mpr fun j => (r.lw l j k).m i
  have b := r.geo.m.cm_mul r.geo.nu_c.continuous a.norm
  refine dir_est r.geo (b.abs.const_mul C) (slip_sob r.geo (r.good i).full).mv
    (r.fieldA.dir i) ?_
  intro x hx
  simp only [Pi.sub_apply,Pi.add_apply,Run.edge,Run.V,qwall_main,Pi.mul_apply,adj_eq]

  rw [← mul_add,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (e _ hx (bf (r.A i) x) (basisW (r.W i) x))
    (abs_nonneg (nu r.ρ r.n x))).trans_eq ?_
  change _ = (∑ j, |srow (vf r.n x) (bf (r.A i) x) j|) *
    (C * |nu r.ρ r.n x * ‖basisW (r.W i) x‖|)
  rw [abs_mul,abs_norm];ring
end

/-! ## Converting the alternating boundary integral to a volume integral -/

section
structure Pass (Ω : Set (Space d)) (ρ f g : Sc d) : Prop where
  m : Integrable f (vol Ω)
  b : Integrable g (vol Ω)
  t : Tendsto (fun s => surf Ω ρ s f) zplus (𝓝 (∫ x in Ω, g x))

variable {ρ f g : Sc d} {n : Grad d}

lemma Pass.sum {J : Type} [Fintype J] {u v : J → Sc d} (h : Geom Ω ρ n)
    (p : ∀ i, Pass Ω ρ (u i) (v i)) :
    Pass Ω ρ (fun x => ∑ i, u i x) (fun x => ∑ i, v i x) := by
  refine ⟨integrable_finsetSum _ fun i _ => (p i).m,integrable_finsetSum _ fun i _ => (p i).b,?_⟩
  rw [integral_finsetSum _ (fun i _ => (p i).b)]
  exact (tendsto_finsetSum _ fun i _ => (p i).t).congr'
    (Eventually.of_forall fun s => surface_sum h (fun i => (p i).m) s)

/- Testing the two orders of the weak derivatives against the same cutoff
produces an exact surface to volume identity. This avoids taking a trace
of second derivatives or differentiating the Hessian. -/
lemma pass_curl {a b : Grad d} {θ : Sc d} (h : Geom Ω ρ n) (c : FrameCut Ω n θ)
    (u : Sob Ω f a) (v : Sob Ω g b) (k l) :
    Pass Ω ρ (fun x => nu ρ n x * (g x * (n k x * a l x - n l x * a k x)))
      (fun x => weighted g b θ k x * a l x - weighted g b θ l x * a k x) := by
  have p := v.coeff h.domain c.c
  have m := int_mul2 (p.dm k) (u.dm l)
  have y := int_mul2 (p.dm l) (u.dm k)
  refine ⟨int_cont_mul h.m h.nu_c.continuous (int_mul2 v.m
    ((h.m.cm_mul (h.nc k).continuous (u.dm l)).sub (h.m.cm_mul (h.nc l).continuous (u.dm k)))),
    m.sub y,?_⟩
  rw [integral_sub m y]
  refine (curl_surf h u p l k).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,h.matching,h.collar c.cover] with s hs he hc
  refine surf_eq hs h ?_
  intro x hx
  simp only [Pi.sub_apply,Pi.mul_apply,(he x hx).2 k,(he x hx).2 l,hc x hx.1 hx.2,
    nu_eq (he x hx)]
  ring
end

section
variable {I : Type} (r : Run d I) {Q : Tab d} {g : GTab d} {θ : Sc d}

def Run.whole (θ : Sc d) (φ : Datum d → ℝ) (i) :=
  weighted (φ ∘ r.Z i) (fun k x => fderiv ℝ φ (r.Z i x) (r.DZ i k x)) θ
def Run.crossQ (Q : Tab d) (D : (Datum d → ℝ) → I → Grad d) (i) (x) :=
  ∑ k, ∑ l, ∑ a, ∑ b, (D (Q k l a b) i k x * r.W i a b l x -
    D (Q k l a b) i l x * r.W i a b k x)

lemma Run.passQ (h : FluxTask r.K Q g) (c : FrameCut r.Ω r.n θ) (i) :
    Pass r.Ω r.ρ (r.edge Q i) (r.crossQ Q (r.whole θ) i) := by
  have p := Pass.sum r.geo fun k => Pass.sum r.geo fun l => Pass.sum r.geo fun a =>
    Pass.sum r.geo fun b => pass_curl r.geo c ((r.good i).full a b)
      (r.zcomp (h.c k l a b) i) k l
  unfold Run.edge edgeQ
  simp only [Finset.mul_sum]
  exact p

lemma Run.wall_m (i) : Integrable (wall r.ρ r.n (r.st i) (r.W i)) (vol r.Ω) :=
  int_cont_mul r.geo.m r.geo.nu_c.continuous (integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => int_mul2 ((r.ls a b).m i) (memLp_finsetSum Finset.univ fun k _ =>
      r.geo.m.cm_mul (r.geo.nc k).continuous ((r.lw a b k).m i)))
end

section
variable {I : Type} (r : Run d I) {Q : Tab d} {g : GTab d} {θ : Sc d}

lemma Run.passCost (h : FluxTask r.K Q g) (c : FrameCut r.Ω r.n θ) :
    WallCost r r.st (fun i => ∫ x in r.Ω, r.crossQ Q (r.whole θ) i x) := by
  have p := r.passQ h c
  have y := r.fieldS.reduce.sub (r.adjustB h.cg) r.geo
  have b := (y.t.sub (Mark.zero r.one (r.err_lim h))).add
    (Mark.zero r.one fun i => tendsto_sub_nhds_zero_iff.mpr (p i).t)
  refine b.cg fun i => Eventually.of_forall fun s => ?_
  have e := (y.m i).add ((p i).m.sub (r.wall_m i))
  have e' : Integrable (r.edge Q i + qwall r.ρ r.n (r.A i) (r.V i) -
      nu r.ρ r.n * adjustWall g r.n (r.Z i) (r.W i)) (vol r.Ω) := by
    refine e.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,Pi.add_apply];ring
  dsimp only
  rw [← surf_sub r.geo (y.m i) e',show
    wall r.ρ r.n (r.st i) (r.W i) + qwall r.ρ r.n (r.A i) (r.V i) -
    nu r.ρ r.n * adjustWall g r.n (r.Z i) (r.W i) -
    (r.edge Q i + qwall r.ρ r.n (r.A i) (r.V i) -
    nu r.ρ r.n * adjustWall g r.n (r.Z i) (r.W i)) =
    wall r.ρ r.n (r.st i) (r.W i) - r.edge Q i by abel,
    surf_sub r.geo (r.wall_m i) (p i).m]
  ring
end

/-! ## Terms from differentiating the moving frame -/

section
variable {I : Type} (r : Run d I) {θ : Sc d}

def Run.turn (θ : Sc d) (φ : Datum d → ℝ) (i) (k) (x) :=
  θ x * fderiv ℝ φ (r.Z i x) (moveZ r.n k x) + pd k θ x * φ (r.Z i x)

lemma Run.turnB (c : FrameCut r.Ω r.n θ) {φ : Datum d → ℝ} (u : ContDiff ℝ 1 φ) (k) :
    LB r.Ω 1 (fun i => r.turn θ φ i k) := by
  let g := fun y : Space d × Datum d =>
    θ y.1 * fderiv ℝ φ y.2 (moveZ r.n k y.1) + pd k θ y.1 * φ y.2
  have a : Continuous (moveZ r.n k) :=
    (continuous_pi fun j => pd_cont (r.geo.nc j) one_ne_zero k).prodMk continuous_const
  have b : Continuous g :=
    ((c.c.continuous.comp continuous_fst).mul
      (((u.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
        (a.comp continuous_fst))).add
      (((pd_cont c.c one_ne_zero k).comp continuous_fst).mul (u.continuous.comp continuous_snd))
  obtain ⟨C,e⟩ := (r.geo.m.bd.isCompact_closure.prod
    (isCompact_closedBall (0:Datum d) 1)).exists_bound_of_continuousOn b.continuousOn
  have q (i) : Bdd (vol r.Ω) (r.turn θ φ i k) |C| := by
    have mn : MemLp (vf r.n) 2 (vol r.Ω) :=
      memLp_pi_iff.mpr fun j => r.geo.m.cm (r.geo.nc j).continuous
    have ms : MemLp (bf (r.st i)) 2 (vol r.Ω) :=
      memLp_pi_iff.mpr fun j => memLp_pi_iff.mpr fun l => (r.ls j l).m i
    have mt := (tail_sob (r.good i).tm r.geo.domain (r.good i).full).m
    have z : AEStronglyMeasurable (r.Z i) (vol r.Ω) := mn.1.prodMk (ms.1.prodMk mt.1)
    refine ⟨abs_nonneg _,b.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk z),?_⟩
    filter_upwards [r.geo.m.ae] with x hx
    exact (e (x,r.Z i x) ⟨subset_closure hx,by
      rw [Metric.mem_closedBall,dist_zero_right];exact r.zle _ _⟩).trans (le_abs_self C)
  simpa only [mul_one] using (LB.const (r.geo.m.cm (f:=1) continuous_const)).bmul q
end

section
variable {I : Type} {S : I → ℝ} {f g : I → Sc d}
structure SmallI (Ω : Set (Space d)) (S : I → ℝ) (f : I → Sc d) : Prop where
  m : ∀ i, Integrable (f i) (vol Ω)
  b : Major S (fun i => ∫ x in Ω, f i x)

lemma SmallI.mul (h : LB Ω 1 f) (k : LB Ω S g) :
    SmallI Ω S (fun i => f i * g i) :=
  ⟨fun i => (h.m i).integrable_mul (k.m i),h.dot k⟩

lemma SmallI.sub (h : SmallI Ω S f) (k : SmallI Ω S g) :
    SmallI Ω S (fun i => f i - g i) := by
  refine ⟨fun i => (h.m i).sub (k.m i),?_⟩
  simp only [Pi.sub_apply,integral_sub (h.m _) (k.m _)]
  exact h.b.sub k.b

lemma SmallI.sum {J : Type} [Fintype J] {u : J → I → Sc d}
    (h : ∀ j, SmallI Ω S (u j)) :
    SmallI Ω S (fun i x => ∑ j, u j i x) := by
  refine ⟨fun i => integrable_finsetSum _ fun j _ => (h j).m i,?_⟩
  suffices a : (fun i => ∫ x in Ω, ∑ j, u j i x) =
      fun i => ∑ j, ∫ x in Ω, u j i x by
    rw [a];exact Major.sum fun j => (h j).b
  exact funext fun i => integral_finsetSum _ fun j _ => (h j).m i

lemma Run.frame_err (r : Run d I) {θ : Sc d} {Q : Tab d} {g : GTab d}
    (c : FrameCut r.Ω r.n θ) (h : FluxTask r.K Q g) :
    SmallI r.Ω r.scale (r.crossQ Q (r.turn θ)) :=
  SmallI.sum fun k => SmallI.sum fun l => SmallI.sum fun a => SmallI.sum fun b =>
    (SmallI.mul (r.turnB c (h.c k l a b) k) (r.lw a b l)).sub
      (SmallI.mul (r.turnB c (h.c k l a b) l) (r.lw a b k))
end

lemma Run.splitQ {I : Type} (r : Run d I) (θ : Sc d) (Q : Tab d) (i x) :
    r.crossQ Q (r.whole θ) i x =
    θ x * bulkQ Q (r.t i) (vf r.n x) (bf (r.A i) x) (basisW (r.W i) x) +
    r.crossQ Q (r.turn θ) i x := by
  unfold Run.crossQ bulkQ coreQ
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Run.whole,weighted,Pi.add_apply,Pi.mul_apply,Function.comp_apply,
    Run.turn,Run.Z,posZ,Run.DZ,gradZ,map_add,basisW,bf,plane]
  ring

/-! ## Dissipation in the projected directions -/

def mixJ (W : JetW d) (v : Row d) : Mat d := ∑ j, v j • W j

lemma mixJ_eq (W : JetW d) (v : Row d) (i j) :
    mixJ W v i j = ∑ k, v k * W k i j := by
  simp [mixJ,Finset.sum_apply]

lemma mix_pair (W : JetW d) (v : Row d) (A : Mat d) :
    pair A (mixJ W v) = ∑ k, v k * pair A (W k) := by
  simp only [pair,mixJ_eq,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_comm]

lemma mix_ds (W : JetW d) (v : Row d) (t : ℝ) (A : Mat d) (i j) :
    ds t A (mixJ W v) i j = ∑ k, v k * ds t A (W k) i j := by
  simp only [ds,mixJ_eq,mix_pair,Finset.mul_sum,mul_sub,← mul_div_assoc,← Finset.sum_div,
    Finset.sum_sub_distrib]
  simp only [mul_left_comm,mul_comm]

def eJet (t : ℝ) (A H : Mat d) := pair (ds t A H) H

lemma eJet_eq (t : ℝ) (A H : Mat d) :
    eJet t A H = (pair H H - pair (stress t A) H ^ 2) / rad t A := by
  simp only [eJet,pair,ds,div_mul_eq_mul_div,← Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
  congr 2
  rw [sq]
  simp only [Finset.sum_mul]
  simp only [mul_comm,mul_assoc]

lemma eJet_nn {t : ℝ} (ht : 0 < t) (A H : Mat d) : 0 ≤ eJet t A H := by
  rw [eJet_eq,← norm_sq]
  exact div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr ((stress_pair_abs ht A H).trans
    (le_abs_self _)))) (rad_pos ht A).le

def rsq (n : Row d) := ∑ j, (n j)^2
lemma gram_tp (n : Row d) (k l) :
    ∑ a, tp n a k * tp n a l = (if k=l then 1 else 0) - (2-rsq n)*n k*n l := by
  have e (a) : tp n a k * tp n a l =
      (if a=k then (if a=l then 1 else 0) - n a*n l else 0) -
      (if a=l then n a*n k else 0) + (n a)^2*n k*n l := by
    unfold tp
    split_ifs <;> ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,rsq]
  simp;ring

lemma gm_eq (K : ℝ) (n : Row d) (k l) :
    gm K n k l = (1+(1+K)*(1-rsq n))*n k*n l + (1+K)*∑ a, tp n a k * tp n a l := by
  rw [gram_tp,gm]
  split <;> ring

lemma mix_e (t : ℝ) (A : Mat d) (W : JetW d) (v : Row d) :
    eJet t A (mixJ W v) = ∑ i, ∑ j, ∑ k, ∑ l, v k*v l*ds t A (W k) i j*W l i j := by
  simp only [eJet,pair,mix_ds,mixJ_eq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_left_comm,mul_comm]

lemma swap4 {α : Type} [Fintype α] (f : α → Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, f a i j k l =
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, f a i j k l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

lemma diffJet (K t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) :
    diffE K t n A W = (1+(1+K)*(1-rsq n))*eJet t A (mixJ W n) +
    (1+K)*∑ a, eJet t A (mixJ W (tp n a)) := by
  simp only [mix_e]
  rw [swap4]
  simp only [diffE,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [gm_eq]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

lemma diff_nn {t K : ℝ} (ht : 0 < t) (hk : 0 ≤ K) {n : Row d} (hn : rsq n ≤ 1)
    (A : Mat d) (W : JetW d) : 0 ≤ diffE K t n A W := by
  rw [diffJet]
  have h := sub_nonneg.mpr hn
  exact add_nonneg (mul_nonneg (by positivity) (eJet_nn ht _ _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => eJet_nn ht _ _))

lemma frameOK.energy {n : Row d} (hn : frameOK n) (K t : ℝ) (A : Mat d) (W : JetW d) :
    diffE K t n A W = eJet t A (mixJ W n) + (1+K)*∑ a, eJet t A (mixJ W (tp n a)) := by
  rw [diffJet,show rsq n = 1 from hn]
  simp

lemma FluxTask.criterion {K : ℝ} {Q : Tab d} {g : GTab d} (h : FluxTask K Q g) :
    Criterion d K := by
  intro I r hr
  subst K
  obtain ⟨θ,c⟩ := r.geo.frame
  refine ⟨r.linear_wall,r.V,_,r.stF,r.passCost h c,?_⟩
  have b := r.frame_err c h
  obtain ⟨C,u,e⟩ := b.b
  refine ⟨C,u,fun i => ?_⟩
  have m := dens_int r.geo.m (metric_c1 r.geo.c r.K) (r.good i).full (r.stF i)
  refine le_trans ?_ (add_le_add_right ((le_abs_self _).trans (e i)) _)
  rw [← integral_add m (b.m i)]
  refine integral_mono_ae (r.passQ h c i).b (m.add (b.m i)) ?_
  filter_upwards [point_jet (r.good i),hess_symm r.geo.m (r.good i).base.1.1 (r.good i).full]
    with x hw hs
  rw [r.splitQ]
  refine add_le_add_left ?_ _
  rw [Run.V,diffE_eq hs]
  have nn := diff_nn (r.good i).tm r.hk (n:=vf r.n x) (r.geo.le x)
    (bf (r.A i) x) (basisW (r.W i) x)
  by_cases p : θ x = 0
  · rw [p,zero_mul];exact nn
  · exact (mul_le_mul_of_nonneg_left (h.bulk _ (r.good i).tm _ (c.localize x p) _ _ hw)
      (c.bd x).1).trans (mul_le_of_le_one_left nn (c.bd x).2)

/-! ## Isometric splitting of the full gradient into blocks -/

section
open Flux

abbrev Vect (d : ℕ) := Vec (Fin d)
abbrev PackIdx (d : ℕ) := (Fin d × Fin d) ⊕ Bool
abbrev Pack (d : ℕ) := Vec (PackIdx d)
abbrev Cart (d : ℕ) := Pack d × Vect d × Vect d
def axis (d : ℕ) : Pack d := EuclideanSpace.single (.inr true) 1
def tabulate (H : Mat d) (q t : ℝ) : Pack d := WithLp.toLp 2
  (Sum.elim (fun a : Fin d × Fin d => H a.1 a.2) (fun b : Bool => if b then q else t))
def vec (a : Row d) : Vect d := WithLp.toLp 2 a
def rdot (a b : Row d) := ∑ i, a i * b i
def blockT (n : Row d) (A : Mat d) : Mat d :=
  fun i j => rdot (tp n i) (mulR A (tp n j))
/- The first block contains the tangential matrix, normal diagonal entry and
regularizing parameter. The next two blocks are the tangential components
of the normal row and column. frameOK.iso proves the orthogonal splitting. -/
def raw (n : Row d) (A : Mat d) (t : ℝ) : Cart d :=
  (tabulate (blockT n A) (qval n A) t,vec (brow n A),vec (srow n A))

lemma axis_len (d : ℕ) : ‖axis d‖ = 1 := by simp [axis]
lemma axis_pick (P : Pack d) : ⟪P,axis d⟫ = P (.inr true) := by
  simp [axis,EuclideanSpace.inner_single_right]
lemma axis_raw (n : Row d) (A : Mat d) (t : ℝ) : ⟪(raw n A t).1,axis d⟫ = qval n A := by
  rw [axis_pick];rfl
lemma tab_ip (A B : Mat d) (q t u v : ℝ) :
    ⟪tabulate A q t,tabulate B u v⟫ = pair A B + q*u + t*v := by
  rw [ip,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,add_assoc]
  rfl

lemma vec_ip (a b : Row d) : ⟪vec a,vec b⟫ = rdot a b := ip _ _
end

section
open Flux

lemma rdot_swap (v w : Row d) : rdot v w = rdot w v := by
  simp [rdot,mul_comm]

lemma rdot_tp (n v : Row d) (i) :
    rdot (tp n i) v = v i - n i * rdot n v := tp_mul _ _ _

lemma rdot_tr (A : Mat d) (v w : Row d) :
    rdot v (mulR (tran A) w) = rdot w (mulR A v) := by
  simp only [rdot,mulR,tran,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_comm]

lemma brow_eq (n : Row d) (A : Mat d) (i) :
    brow n A i = rdot n (mulR A (tp n i)) := rdot_tr _ _ _

lemma frameOK.orth {n : Row d} (h : frameOK n) (i) :
    rdot (tp n i) n = 0 := by
  rw [rdot_tp,show rdot n n = 1 by simpa only [rdot,← sq,frameOK] using h,mul_one,sub_self]

lemma frameOK.split {n : Row d} (h : frameOK n) (v w : Row d) :
    rdot (mulR (tp n) v) (mulR (tp n) w) + rdot n v * rdot n w = rdot v w := by
  have a : rdot (mulR (tp n) v) (mulR (tp n) w) =
      rdot v w - rdot n v * rdot n w - rdot n w * rdot n v +
      (∑ i, (n i)^2) * rdot n v * rdot n w := by
    simp only [rdot,tp_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [a,show _ = _ from h]
  ring
end

section
open Flux

variable {n : Row d}

lemma frameOK.pair_split (h : frameOK n) (A B : Mat d) :
    (∑ j, rdot (mulR A (tp n j)) (mulR B (tp n j))) + rdot (mulR A n) (mulR B n) =
      pair A B := by
  conv_lhs => arg 1;unfold rdot;rw [Finset.sum_comm]
  change (∑ i, ∑ j, _ ) + (∑ i, _ ) = ∑ i, _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (C : Mat d) (j) : mulR C (tp n j) i = mulR (tp n) (C i) j := rdot_swap _ _
  simp only [e]
  change rdot (mulR (tp n) (A i)) (mulR (tp n) (B i)) + rdot (A i) n * rdot (B i) n =
      rdot (A i) (B i)
  rw [rdot_swap (A i) n,rdot_swap (B i) n];exact h.split _ _

def cip (p q : Cart d) := ⟪p.1,q.1⟫ + ⟪p.2.1,q.2.1⟫
lemma frameOK.iso (h : frameOK n) (A B : Mat d) (t u : ℝ) :
    cip (raw n A t) (raw n B u) + ⟪(raw n A t).2.2,(raw n B u).2.2⟫ = pair A B + t*u := by
  have z : pair (blockT n A) (blockT n B) + rdot (brow n A) (brow n B) =
      ∑ j, rdot (mulR A (tp n j)) (mulR B (tp n j)) := by
    unfold pair rdot
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [brow_eq,brow_eq]
    exact h.split _ _
  simp only [cip,raw,tab_ip,vec_ip]
  rw [← h.pair_split A B,← z,← h.split (mulR A n) (mulR B n)]
  change _ = _ + (rdot (srow n A) (srow n B) + qval n A * qval n B) + t*u
  ring
end

section
open Flux

lemma raw_add (n : Row d) (A B : Mat d) (t u : ℝ) :
    raw n (A+B) (t+u) = raw n A t + raw n B u := by
  apply Prod.ext
  · ext x;rcases x with ⟨i,j⟩ | (_|_) <;>
      simp [raw,tabulate,blockT,qval,rdot,mulR,add_mul,mul_add,Finset.sum_add_distrib]
  · ext <;> simp [raw,vec,tran,brow,srow,mulR,add_mul,mul_add,Finset.sum_add_distrib]

lemma raw_mul (n : Row d) (A : Mat d) (t u : ℝ) :
    raw n (u • A) (u*t) = u • raw n A t := by
  apply Prod.ext
  · ext x;rcases x with ⟨i,j⟩ | (_|_) <;>
      simp [raw,tabulate,blockT,qval,rdot,mulR,Finset.mul_sum,mul_left_comm,mul_comm]
  · ext <;> simp [raw,vec,tran,brow,srow,mulR,Finset.mul_sum,mul_left_comm,mul_comm]

def rawL (n : Row d) : Mat d →ₗ[ℝ] Cart d where
  toFun A := raw n A 0
  map_add' A B := by simpa using raw_add n A B 0 0
  map_smul' u A := by simpa using raw_mul n A 0 u

lemma raw_stress (n : Row d) (t : ℝ) (A : Mat d) :
    raw n (stress t A) (tailR t A) = (rad t A)⁻¹ • raw n A t := by
  have e : stress t A = (rad t A)⁻¹ • A := by ext;simp [stress,div_eq_inv_mul]
  rw [e,tailR,div_eq_inv_mul,raw_mul]
end

/-! ## Compatibility relations for the projected Hessian -/

section
open Flux

def liftN (d : ℕ) : Lift (Fin d) (Pack d) := fun i =>
  { toFun := fun v => tabulate (fun k j => if j=i then v k else 0) (-v i) 0
    map_add' := by
      intro v w
      ext x;rcases x with ⟨j,k⟩ | (_|_) <;> simp [tabulate,ite_add_ite,add_comm]
    map_smul' := by
      intro c v
      ext x;rcases x with ⟨j,k⟩ | (_|_) <;> simp [tabulate,mul_ite] }

lemma lift_len (i) (v : Vect d) : ‖liftN d i v‖ ≤ 2*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq]
  simp only [liftN,LinearMap.coe_mk,AddHom.coe_mk]
  rw [tab_ip]
  have e := leCoord v i
  simp [pair,← sq]
  rw [← euc_sq]
  nlinarith [sq_le_sq.mpr (e.trans (le_abs_self _))]

lemma act_tab (u v : Vect d) :
    act (liftN d) u v = tabulate (fun i j => v i * u j) (-⟪u,v⟫) 0 := by
  ext x;rcases x with ⟨i,j⟩ | (_|_) <;>
    simp [act,liftN,tabulate,mul_ite,ip,mul_comm]
end

section
open Flux

lemma act_len (u v : Vect d) : ‖act (liftN d) u v‖ ≤ 2*‖u‖*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,act_tab,tab_ip]
  have a : pair (fun i j => v i * u j) (fun i j => v i * u j) = ‖u‖^2 * ‖v‖^2 := by
    rw [euc_sq,euc_sq]
    simp only [pair,← sq,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [a]
  have b := area_nonneg u v
  unfold area at b
  nlinarith only [b,sq_nonneg (‖u‖*‖v‖)]

lemma diag_tab (V : Fin d → Vect d) :
    diag (liftN d) V = tabulate (fun i j => V j i) (-(∑ i, V i i)) 0 := by
  ext x;rcases x with ⟨i,j⟩ | (_|_) <;> simp [diag,liftN,tabulate]
end

section
open Flux

lemma jetOK.flip {W : JetW d} (h : jetOK W) (u v : Row d) :
    mulR (mixJ W u) v = mulR (mixJ W v) u := by
  ext i
  simp only [mulR,mixJ_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    by rw [h.1 i j k];ring

lemma jetOK.trace {W : JetW d} (h : jetOK W) (u : Row d) :
    ∑ i, mixJ W u i i = 0 := by
  simp only [mixJ_eq]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,h.2]

lemma frameOK.trace {n : Row d} (h : frameOK n) (A : Mat d) :
    ∑ i, blockT n A i i + qval n A = ∑ i, A i i := by
  have e (i) : blockT n A i i = A i i - n i * mulR A n i -
      n i * mulR (tran A) n i + (n i)^2 * qval n A := by
    rw [blockT,rdot_tp,← rdot_tr,rdot_tp]
    have b : mulR A (tp n i) i = A i i - n i * mulR A n i :=
      by
        change rdot (A i) (tp n i) = A i i - n i * rdot (A i) n
        rw [rdot_swap,rdot_tp,rdot_swap n (A i)]
    rw [b,show rdot n (mulR (tran A) n) = qval n A from rdot_tr _ _ _]
    ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [show _ = _ from h]
  change (∑ i, A i i) - qval n A - rdot n (mulR (tran A) n) + 1 * qval n A + qval n A = _
  rw [rdot_tr]
  change (∑ i, A i i) - qval n A - qval n A + 1 * qval n A + qval n A = _
  ring
end

section
open Flux

variable {W : JetW d} {n : Row d}

def nor (n : Row d) (W : JetW d) := raw n (mixJ W n) 0
def tg (n : Row d) (W : JetW d) (i) := raw n (mixJ W (tp n i)) 0

lemma jetOK.curl {n : Row d} (h : jetOK W) (i j) :
    (tg n W i).2.1 j = (tg n W j).2.1 i := by
  change brow n _ j = brow n _ i
  rw [brow_eq,h.flip,brow_eq]

lemma jetOK.comp {n : Row d} (h : jetOK W) (i) :
    (nor n W).2.1 i = ⟪(tg n W i).1,axis d⟫ := by
  unfold nor tg
  rw [axis_raw]
  change brow n (mixJ W n) i = _
  rw [brow_eq,h.flip];rfl

lemma jetOK.mixed (h : jetOK W) (hn : frameOK n) :
    (nor n W).1 = diag (liftN d) (fun i => (tg n W i).2.2) := by
  have e (i j) : blockT n (mixJ W n) i j = (tg n W j).2.2 i := by
    rw [blockT,h.flip];rfl
  have b := hn.trace (mixJ W n)
  rw [h.trace] at b
  rw [diag_tab]
  change tabulate _ _ _ = _
  congr 1
  · exact funext fun i => funext (e i)
  · simp only [← e];linarith
end

/-! ## Global smooth angular coordinates -/

section
open Flux

def posSq (t : ℝ) := (max t 0)^2

lemma posSq_der (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun y hy => by simp [posSq,max_eq_right (le_of_lt hy)])
  · simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have a : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    have z : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (a.continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ) |>.tendsto
    refine z.congr' (Eventually.of_forall fun y => ?_)
    rw [slope_def_field]
    rcases le_or_gt y 0 with k|k
    · simp [posSq,max_eq_right k]
    · simp [posSq,max_eq_left k.le,sq,k.ne']
  · rw [max_eq_left h.le]
    have a : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1 <;> first | rfl | simp
    exact a.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun y hy => by simp [posSq,max_eq_left (le_of_lt hy)])

lemma posSq_c : ContDiff ℝ 1 posSq :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (posSq_der t).differentiableAt,
    (continuous_const.mul (continuous_id.max continuous_const)).congr fun t =>
      (posSq_der t).deriv.symm⟩
end

section
open Flux

/- For small s, gammaR is the square root of 1 − s. The correction keeps it
strictly positive on the entire line. With s the squared normalized slip,
the active region of chi is contained in s < 1/2. -/
def gammaR (s : ℝ) := Real.sqrt (1-s+posSq (s-1/2))
lemma gamma_pos0 (s : ℝ) : 0 < 1-s+posSq (s-1/2) := by
  unfold posSq
  rcases le_total s (1/2) with h|h
  · nlinarith [sq_nonneg (max (s-1/2) 0)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (s-1)]

lemma gamma_pos (s : ℝ) : 0 < gammaR s := Real.sqrt_pos.mpr (gamma_pos0 _)
lemma gamma_c : ContDiff ℝ 1 gammaR :=
  ((contDiff_const.sub contDiff_id).add
    (posSq_c.comp (contDiff_id.sub contDiff_const))).sqrt (fun s => (gamma_pos0 s).ne')
lemma gamma_small {s : ℝ} (h : s ≤ 1/2) : gammaR s ^ 2 = 1-s := by
  rw [gammaR,Real.sq_sqrt (gamma_pos0 _).le,posSq,max_eq_right (sub_nonpos.mpr h)]
  simp
lemma gamma_big {s : ℝ} (h : 1/2 ≤ s) (k : s ≤ 1) : gammaR s ^ 2 ≤ s := by
  rw [gammaR,Real.sq_sqrt (gamma_pos0 _).le,posSq,max_eq_left (sub_nonneg.mpr h)]
  nlinarith

def unscale (z : Datum d) := raw z.1 z.2.1 z.2.2
def sizeS (z : Datum d) := ‖(unscale z).2.2‖^2
def angle (z : Datum d) := (gammaR (sizeS z))⁻¹ • unscale z
def rAux (t : ℝ) (n : Row d) (A : Mat d) :=
  rad t A * gammaR (sizeS (state t n A))
def chi (p : Cart d) := cut ‖p.2.2‖
end

section
open Flux

lemma raw_c : ContDiff ℝ 1 (unscale (d:=d)) := by
  refine ContDiff.prodMk (contDiff_euclidean.mpr fun i => ?_)
    (ContDiff.prodMk (contDiff_euclidean.mpr fun j => ?_) (contDiff_euclidean.mpr fun j => ?_))
  · rcases i with ⟨i,j⟩ | (_|_) <;>
      simp only [tabulate,WithLp.ofLp_toLp,Sum.elim_inl,Sum.elim_inr,blockT,
        qval,mulR,rdot,tp] <;> try simp
    all_goals fun_prop
  · simp only [vec,WithLp.ofLp_toLp,brow,tran,mulR,tp]
    fun_prop
  · simp only [vec,WithLp.ofLp_toLp,srow,mulR,tp]
    fun_prop

lemma size_c : ContDiff ℝ 1 (sizeS (d:=d)) := by
  exact raw_c.snd.snd.norm_sq ℝ

lemma angle_c : ContDiff ℝ 1 (angle (d:=d)) :=
  ((gamma_c.comp size_c).inv (fun _ => (gamma_pos _).ne')).smul raw_c

lemma chi_c : ContDiff ℝ 1 (chi (d:=d)) := by
  change ContDiff ℝ 1 (fun p : Cart d => posSq (1-‖p.2.2‖^2))
  have a : ContDiff ℝ 1 (fun p : Cart d => p.2.2) := by fun_prop
  exact posSq_c.comp (contDiff_const.sub (a.norm_sq ℝ))
end

section
open Flux

variable {t : ℝ} {n : Row d}

lemma angle_mul (z : Datum d) : gammaR (sizeS z) • angle z = unscale z :=
  smul_inv_smul₀ (gamma_pos _).ne' _

lemma angle_eq (t : ℝ) (n : Row d) (A : Mat d) :
    angle (state t n A) = (rAux t n A)⁻¹ • raw n A t := by
  unfold angle
  rw [show unscale (state t n A) = _ from raw_stress n t A,smul_smul,rAux,mul_inv_rev]

lemma r_pos (ht : 0 < t) (n : Row d) (A : Mat d) : 0 < rAux t n A :=
  mul_pos (rad_pos ht A) (gamma_pos _)

lemma raw_eq (ht : 0 < t) (n : Row d) (A : Mat d) :
    raw n A t = rAux t n A • angle (state t n A) := by
  rw [angle_eq,smul_inv_smul₀ (r_pos ht n A).ne']

lemma state_norm (ht : 0 < t) (A : Mat d) :
    pair (stress t A) (stress t A) + tailR t A * tailR t A = 1 := by
  have e : pair (stress t A) (stress t A) = pair A A / rad t A ^ 2 := by
    simp only [pair,stress,div_mul_div_comm,← Finset.sum_div,sq]
  rw [e,tailR,div_mul_div_comm,← sq,← sq,← add_div,← rad_eq,div_self (pow_ne_zero _ (rad_pos ht _).ne')]

lemma frameOK.unit (h : frameOK n) (ht : 0 < t) (A : Mat d) :
    cip (unscale (state t n A)) (unscale (state t n A)) + sizeS (state t n A) = 1 := by
  rw [sizeS,← real_inner_self_eq_norm_sq]
  exact (h.iso _ _ _ _).trans (state_norm ht A)

lemma cip_nn (p : Cart d) : 0 ≤ cip p p := by
  simp only [cip,real_inner_self_eq_norm_sq]
  positivity

lemma size_angle (z : Datum d) : sizeS z = gammaR (sizeS z)^2 * ‖(angle z).2.2‖^2 := by
  nth_rw 1 [sizeS]
  rw [← angle_mul]
  simp [norm_smul,mul_pow]
end

section
open Flux

lemma cip_scale (p q : Cart d) (a b : ℝ) :
    cip (a • p) (b • q) = a*b*cip p q := by
  simp only [cip,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  ring

lemma angle_reg {z : Datum d} (h : cip (unscale z) (unscale z) + sizeS z = 1)
    (w : ‖(angle z).2.2‖ < 1) : sizeS z < 1/2 := by
  by_contra! k
  have a := gamma_big k (by linarith [cip_nn (unscale z)])
  have b := mul_lt_of_lt_one_right (pow_pos (gamma_pos (sizeS z)) 2)
    (pow_lt_one₀ (norm_nonneg _) w (by decide : 2 ≠ 0))
  linarith [size_angle z]

lemma cip_unit {z : Datum d} (h : cip (unscale z) (unscale z) + sizeS z = 1)
    (s : sizeS z ≤ 1/2) : cip (angle z) (angle z) = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (gamma_pos (sizeS z)).ne')
  rw [mul_one,sq,← cip_scale,angle_mul,← sq,gamma_small s]
  linarith

lemma r_eq {n : Row d} (h : frameOK n) {t : ℝ} (ht : 0 < t) (A : Mat d)
    (s : sizeS (state t n A) ≤ 1/2) : rAux t n A ^ 2 = cip (raw n A t) (raw n A t) := by
  have a := cip_unit (h.unit ht A) s
  rw [raw_eq ht n A,cip_scale,a,mul_one,sq]
end

/-! ## Normalized variations and the exact dissipation formula -/

section
open Flux

def ratio (p : Cart d) (r : ℝ) (X : Cart d) := r⁻¹ * cip p X
def vel (p : Cart d) (r : ℝ) (X : Cart d) := r⁻¹ • X - ratio p r X • p
def residual (p X : Cart d) := X - cip p X • p

lemma cip_swap (p X : Cart d) : cip p X = cip X p := by
  unfold cip;rw [real_inner_comm X.1,real_inner_comm X.2.1]

lemma cip_minus (p X Y : Cart d) : cip p (X-Y) = cip p X - cip p Y := by
  simp only [cip,Prod.fst_sub,Prod.snd_sub,inner_sub_right];ring

lemma cip_mul (p X : Cart d) (a : ℝ) : cip p (a • X) = a * cip p X := by
  simp only [cip,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right]; ring

lemma cip_vel {p : Cart d} (u : cip p p = 1) (r : ℝ) (X : Cart d) :
    cip p (vel p r X) = 0 := by
  rw [vel,cip_minus,cip_mul,cip_mul,u,ratio];ring
lemma residual_eq (p : Cart d) {r : ℝ} (hr : 0 < r) (X : Cart d) :
    residual p X = r • vel p r X := by
  rw [vel,smul_sub,smul_inv_smul₀ hr.ne',smul_smul,ratio,mul_inv_cancel_left₀ hr.ne']
  rfl
lemma vel_add (p : Cart d) (r : ℝ) (X : Cart d) :
    vel p r X + ratio p r X • p = r⁻¹ • X := sub_add_cancel _ _
lemma rec_vel (p : Cart d) {r : ℝ} (hr : 0 < r) (X : Cart d) :
    X = r • vel p r X + cip p X • p := by
  rw [← residual_eq _ hr,residual,sub_add_cancel]
end

section
open Flux

def fullIP (p X : Cart d) := cip p X + ⟪p.2.2,X.2.2⟫

lemma full_mul (p X : Cart d) (a : ℝ) :
    fullIP (a • p) X = a * fullIP p X := by
  unfold fullIP
  rw [cip_swap,cip_mul,cip_swap X]
  simp [real_inner_smul_left,mul_add]

lemma full_mix (p X : Cart d) (a b : ℝ) :
    fullIP p (a • X + b • p) = a * fullIP p X + b * fullIP p p := by
  simp only [fullIP,cip,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    inner_add_right,real_inner_smul_right]
  ring

lemma full_sq (p X : Cart d) (a b : ℝ) :
    fullIP (a • X + b • p) (a • X + b • p) =
    a^2 * fullIP X X + 2*a*b * fullIP p X + b^2 * fullIP p p := by
  simp only [fullIP,cip,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    inner_add_right,real_inner_smul_right,inner_add_left,real_inner_smul_left]
  rw [real_inner_comm p.1 X.1,real_inner_comm p.2.1 X.2.1,real_inner_comm p.2.2 X.2.2]
  ring

lemma ratio_e {b w : ℝ} (k : b^2*(1+w^2) = 1) (a r D z : ℝ) :
    r^2 * D + 2*r*a*z + a^2*(1+w^2) - (b*(r*z+a*(1+w^2)))^2 =
    r^2 * (D - b^2*z^2) := by
  linear_combination -a*(2*r*z+a*(1+w^2))*k
end

section
open Flux

lemma gamma_beta {z : Datum d} (s : sizeS z ≤ 1/2) :
    gammaR (sizeS z) = beta ‖(angle z).2.2‖ := by
  have a := gamma_pos (sizeS z)
  rw [beta,← mul_eq_one_iff_eq_inv₀ (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_add,mul_one,← size_angle,gamma_small s]
  ring

lemma loss_angle {p : Cart d} (u : cip p p = 1) {r : ℝ} (hr : 0 < r) (X : Cart d) :
    let w := p.2.2
    let D := vel p r X
    beta ‖w‖ * (fullIP X X - (beta ‖w‖ * fullIP p X)^2) =
      r^2 * loss w D.2.2 D.1 D.2.1 := by
  intro w D
  have k : beta ‖w‖ ^ 2 * (1+‖w‖^2) = 1 := by
    rw [beta,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have e : fullIP X X - (beta ‖w‖ * fullIP p X)^2 =
      r^2 * (fullIP D D - beta ‖w‖^2*⟪w,D.2.2⟫^2) := by
    have h : fullIP p D = ⟪w,D.2.2⟫ := by rw [fullIP,cip_vel u,zero_add]
    have j : fullIP p p = 1 + ‖w‖^2 := by rw [fullIP,u,real_inner_self_eq_norm_sq]
    conv_lhs => rw [rec_vel p hr X,full_sq,full_mix,j,h]
    exact ratio_e k _ _ _ _
  rw [e]
  simp only [fullIP,cip,loss,real_inner_self_eq_norm_sq]
  ring
end

section
open Flux

def lossD (p : Cart d) (r : ℝ) (X : Cart d) :=
  loss p.2.2 (vel p r X).2.2 (vel p r X).1 (vel p r X).2.1

lemma loss_raw {n : Row d} (hn : frameOK n) {t : ℝ} (ht : 0 < t) (A H : Mat d)
    (hs : sizeS (state t n A) < 1/2) :
    eJet t A H = rAux t n A * lossD (angle (state t n A)) (rAux t n A) (raw n H 0) := by
  let p := angle (state t n A)
  let r := rAux t n A
  let X := raw n H 0
  have hr := r_pos ht n A
  have a : fullIP X X = pair H H := by simpa only [mul_zero,add_zero] using! hn.iso H H 0 0
  have b : beta ‖p.2.2‖ * fullIP p X = pair (stress t A) H := by
    rw [show beta ‖p.2.2‖ = _ from (gamma_beta hs.le).symm,← full_mul,angle_mul]
    simpa only [mul_zero,add_zero] using! hn.iso (stress t A) H (tailR t A) 0
  have l : beta ‖p.2.2‖ * (fullIP X X - (beta ‖p.2.2‖ * fullIP p X)^2) =
      r^2 * lossD p r X := loss_angle (cip_unit (hn.unit ht A) hs.le) hr X
  rw [a,b,show beta ‖p.2.2‖ = _ from (gamma_beta hs.le).symm] at l
  have m := gamma_pos (sizeS (state t n A))
  rw [eJet_eq,div_eq_iff (rad_pos ht A).ne']
  apply mul_left_cancel₀ m.ne'
  rw [l]
  change r^2 * lossD p r X = _ * (r * lossD p r X * rad t A)
  unfold r rAux
  ring
end

/-! ## Differentiating the angular coordinates -/

section
open Flux

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E × F} {b : E × F}
lemma leftD (h : HasDerivAt g b 0) : HasDerivAt (fun s => (g s).1) b.1 0 :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h
lemma rightD (h : HasDerivAt g b 0) : HasDerivAt (fun s => (g s).2) b.2 0 :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt 0 h
end

lemma cipD {f : ℝ → Cart d} {V : Cart d} (h : HasDerivAt f V 0) (X : Cart d) :
    HasDerivAt (fun s => cip (f s) X) (cip V X) 0 := by
  simpa only [cip,inner_zero_right,zero_add] using!
    (((leftD h).inner ℝ (hasDerivAt_const _ X.1)).add
      ((leftD (rightD h)).inner ℝ (hasDerivAt_const _ X.2.1)))

lemma rawD (t : ℝ) (n : Row d) (A H : Mat d) :
    HasDerivAt (fun s : ℝ => raw n (A+s • H) t) (raw n H 0) 0 := by
  have a (s : ℝ) : raw n (A+s • H) t = raw n A t + s • raw n H 0 := by
    simpa only [mul_zero,add_zero] using
      (raw_add n A (s • H) t (s*0)).trans (congrArg (_+·) (raw_mul n H 0 s))
  simp only [a];exact line_d _ _

lemma cipSqD {f : ℝ → Cart d} {V : Cart d} (h : HasDerivAt f V 0) :
    HasDerivAt (fun s => cip (f s) (f s)) (2 * cip (f 0) V) 0 := by
  convert (((leftD h).inner ℝ (leftD h)).add
    ((leftD (rightD h)).inner ℝ (leftD (rightD h)))) using 1 <;> try rfl
  rw [cip,real_inner_comm (f 0).1 V.1,real_inner_comm (f 0).2.1 V.2.1]
  ring
end

section
open Flux

variable {n : Row d} {t : ℝ} {A : Mat d}

lemma r_der (hn : frameOK n) (ht : 0 < t) (hs : sizeS (state t n A) < 1/2) (H : Mat d) :
    HasDerivAt (fun s : ℝ => rAux t n (A+s • H))
    (cip (angle (state t n A)) (raw n H 0)) 0 := by
  have h := cipSqD (rawD t n A H)
  have hr := r_pos ht n A
  have m := r_eq hn ht A hs.le
  have u : cip (raw n A t) (raw n A t) ≠ 0 := m ▸ (pow_ne_zero 2 hr.ne')
  have a := h.sqrt (by simpa using u)
  have k : cip (raw n A t) (raw n H 0) =
      rAux t n A * cip (angle (state t n A)) (raw n H 0) := by
    rw [raw_eq ht n A,cip_swap,cip_mul,cip_swap]
  simp only [zero_smul,add_zero,k,← m,Real.sqrt_sq hr.le] at a
  have j := size_c.continuous.continuousAt.comp (stepZ_der ht n A H).continuousAt
  have y : ∀ᶠ s : ℝ in 𝓝 0, sizeS (state t n (A+s • H)) < 1/2 :=
    j.eventually (gt_mem_nhds (by simpa using hs))
  have e : (fun s : ℝ => rAux t n (A+s • H)) =ᶠ[𝓝 0]
      fun s : ℝ => Real.sqrt (cip (raw n (A+s • H) t) (raw n (A+s • H) t)) := by
    filter_upwards [y] with s hy
    rw [← r_eq hn ht _ hy.le,Real.sqrt_sq (r_pos ht _ _).le]
  convert a.congr_of_eventuallyEq e using 1
  all_goals first | rfl | field_simp
end

section
open Flux

lemma angleD {n : Row d} {t : ℝ} {A : Mat d} (hn : frameOK n) (ht : 0 < t)
    (hs : sizeS (state t n A) < 1/2) (H : Mat d) :
    HasDerivAt (fun s : ℝ => angle (state t n (A+s • H)))
      (vel (angle (state t n A)) (rAux t n A) (raw n H 0)) 0 := by
  have hr := r_pos ht n A
  have g := ((r_der hn ht hs H).fun_inv (by simpa using hr.ne')).fun_smul (rawD t n A H)
  simp only [zero_smul,add_zero] at g
  simp only [angle_eq t n (A+_ • H)]
  convert g using 1 <;> try rfl
  rw [vel,sub_eq_add_neg,← neg_smul,raw_eq ht n A,smul_smul]
  congr 2
  unfold ratio
  field_simp

lemma chiD {f : ℝ → Cart d} {V : Cart d} (h : HasDerivAt f V 0) :
    HasDerivAt (fun s => chi (f s)) (diffcut (f 0).2.2 V.2.2) 0 := by
  have e := (rightD (rightD h)).norm_sq
  convert (posSq_der _).comp 0 (e.const_sub 1) using 1 <;> try rfl
  unfold diffcut;ring

lemma coordD {f : ℝ → Vec (Fin d)} {V : Vect d} (h : HasDerivAt f V 0) (i) :
    HasDerivAt (fun s => f s i) (V i) 0 :=
  (EuclideanSpace.proj i : Vect d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h
end

/-! ## The normal and tangential forms -/

section
open Flux

def pickQ (p : Cart d) := ⟪p.1,axis d⟫
def unitU (p : Cart d) := formU (liftN d) p.1 p.2.1 p.2.2 (pickQ p)
def derivU (p V : Cart d) :=
  du (liftN d) p.1 p.2.1 p.2.2 (pickQ p) V.1 V.2.1 V.2.2 (pickQ V)
def gain (p : Cart d) := 3 * pickQ p * (-⟪p.1,unitU p⟫)
def coefW (j : Fin d) (p : Cart d) := (chi p * p.2.1 j) • unitU p
def coefB (i : Fin d) (p : Cart d) := chi p * gain p * p.2.1 i
/- The normal form em fixes the wall value. Both free indices of bm will
be projected tangentially, so this correction contributes zero at the
wall. Its alternating derivative supplies the two terms in mainB. -/
def em (i : Fin d) (p X : Cart d) :=
  chi p * form p.1 (unitU p) X.1 (p.2.1 i) (X.2.1 i)
def bm (i j : Fin d) (p X : Cart d) :=
  ⟪coefW j p,liftN d i (residual p X).2.2⟫ + coefB i p * (residual p X).2.1 j

lemma em_lin (i : Fin d) (p : Cart d) : IsLinearMap ℝ (em i p) := by
  constructor
  · intro X Y
    simp only [em,form,cross,Prod.fst_add,Prod.snd_add,PiLp.add_apply,smul_add,add_smul,
      inner_sub_right,inner_add_right];ring
  · intro a X
    simp only [em,form,cross,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,
      inner_sub_right,real_inner_smul_right];ring

lemma bm_lin (i j : Fin d) (p : Cart d) : IsLinearMap ℝ (bm i j p) := by
  constructor
  · intro X Y
    have e : residual p (X+Y) = residual p X + residual p Y := by
      have z : cip p (X+Y) = cip p X + cip p Y := by
        simp only [cip,Prod.fst_add,Prod.snd_add,inner_add_right];ring
      rw [residual,z,add_smul,residual,residual];abel
    simp only [bm,e,Prod.fst_add,Prod.snd_add,map_add,inner_add_right,PiLp.add_apply];ring
  · intro a X
    have e : residual p (a • X) = a • residual p X := by
      rw [residual,cip_mul,residual,smul_sub,smul_smul]
    simp only [bm,e,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
      PiLp.smul_apply,smul_eq_mul];ring
end

section
open Flux

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → Vect d} {p X : E → Cart d}
lemma vcoord_c (h : ContDiff ℝ 1 u) (i) : ContDiff ℝ 1 (fun x => u x i) :=
  contDiff_euclidean.mp h i
lemma lift_c (h : ContDiff ℝ 1 u) (i) : ContDiff ℝ 1 (fun x => liftN d i (u x)) :=
  (liftN d i).toContinuousLinearMap.contDiff.comp h
lemma unitU_c (h : ContDiff ℝ 1 p) : ContDiff ℝ 1 (fun x => unitU (p x)) :=
  (ContDiff.sum fun i _ => (vcoord_c h.snd.fst i).smul (lift_c h.snd.snd i)).sub
    ((h.fst.inner ℝ contDiff_const).smul h.fst)
lemma coefW_c (j : Fin d) : ContDiff ℝ 1 (coefW j) :=
  (chi_c.mul (vcoord_c contDiff_id.snd.fst j)).smul (unitU_c contDiff_id)
lemma coefB_c (i : Fin d) : ContDiff ℝ 1 (coefB i) := by
  have h : ContDiff ℝ 1 (fun x : Cart d => x) := contDiff_id
  have c := h.fst.inner ℝ (contDiff_const (c:=axis d))
  exact (chi_c.mul ((contDiff_const.mul c).mul (h.fst.inner ℝ (unitU_c h)).neg)).mul
    (vcoord_c h.snd.fst i)
lemma em_c (i : Fin d) (h : ContDiff ℝ 1 p) (g : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (fun x => em i (p x) (X x)) :=
  (chi_c.comp h).mul ((unitU_c h).inner ℝ (((vcoord_c h.snd.fst i).smul g.fst).sub
    ((vcoord_c g.snd.fst i).smul h.fst)))
lemma bm_c (i j : Fin d) (h : ContDiff ℝ 1 p) (g : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (fun x => bm i j (p x) (X x)) := by
  have y : ContDiff ℝ 1 (fun x => residual (p x) (X x)) :=
    g.sub (((h.fst.inner ℝ g.fst).add (h.snd.fst.inner ℝ g.snd.fst)).smul h)
  exact (((coefW_c j).comp h).inner ℝ (lift_c y.snd.snd i)).add
    (((coefB_c i).comp h).mul (vcoord_c y.snd.fst j))
end
end

/-! ## Exterior derivative of the normal term -/

section
open Flux

abbrev Mode (d : ℕ) := Cart d → Cart d → ℝ
def fdM (m : Mode d) (p V X : Cart d) := fderiv ℝ (fun q => m q X) p V
def skewM (m : Mode d) (p : Cart d) (r : ℝ) (X Y : Cart d) :=
  fdM m p (vel p r X) Y - fdM m p (vel p r Y) X
def skewE (p : Cart d) (r : ℝ) (N : Cart d) (X : Fin d → Cart d) :=
  ∑ i, skewM (em i) p r (X i) N
def skewB (p : Cart d) (r : ℝ) (X : Fin d → Cart d) :=
  ∑ i, ∑ j, skewM (bm i j) p r (X i) (X j)

variable {f : ℝ → Cart d} {V : Cart d}

lemma pickD (h : HasDerivAt f V 0) : HasDerivAt (fun s => pickQ (f s)) (pickQ V) 0 := by
  simpa only [inner_zero_right,zero_add] using!
    (leftD h).inner ℝ (hasDerivAt_const _ (axis d))

lemma unitD (h : HasDerivAt f V 0) : HasDerivAt (fun s => unitU (f s)) (derivU (f 0) V) 0 := by
  have a (i) : HasDerivAt (fun s => liftN d i (f s).2.2) (liftN d i V.2.2) 0 :=
    (liftN d i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (rightD (rightD h))
  have b := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (coordD (leftD (rightD h)) i).fun_smul (a i)
  convert b.sub ((pickD h).fun_smul (leftD h)) using 1 <;> try rfl
  simp only [derivU,du,act,Finset.sum_add_distrib];abel
end

section
open Flux

lemma fd_em (i : Fin d) (p V X : Cart d) :
    fdM (em i) p V X =
    diffcut p.2.2 V.2.2 * form p.1 (unitU p) X.1 (p.2.1 i) (X.2.1 i) +
    chi p * (⟪derivU p V,cross p.1 X.1 (p.2.1 i) (X.2.1 i)⟫ +
      ⟪unitU p,cross V.1 X.1 (V.2.1 i) (X.2.1 i)⟫) := by
  have h := line_d p V
  have a : HasDerivAt (fun s : ℝ => cross (p+s • V).1 X.1 ((p+s • V).2.1 i) (X.2.1 i))
      (cross V.1 X.1 (V.2.1 i) (X.2.1 i)) 0 :=
    ((coordD (leftD (rightD h)) i).smul_const X.1).sub ((leftD h).const_smul (X.2.1 i))
  have b := (chiD h).mul ((unitD h).inner ℝ a)
  simp only [zero_smul,add_zero] at b
  have y := (d_at_zero _ (em_c i contDiff_id (contDiff_const (c:=X))) p V).unique b
  unfold fdM
  change fderiv ℝ (fun x => em i (id x) X) p V = _
  rw [y]
  unfold form
  ring
end

section
open Flux

def jacM (i : Fin d) (p D N : Cart d) (a y : ℝ) :=
  Flux.jac p.1 N.1 D.1 (unitU p) (a • unitU p + derivU p D) (y • unitU p + derivU p N)
    (p.2.1 i) (N.2.1 i) (D.2.1 i)
def cutM (i : Fin d) (p D N : Cart d) :=
  diffcut p.2.2 D.2.2 * form p.1 (unitU p) N.1 (p.2.1 i) (N.2.1 i) -
  diffcut p.2.2 N.2.2 * form p.1 (unitU p) D.1 (p.2.1 i) (D.2.1 i)

set_option maxHeartbeats 1200000 in
lemma em_skew0 (i : Fin d) (p D N : Cart d) (a y r : ℝ) :
    fdM (em i) p D (r • (N + y • p)) - fdM (em i) p N (r • (D + a • p)) =
      r * (chi p * jacM i p D N a y + cutM i p D N) := by
  simp only [fd_em,jacM,cutM,Flux.jac,form,cross,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring
end

section
open Flux

def mainE (p N : Cart d) (D : Fin d → Cart d) (a : Vect d) (y : ℝ) :=
  chi p * (∑ i, jacM i p (D i) N (a i) y) + ∑ i, cutM i p (D i) N

lemma sumE (p : Cart d) {r : ℝ} (hr : 0 < r) (H : Cart d) (X : Fin d → Cart d) :
    skewE p r H X = r * mainE p (vel p r H) (fun i => vel p r (X i))
      (vec (fun i => ratio p r (X i))) (ratio p r H) := by
  simp only [mainE,Finset.mul_sum,← Finset.sum_add_distrib,skewE]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := em_skew0 i p (vel p r (X i)) (vel p r H) (ratio p r (X i)) (ratio p r H) r
  simp only [vel_add,smul_inv_smul₀ hr.ne'] at a
  exact a
end

/-! ## Exterior derivative of the tangential correction -/

section
open Flux

def drV (p V X : Cart d) := -(cip p X • V + cip V X • p)

lemma resD {f : ℝ → Cart d} {V : Cart d} (h : HasDerivAt f V 0) (X : Cart d) :
    HasDerivAt (fun s => residual (f s) X) (drV (f 0) V X) 0 := by
  simpa only [zero_sub] using! (hasDerivAt_const (0:ℝ) X).sub ((cipD h X).fun_smul h)

lemma cip_vel_sym (p : Cart d) (r : ℝ) (X Y : Cart d) :
    cip (vel p r X) Y = cip (vel p r Y) X := by
  rw [cip_swap,cip_swap (vel p r Y)]
  simp only [vel,cip_minus,cip_mul,ratio]
  rw [cip_swap X p,cip_swap Y p,cip_swap X Y];ring

/- The differential of the radius has symmetric mixed derivatives.
After antisymmetrizing, the remaining terms have a single radial factor. -/
lemma dr_skew (p : Cart d) {r : ℝ} (hr : 0 < r) (X Y : Cart d) :
    drV p (vel p r X) Y - drV p (vel p r Y) X =
      r • (ratio p r X • vel p r Y - ratio p r Y • vel p r X) := by
  rw [drV,drV,cip_vel_sym p r X Y,smul_sub,smul_smul,smul_smul,
    ratio,ratio,mul_inv_cancel_left₀ hr.ne',mul_inv_cancel_left₀ hr.ne']
  abel
end

section
open Flux

def braces (i j : Fin d) (p X : Cart d) :=
  ⟪coefW j p,liftN d i X.2.2⟫ + coefB i p * X.2.1 j
def bCost (i j : Fin d) (p V X : Cart d) :=
  ⟪fderiv ℝ (coefW j) p V,liftN d i X.2.2⟫ + fderiv ℝ (coefB i) p V * X.2.1 j

lemma fd_bm (i j : Fin d) (p V X : Cart d) :
    fdM (bm i j) p V X = bCost i j p V (residual p X) + braces i j p (drV p V X) := by
  have h := line_d p V
  have a : HasDerivAt (fun s : ℝ => liftN d i (residual (p+s • V) X).2.2)
      (liftN d i (drV p V X).2.2) 0 := by
    have k := rightD (rightD (resD h X))
    simp only [zero_smul,add_zero] at k
    exact (liftN d i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 k
  have c := coordD (leftD (rightD (resD h X))) j
  have t := (((coefW_c j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 h).inner ℝ a
  have u := t.add ((d_at_zero _ (coefB_c i) p V).mul c)
  simp only [Function.comp_apply,zero_smul,add_zero] at u
  have y := (d_at_zero _ (bm_c i j contDiff_id (contDiff_const (c:=X))) p V).unique u
  change fderiv ℝ (fun x => bm i j (id x) X) p V = _
  rw [y]
  unfold bCost braces
  ring
end

section
open Flux

lemma brace_sub (i j : Fin d) (p X Y : Cart d) :
    braces i j p (X-Y) = braces i j p X - braces i j p Y := by
  simp only [braces,Prod.fst_sub,Prod.snd_sub,map_sub,inner_sub_right,PiLp.sub_apply];ring

lemma brace_scale (i j : Fin d) (p X : Cart d) (r : ℝ) :
    braces i j p (r • X) = r * braces i j p X := by
  simp only [braces,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
    PiLp.smul_apply,smul_eq_mul];ring

lemma bc_scale (i j : Fin d) (p V X : Cart d) (r : ℝ) :
    bCost i j p V (r • X) = r * bCost i j p V X := by
  simp only [bCost,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
    PiLp.smul_apply,smul_eq_mul];ring

lemma bm_skew (i j : Fin d) (p : Cart d) {r : ℝ} (hr : 0 < r) (X Y : Cart d) :
    skewM (bm i j) p r X Y = r * ((ratio p r X * braces i j p (vel p r Y) -
      ratio p r Y * braces i j p (vel p r X)) + (bCost i j p (vel p r X) (vel p r Y) -
      bCost i j p (vel p r Y) (vel p r X))) := by
  rw [skewM,fd_bm,fd_bm,residual_eq p hr,residual_eq p hr,bc_scale,bc_scale]
  have e := congrArg (braces i j p) (dr_skew p hr X Y)
  rw [brace_sub,brace_scale,brace_sub,brace_scale,brace_scale] at e
  linear_combination e
end

section
open Flux

def mainB (p : Cart d) (D : Fin d → Cart d) (a : Vect d) :=
  chi p * (twist p.2.1 a (col (liftN d) (fun i => (D i).2.2)) (unitU p) +
    gain p * skew p.2.1 a (fun i => (D i).2.1))

def errorB (p : Cart d) (D : Fin d → Cart d) :=
  ∑ i, ∑ j, (bCost i j p (D i) (D j) - bCost i j p (D j) (D i))

lemma brace_twist (p : Cart d) (D : Fin d → Cart d) (a : Vect d) :
    ∑ i, ∑ j, (a i * braces i j p (D j) - a j * braces i j p (D i)) = mainB p D a := by
  rw [sum_switch (fun i j => a i * braces i j p (D j)) (fun i j => a j * braces i j p (D i))]
  simp only [mainB,twist,skew,col,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [braces,coefW,coefB,real_inner_smul_left]
  rw [real_inner_comm (unitU p) (liftN d i (D j).2.2),
    real_inner_comm (unitU p) (liftN d j (D j).2.2)]
  ring

lemma sumB (p : Cart d) {r : ℝ} (hr : 0 < r) (X : Fin d → Cart d) :
    let D := fun i => vel p r (X i)
    let a := vec (fun i => ratio p r (X i))
    skewB p r X = r * (mainB p D a + errorB p D) := by
  intro D a
  rw [← brace_twist]
  simp only [skewB,bm_skew _ _ p hr,← Finset.mul_sum,Finset.sum_add_distrib]
  rfl
end

/-! ## Bounding the derivatives of the tangential coefficients -/

section
open Flux

def BoundB (d : ℕ) (C : ℝ) :=
  ∀ (p : Cart d), ‖p‖ ≤ 1 → ∀ i, ‖fderiv ℝ (coefW i) p‖ ≤ C ∧
    ‖fderiv ℝ (coefB i) p‖ ≤ C

lemma boundB (d : ℕ) : ∃ C, 0 ≤ C ∧ BoundB d C := by
  let u := fun (p : Cart d) (i : Fin d) => (fderiv ℝ (coefW i) p,fderiv ℝ (coefB i) p)
  have c : Continuous u := continuous_pi fun i =>
    ((coefW_c i).continuous_fderiv one_ne_zero).prodMk ((coefB_c i).continuous_fderiv one_ne_zero)
  obtain ⟨C,h,b⟩ := cont_image_bound c.norm 1
  refine ⟨C,h,fun p hp i => ?_⟩
  have e := (norm_le_pi_norm (u p) i).trans ((le_abs_self _).trans (b p hp))
  rw [Prod.norm_def,max_le_iff] at e
  exact e

lemma bound_cost {C T : ℝ} (c : BoundB d C) (i j : Fin d) {p V X : Cart d}
    (hp : ‖p‖ ≤ 1) (hv : ‖V‖ ≤ T) (hx : ‖X‖ ≤ T) :
    |bCost i j p V X| ≤ 3*C*T^2 := by
  have a := ((fderiv ℝ (coefW j) p).le_opNorm V).trans
    (mul_le_mul (c p hp j).1 hv (norm_nonneg _) ((norm_nonneg _).trans (c p hp j).1))
  have b := ((fderiv ℝ (coefB i) p).le_opNorm V).trans
    (mul_le_mul (c p hp i).2 hv (norm_nonneg _) ((norm_nonneg _).trans (c p hp i).2))
  rw [Real.norm_eq_abs] at b
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hx
  refine (plusB (ipB a ((lift_len i _).trans (mul_le_mul_of_nonneg_left hx.2.2 two_pos.le)))
    (mulB b ((leCoord _ j).trans hx.2.1))).trans_eq ?_
  ring
end

section
open Flux

def mLoss (p X : Cart d) := loss p.2.2 X.2.2 X.1 X.2.1

lemma angular_le {p : Cart d} (u : cip p p = 1) (w : ‖p.2.2‖ ≤ 1) : ‖p‖ ≤ 1 := by
  simp only [cip,real_inner_self_eq_norm_sq] at u
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨by nlinarith [sq_nonneg ‖p.2.1‖],by nlinarith [sq_nonneg ‖p.1‖],w⟩

lemma error_bound (dim : Fintype.card (Fin d) ≤ 3) {C : ℝ} (hc : 0 ≤ C)
    (c : BoundB d C) {p : Cart d} (u : cip p p = 1) (w : ‖p.2.2‖ ≤ 1) (D : Fin d → Cart d) :
    |errorB p D| ≤ 432*C*∑ i, mLoss p (D i) := by
  let s := ∑ i, mLoss p (D i)
  have a : 0 ≤ s := Finset.sum_nonneg fun _ _ => loss_nonneg _ _ _ _
  let T := Real.sqrt (8*s)
  have b : 0 ≤ T := Real.sqrt_nonneg _
  have y : T^2 = 8*s := Real.sq_sqrt (by positivity)
  have e (i) : ‖D i‖ ≤ T := by
    have k := (loss_control p.2.2 (D i).2.2 (D i).1 (D i).2.1 w).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i => mLoss p (D i))
        (fun i _ => loss_nonneg _ _ _ _) (Finset.mem_univ i)) (by norm_num))
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [y,k,b,sq_nonneg ‖(D i).1‖,
      sq_nonneg ‖(D i).2.1‖,sq_nonneg ‖(D i).2.2‖]
  have z (i j k l) := bound_cost c i j (angular_le u w) (e k) (e l)
  refine (absum3 dim (by positivity) fun i => absum3 dim (by positivity)
    fun j => minusB (z i j i j) (z i j j i)).trans_eq ?_
  rw [y]
  unfold s
  ring
end

/-! ## Application of the compatible jet inequality -/

section
open Flux

variable {W : JetW d} {n : Row d}
def alphaV (p : Cart d) (r : ℝ) (X : Fin d → Cart d) :=
  vec (fun i => ratio p r (X i))
def QV (D : Fin d → Cart d) := vec (fun i => pickQ (D i))

lemma jetOK.vel_curl (h : jetOK W) (n : Row d) (p : Cart d) (r : ℝ) (i j) :
    rot p.2.1 (alphaV p r (tg n W)) i j =
    (vel p r (tg n W j)).2.1 i - (vel p r (tg n W i)).2.1 j := by
  simp only [rot,alphaV,vec,WithLp.ofLp_toLp,vel,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [h.curl j i]
  ring

lemma jetOK.vel_comp (h : jetOK W) (n : Row d) (p : Cart d) (r : ℝ) :
    (vel p r (nor n W)).2.1 + ratio p r (nor n W) • p.2.1 =
    ⟪p.1,axis d⟫ • alphaV p r (tg n W) + QV (fun i => vel p r (tg n W i)) := by
  ext i
  simp only [alphaV,QV,vec,pickQ,vel,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    inner_sub_left,real_inner_smul_left]
  rw [h.comp i]
  ring

lemma jetOK.vel_mixed (h : jetOK W) (hn : frameOK n) (p : Cart d) (r : ℝ) :
    (vel p r (nor n W)).1 + ratio p r (nor n W) • p.1 =
    act (liftN d) (alphaV p r (tg n W)) p.2.2 +
    diag (liftN d) (fun i => (vel p r (tg n W i)).2.2) := by
  simp only [vel,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,sub_add_cancel,
    h.mixed hn,act,diag,Finset.smul_sum,map_sub,map_smul,← Finset.sum_add_distrib,
    alphaV,vec,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel
end

section
open Flux

lemma jetOK.link (dim : Fintype.card (Fin d) ≤ 3) {W : JetW d} {n : Row d}
    (h : jetOK W) (hn : frameOK n) {p : Cart d} (u : cip p p = 1) (r : ℝ) :
    let N := vel p r (nor n W)
    let D := fun i => vel p r (tg n W i)
    let a := alphaV p r (tg n W)
    mainE p N D a (ratio p r (nor n W)) - mainB p D a ≤
      mLoss p N + 8000000000 * ∑ i, mLoss p (D i) := by
  intro N D a
  have un : ‖p.1‖^2 + ‖p.2.1‖^2 = 1 := by simpa [cip] using u
  have e := corrected_flux dim (liftN d) lift_len act_len p.1 N.1 (axis d)
    p.2.1 p.2.2 N.2.1 N.2.2 a (QV D) (ratio p r (nor n W))
    (fun i => (D i).1) (fun i => (D i).2.1) (fun i => (D i).2.2)
    (axis_len d) (fun _ => rfl) un (cip_vel u r (nor n W))
    (fun i => cip_vel u r (tg n W i)) (h.vel_curl n p r) (h.vel_mixed hn p r)
    (h.vel_comp n p r)
  dsimp only at e
  refine le_trans (le_of_eq ?_) e
  have y (b j t s k : ℝ) : b*j + k - b*(t+s) = b*(j-t-s)+k := by ring
  exact y (chi p) (∑ i, jacM i p (D i) N (a i) (ratio p r (nor n W)))
    (twist p.2.1 a (col (liftN d) (fun i => (D i).2.2)) (unitU p))
    (gain p * skew p.2.1 a (fun i => (D i).2.1)) (∑ i, cutM i p (D i) N)
end

section
open Flux

def costK (C : ℝ) := 8000000000 + 432*C

lemma jetOK.bound (dim : Fintype.card (Fin d) ≤ 3) {W : JetW d} {n : Row d}
    (h : jetOK W) (hn : frameOK n) {C : ℝ} (hc : 0 ≤ C) (c : BoundB d C)
    {p : Cart d} (u : cip p p = 1) (w : ‖p.2.2‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    skewE p r (nor n W) (tg n W) - skewB p r (tg n W) ≤
    r * lossD p r (nor n W) + (1+costK C) * ∑ i, r * lossD p r (tg n W i) := by
  let D := fun i => vel p r (tg n W i)
  have e := h.link dim hn u r
  have k := (abs_le.mp (error_bound dim hc c u w D)).1
  have y : 0 ≤ ∑ i, mLoss p (D i) := Finset.sum_nonneg fun _ _ => loss_nonneg _ _ _ _
  dsimp only at e
  rw [sumE _ hr,sumB _ hr,← Finset.mul_sum]
  change r * mainE p _ D (alphaV p r (tg n W)) _ -
    r * (mainB p D (alphaV p r (tg n W)) + errorB p D) ≤
    r * mLoss p (vel p r (nor n W)) + (1+costK C) * (r * ∑ i, mLoss p (D i))
  rw [← mul_sub,mul_left_comm (1+costK C),← mul_add,costK]
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold D at *
  linarith only [e,k,y]

lemma jetOK.active (dim : Fintype.card (Fin d) ≤ 3) {W : JetW d} {n : Row d}
    (h : jetOK W) (hn : frameOK n) {C t : ℝ} (hc : 0 ≤ C) (c : BoundB d C)
    (ht : 0 < t) (A : Mat d) (w : ‖(angle (state t n A)).2.2‖ < 1) :
    let p := angle (state t n A)
    let r := rAux t n A
    skewE p r (nor n W) (tg n W) - skewB p r (tg n W) ≤
      diffE (costK C) t n A W := by
  intro p r
  have s := angle_reg (hn.unit ht A) w
  rw [hn.energy]
  simp only [fun H => loss_raw hn ht A H s]
  exact h.bound dim hn hc c (cip_unit (hn.unit ht A) s.le) w.le (r_pos ht _ _)
end

/-! ## Assembly of the alternating tensor in fixed coordinates -/

section
open Flux

def smoothQ (Q : Tab d) := ∀ k l i j, ContDiff ℝ 1 (Q k l i j)
structure FitsQ (t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) (Q : Tab d) (e b : ℝ) : Prop where
  c : smoothQ Q
  edge : edgeQ Q (state t n A) W = e
  bulk : bulkQ Q t n A W = b

variable {t : ℝ} {n : Row d} {A : Mat d} {W : JetW d}

lemma FitsQ.sub {Q R : Tab d} {e b f c : ℝ}
    (x : FitsQ t n A W Q e b) (y : FitsQ t n A W R f c) :
    FitsQ t n A W (Q-R) (e-f) (b-c) := by
  refine ⟨fun k l i j => (x.c k l i j).sub (y.c k l i j),?_,?_⟩
  · simp only [← x.edge,← y.edge,edgeQ,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  · rw [← x.bulk,← y.bulk]
    have a (k l i j z) := fderiv_sub ((x.c k l i j).differentiable one_ne_zero z)
      ((y.c k l i j).differentiable one_ne_zero z)
    simp only [bulkQ,coreQ,Pi.sub_apply,a,sub_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

lemma FitsQ.sum {J : Type} [Fintype J] {Q : J → Tab d} {e b : J → ℝ}
    (h : ∀ a, FitsQ t n A W (Q a) (e a) (b a)) :
    FitsQ t n A W (∑ a, Q a) (∑ a, e a) (∑ a, b a) := by
  have v (k l i j) : (∑ a, Q a) k l i j = ∑ a, Q a k l i j := by
    simp only [Finset.sum_apply]
  refine ⟨fun k l i j => by
    have w : ContDiff ℝ 1 (fun x => ∑ a, Q a k l i j x) := ContDiff.sum fun a _ => (h a).c k l i j
    convert w using 1
    ext;simp [Finset.sum_apply],?_,?_⟩
  · simp only [fun a => (h a).edge.symm,edgeQ,Finset.sum_apply,Finset.sum_mul]
    rw [swap4]
  · have a (k l i j z) := fderiv_sum (u:=Finset.univ) fun u _ =>
      ((h u).c k l i j).differentiable one_ne_zero z
    simp only [fun a => (h a).bulk.symm,bulkQ,coreQ,v,a,sum_apply,
      Finset.sum_mul,← Finset.sum_sub_distrib]
    rw [swap4]
end

section
open Flux

abbrev Way (d : ℕ) := Row d → Row d
def elemM (i j : Fin d) : Mat d := fun a b => if a=i ∧ b=j then 1 else 0
def viewM (m : Mode d) (H : Mat d) (z : Datum d) :=
  m (angle z) (raw z.1 H 0)
def blade (u v : Way d) (m : Mode d) : Tab d := fun k l i j z =>
  u z.1 k * v z.1 l * viewM m (elemM i j) z

structure ModeOK (m : Mode d) : Prop where
  lin : ∀ p, IsLinearMap ℝ (m p)
  cont : ContDiff ℝ 1 (fun z : Cart d × Cart d => m z.1 z.2)

lemma em_ok (i : Fin d) : ModeOK (em i) := ⟨em_lin i,em_c _ contDiff_fst contDiff_snd⟩
lemma bm_ok (i j : Fin d) : ModeOK (bm i j) := ⟨bm_lin i j,bm_c _ _ contDiff_fst contDiff_snd⟩

variable {m : Mode d} {u v : Way d}
lemma ModeOK.c (h : ModeOK m) (X : Cart d) : ContDiff ℝ 1 (fun p => m p X) :=
  h.cont.comp (contDiff_id.prodMk contDiff_const)
lemma ModeOK.view (h : ModeOK m) (H : Mat d) : ContDiff ℝ 1 (viewM m H) :=
  h.cont.comp (angle_c.prodMk (raw_c.comp (contDiff_fst.prodMk (contDiff_const (c:=(H,0))))))
lemma ModeOK.blade (h : ModeOK m) (a : ContDiff ℝ 1 u) (b : ContDiff ℝ 1 v) :
    smoothQ (Bingham.blade u v m) := fun k l _ _ =>
  (((contDiff_pi.mp a k).comp contDiff_fst).mul
    ((contDiff_pi.mp b l).comp contDiff_fst)).mul (h.view _)

lemma elemM_eq (H : Mat d) : ∑ i, ∑ j, H i j • elemM i j = H := by
  ext a b
  simp [Finset.sum_apply,elemM,ite_and]

lemma ModeOK.eval (h : ModeOK m) (z : Datum d) (H : Mat d) :
    ∑ i, ∑ j, viewM m (elemM i j) z * H i j = viewM m H z := by
  let L := (IsLinearMap.mk' _ (h.lin (angle z))).comp (rawL z.1)
  have a := congrArg L (elemM_eq H)
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm (H _ _)] at a
  exact a
end

section
open Flux

variable {m : Mode d}

lemma ModeOK.mix (h : ModeOK m) (z : Datum d) (W : JetW d) (v : Row d) :
    ∑ k, v k * viewM m (W k) z = viewM m (mixJ W v) z := by
  let L := (IsLinearMap.mk' _ (h.lin (angle z))).comp (rawL z.1)
  change ∑ k, v k * L (W k) = L (∑ k, v k • W k)
  simp only [map_sum,map_smul,smul_eq_mul]

lemma ModeOK.row (h : ModeOK m) (z : Datum d) (W : JetW d) (u v : Way d) (k) :
    ∑ l, ∑ i, ∑ j, Bingham.blade u v m k l i j z * W l i j =
      u z.1 k * viewM m (mixJ W (v z.1)) z := by
  rw [← h.mix]
  simp only [Bingham.blade,mul_assoc,← Finset.mul_sum,h.eval]

lemma blade_swap (u v : Way d) (m : Mode d) (k l i j) :
    Bingham.blade u v m k l i j = Bingham.blade v u m l k i j := by
  ext;unfold blade;rw [mul_comm (u _ _)]

lemma ModeOK.side (h : ModeOK m) (z : Datum d) (W : JetW d) (u v : Way d) :
    ∑ k, ∑ l, ∑ i, ∑ j, Bingham.blade u v m k l i j z * (z.1 k * W l i j) =
      rdot (u z.1) z.1 * viewM m (mixJ W (v z.1)) z := by
  rw [rdot_swap]
  simp only [mul_left_comm (Bingham.blade _ _ _ _ _ _ _ _),← Finset.mul_sum,h.row,rdot,Finset.sum_mul,mul_assoc]
end

section
open Flux

lemma step_mix (t : ℝ) (A : Mat d) (W : JetW d) (u : Row d) :
    stepZ t A (mixJ W u) = ∑ k, u k • stepZ t A (W k) := by
  ext
  · simp [stepZ,Prod.fst_sum,Finset.sum_apply]
  · simp [stepZ,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,mix_ds]
  · simp only [stepZ,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,dtail,mix_pair,
      Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_div,← mul_div_assoc,mul_neg]
    simp only [mul_comm,mul_left_comm]

def dirM (m : Mode d) (t : ℝ) (n : Row d) (A X Y : Mat d) :=
  fderiv ℝ (viewM m Y) (state t n A) (stepZ t A X)
def dirAlt (m : Mode d) (t : ℝ) (n : Row d) (A X Y : Mat d) :=
  dirM m t n A X Y - dirM m t n A Y X

lemma stateQ {q : Datum d → ℝ} (c : ContDiff ℝ 1 q) {t : ℝ} (ht : 0 < t)
    (n : Row d) (A H : Mat d) :
    HasDerivAt (fun s : ℝ => q (state t n (A+s • H)))
      (fderiv ℝ q (state t n A) (stepZ t A H)) 0 := by
  have a := ((c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    (stepZ_der ht n A H))
  simpa only [Function.comp_def,zero_smul,add_zero] using! a
end

section
open Flux

variable {m : Mode d} {u v : Way d} {t : ℝ}

def partQ (Q : Tab d) (t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) :=
  ∑ k, ∑ l, ∑ i, ∑ j, fderiv ℝ (Q k l i j) (state t n A) (stepZ t A (W k)) * W l i j

lemma blade_part (h : ModeOK m) (a : ContDiff ℝ 1 u) (b : ContDiff ℝ 1 v)
    (ht : 0 < t) (n : Row d) (A : Mat d) (W : JetW d) :
    partQ (blade u v m) t n A W = dirM m t n A (mixJ W (u n)) (mixJ W (v n)) := by
  rw [partQ,dirM,step_mix,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul]
  have e := HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
        (stateQ (h.blade a b k l i j) ht n A (W k)).mul_const (W l i j)
  have p := (stateQ (h.view (mixJ W (v n))) ht n A (W k)).const_mul (u n k)
  apply e.unique
  simpa only [h.row] using! p

lemma blade_edge (h : ModeOK m) (z : Datum d) (W : JetW d) (u v : Way d) :
    edgeQ (blade u v m) z W =
      rdot (u z.1) z.1 * viewM m (mixJ W (v z.1)) z -
      rdot (v z.1) z.1 * viewM m (mixJ W (u z.1)) z := by
  simp only [edgeQ,mul_sub,Finset.sum_sub_distrib,h.side]
  congr 1
  simp only [blade_swap u v]
  rw [Finset.sum_comm,h.side]
end

section
open Flux

variable {m : Mode d} {u v : Way d} {t : ℝ} {n : Row d}
lemma blade_bulk (h : ModeOK m) (a : ContDiff ℝ 1 u) (b : ContDiff ℝ 1 v)
    (ht : 0 < t) (n : Row d) (A : Mat d) (W : JetW d) :
    bulkQ (blade u v m) t n A W = dirAlt m t n A (mixJ W (u n)) (mixJ W (v n)) := by
  rw [dirAlt,← blade_part h a b ht,← blade_part h b a ht]
  simp only [bulkQ,coreQ,Finset.sum_sub_distrib,partQ]
  congr 1
  rw [Finset.sum_comm]
  simp only [blade_swap u v]

def tanWay (i : Fin d) : Way d := fun n => tp n i
lemma way_c (i : Fin d) : ContDiff ℝ 1 (tanWay i) := by
  unfold tanWay tp
  fun_prop

lemma em_fit (ht : 0 < t) (hn : frameOK n) (A : Mat d) (W : JetW d) (i) :
    FitsQ t n A W (blade (tanWay i) id (em i))
      (-em i (angle (state t n A)) (tg n W i)) (dirAlt (em i) t n A
        (mixJ W (tp n i)) (mixJ W n)) := by
  refine ⟨(em_ok _).blade (way_c i) contDiff_id,?_,
    blade_bulk (em_ok _) (way_c i) contDiff_id ht n A W⟩
  rw [blade_edge (em_ok _)]
  simp only [state,tanWay,id_eq,hn.orth,zero_mul,zero_sub,
    show rdot n n = 1 by simpa [rdot,frameOK,sq] using hn,one_mul]
  rfl

lemma bm_fit (ht : 0 < t) (hn : frameOK n) (A : Mat d) (W : JetW d) (i j) :
    FitsQ t n A W (blade (tanWay i) (tanWay j) (bm i j)) 0
      (dirAlt (bm i j) t n A (mixJ W (tp n i)) (mixJ W (tp n j))) := by
  refine ⟨(bm_ok _ _).blade (way_c i) (way_c j),?_,
    blade_bulk (bm_ok _ _) (way_c i) (way_c j) ht n A W⟩
  rw [blade_edge (bm_ok _ _)]
  simp [state,tanWay,hn.orth]
end

section
open Flux

def fluxTab (d : ℕ) : Tab d :=
  (∑ i, blade (tanWay i) id (em i)) -
  ∑ i, ∑ j, blade (tanWay i) (tanWay j) (bm i j)
def bulkAlt (t : ℝ) (n : Row d) (A : Mat d) (W : JetW d) :=
  (∑ i, dirAlt (em i) t n A (mixJ W (tp n i)) (mixJ W n)) -
  ∑ i, ∑ j, dirAlt (bm i j) t n A (mixJ W (tp n i)) (mixJ W (tp n j))

lemma tab_fit {t : ℝ} (ht : 0 < t) {n : Row d} (hn : frameOK n) (A : Mat d) (W : JetW d) :
    FitsQ t n A W (fluxTab d) (-(∑ i, em i (angle (state t n A)) (tg n W i)))
      (bulkAlt t n A W) := by
  simpa only [Finset.sum_neg_distrib,Finset.sum_const_zero,sub_zero] using!
    (FitsQ.sum (em_fit ht hn A W)).sub
      (FitsQ.sum fun i => FitsQ.sum (bm_fit ht hn A W i))

lemma fluxTab_c (hd : 0 < d) : smoothQ (fluxTab d) := by
  let n : Row d := fun i => if i = ⟨0,hd⟩ then 1 else 0
  have h : frameOK n := by simp [frameOK,n,ite_pow]
  exact (tab_fit one_pos h 0 0).c
end

/-! ## Volume inequality on the active and inactive sets -/

section
open Flux

variable {t : ℝ} {n : Row d} {m : Mode d} {A : Mat d}

lemma dir_of_der (h : ModeOK m) (ht : 0 < t) {X : Mat d} {V : Cart d}
    (e : HasDerivAt (fun s : ℝ => angle (state t n (A+s • X))) V 0) (Y : Mat d) :
    dirM m t n A X Y = fdM m (angle (state t n A)) V (raw n Y 0) := by
  have b := ((h.c (raw n Y 0)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 e
  simp only [zero_smul,add_zero] at b
  exact (stateQ (h.view _) ht n A X).unique b

lemma dir_active (h : ModeOK m) (ht : 0 < t) (hn : frameOK n)
    (a : sizeS (state t n A) < 1/2) (X Y : Mat d) :
    dirAlt m t n A X Y = skewM m (angle (state t n A)) (rAux t n A)
      (raw n X 0) (raw n Y 0) := by
  rw [dirAlt,dir_of_der h ht (angleD hn ht a X),dir_of_der h ht (angleD hn ht a Y)]
  rfl

lemma bulk_active (ht : 0 < t) (hn : frameOK n) (a : sizeS (state t n A) < 1/2)
    (W : JetW d) :
    bulkAlt t n A W = skewE (angle (state t n A)) (rAux t n A) (nor n W) (tg n W) -
      skewB (angle (state t n A)) (rAux t n A) (tg n W) := by
  simp only [bulkAlt,fun i => dir_active (em_ok i) ht hn a,
    fun i j => dir_active (bm_ok i j) ht hn a]
  rfl
end

section
open Flux

variable {p : Cart d}

lemma off_chi (w : 1 ≤ ‖p.2.2‖) : chi p = 0 := by
  simp [chi,cut,max_eq_right (by nlinarith : 1 - ‖p.2.2‖^2 ≤ 0)]

lemma off_diff (w : 1 ≤ ‖p.2.2‖) (Z : Vect d) : diffcut p.2.2 Z = 0 := by
  simp [diffcut,max_eq_right (by nlinarith : 1 - ‖p.2.2‖^2 ≤ 0)]

lemma off_der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cart d → E} (c : ContDiff ℝ 1 f) (w : 1 ≤ ‖p.2.2‖) (V : Cart d) :
    fderiv ℝ (fun x => chi x • f x) p V = 0 := by
  have l := line_d p V
  have b := (chiD l).fun_smul
    (((c.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0 l)
  have a := (((chi_c.smul c).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0 l
  simp only [zero_smul,add_zero,off_chi w,off_diff w,Function.comp_apply] at a b
  exact a.unique b

lemma off_w (w : 1 ≤ ‖p.2.2‖) (V : Cart d) (j) : fderiv ℝ (coefW j) p V = 0 := by
  have h : ContDiff ℝ 1 (fun x : Cart d => x) := contDiff_id
  unfold coefW
  simp only [mul_smul]
  exact off_der ((vcoord_c h.snd.fst j).smul (unitU_c h)) w V

lemma off_b (w : 1 ≤ ‖p.2.2‖) (V : Cart d) (i) : fderiv ℝ (coefB i) p V = 0 := by
  have h : ContDiff ℝ 1 (fun x : Cart d => x) := contDiff_id
  have c := h.fst.inner ℝ (contDiff_const (c:=axis d))
  have g : ContDiff ℝ 1 (gain (d:=d)) :=
    (contDiff_const.mul c).mul (h.fst.inner ℝ (unitU_c h)).neg
  unfold coefB
  simp only [mul_assoc]
  exact off_der (g.mul (vcoord_c h.snd.fst i)) w V
end

section
open Flux

lemma off_bm {p : Cart d} (w : 1 ≤ ‖p.2.2‖) (i j) (V X) :
    fdM (bm i j) p V X = 0 := by
  rw [fd_bm,bCost,braces,off_b w,off_w w]
  simp [coefW,coefB,off_chi w]
lemma off_em {p : Cart d} (w : 1 ≤ ‖p.2.2‖) (i) (V X) :
    fdM (em i) p V X = 0 := by
  simp [fd_em,off_diff w,off_chi w]

lemma off_alt {m : Mode d} (h : ModeOK m) {t : ℝ} (ht : 0 < t) {n : Row d} {A : Mat d}
    (e : ∀ V Y, fdM m (angle (state t n A)) V Y = 0) (X Y) : dirAlt m t n A X Y = 0 := by
  have a (H : Mat d) := ((angle_c.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0
    (stepZ_der ht n A H)
  rw [dirAlt,dir_of_der h ht (a X),dir_of_der h ht (a Y),e,e,sub_zero]

lemma flux_bulk (dim : Fintype.card (Fin d) ≤ 3) {C : ℝ} (hc : 0 ≤ C) (c : BoundB d C)
    (t : ℝ) (ht : 0 < t) (n : Row d) (hn : frameOK n) (A : Mat d) (W : JetW d)
    (hw : jetOK W) : bulkQ (fluxTab d) t n A W ≤ diffE (costK C) t n A W := by
  rw [(tab_fit ht hn A W).bulk]
  rcases lt_or_ge ‖(angle (state t n A)).2.2‖ 1 with w|w
  · rw [bulk_active ht hn (angle_reg (hn.unit ht A) w)]
    exact hw.active dim hn hc c ht A w
  · simp only [bulkAlt,fun i => off_alt (em_ok i) ht (off_em w i),
      fun i j => off_alt (bm_ok i j) ht (off_bm w i j),Finset.sum_const_zero,sub_zero]
    exact diff_nn ht (by unfold costK;positivity) (le_of_eq hn) A W
end

/-! ## Boundary value of the primitive and conclusion -/

section
open Flux

/- On the slip subspace the discrepancy depends only on variations of
the tangential part of the normal row. Those variations have already
been controlled by the differentiated zero normal trace in Run.adjustB. -/
def fixG (p : Cart d) : Mat d := fun i j =>
  pickQ p * ((if i=j then ‖p.2.1‖^2 else 0) - p.2.1 i * p.2.1 j)
def fixTab (d : ℕ) : GTab d := fun i j z => fixG (angle z) i j

lemma fix_c (i j : Fin d) : ContDiff ℝ 1 (fixTab d i j) := by
  have h := angle_c (d:=d)
  have c : ContDiff ℝ 1 (fun x : Datum d => if i=j then ‖(angle x).2.1‖^2 else 0) := by
    split_ifs
    · exact h.snd.fst.norm_sq ℝ
    · exact contDiff_const
  exact (h.fst.inner ℝ contDiff_const).mul
    (c.sub ((vcoord_c h.snd.fst i).mul (vcoord_c h.snd.fst j)))

lemma fix_sum (p X : Cart d) (i) : ∑ j, fixG p i j * X.2.1 j =
    pickQ p * (‖p.2.1‖^2 * X.2.1 i - p.2.1 i * ⟪p.2.1,X.2.1⟫) := by
  simp [fixG,ip,sub_mul,mul_sub,ite_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

lemma em_zero {p : Cart d} (w : p.2.2 = 0) (X : Cart d) (i) :
    em i p X = pickQ p * (‖p.1‖^2 * X.2.1 i - p.2.1 i * ⟪p.1,X.1⟫) := by
  have a : unitU p = -(pickQ p • p.1) := by simp [unitU,formU,act,w]
  have b : chi p = 1 := by simp [chi,cut,w]
  rw [em,b,one_mul,a,form,cross,inner_neg_left,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

lemma fix_id {p : Cart d} (u : cip p p = 1) (w : p.2.2 = 0) (X : Cart d) (i) :
    pickQ p * (X.2.1 i - p.2.1 i * cip p X) =
    em i p X + ∑ j, fixG p i j * X.2.1 j := by
  rw [em_zero w,fix_sum,cip]
  simp only [cip,real_inner_self_eq_norm_sq] at u
  linear_combination -pickQ p * X.2.1 i * u
end

section
open Flux

lemma brow_radial (n : Row d) (F H : Mat d) (i) :
    brow n (radialPart F H) i = brow n H i - brow n F i * pair F H := by
  have e : radialPart F H = H - pair F H • F := by
    ext;simp [radialPart,mul_comm]
  have a := (rawL n).map_sub H (pair F H • F)
  rw [map_smul] at a
  rw [e]
  have z := congrArg (fun p : Cart d => p.2.1 i) a
  rw [mul_comm (brow n F i)]
  exact z

lemma slip_angle {n : Row d} {t : ℝ} {A : Mat d} (a : srow n A = 0) :
    (unscale (state t n A)).2.2 = 0 ∧ angle (state t n A) = unscale (state t n A) := by
  have h : (unscale (state t n A)).2.2 = 0 := by
    rw [show unscale (state t n A) = _ from raw_stress n t A]
    simp [raw,a,vec]
  refine ⟨h,?_⟩
  have z : sizeS (state t n A) = 0 := by simp [sizeS,h]
  have b : gammaR 0 = 1 := by norm_num [gammaR,posSq]
  rw [angle,z,b,inv_one,one_smul]

lemma edge_id {n : Row d} (hn : frameOK n) {t : ℝ} (ht : 0 < t) {A : Mat d}
    (a : srow n A = 0) (i) (H : Mat d) :
    qval n (stress t A) * brow n (radialPart (stress t A) H) i =
      em i (angle (state t n A)) (raw n H 0) +
        ∑ j, fixTab d i j (state t n A) * brow n H j := by
  let p := unscale (state t n A)
  obtain ⟨w,e⟩ := slip_angle (t:=t) a
  have u : cip p p = 1 := by simpa [sizeS,w] using! hn.unit ht A
  have b : cip p (raw n H 0) = pair (stress t A) H := by
    have y : cip p (raw n H 0) + ⟪p.2.2,(raw n H 0).2.2⟫ =
        pair (stress t A) H + tailR t A * 0 := hn.iso _ _ _ _
    simpa [p,w] using y
  have x : pickQ p = qval n (stress t A) := axis_raw _ _ _
  simp only [brow_radial,fixTab,e,← b,← x]
  exact fix_id u w (raw n H 0) i
end

section
open Flux

lemma brow_mix (n : Row d) (W : JetW d) (v : Row d) (i) :
    brow n (mixJ W v) i = ∑ k, v k * brow n (W k) i := by
  have y : rawL n (mixJ W v) = ∑ k, v k • rawL n (W k) := by
    simp only [mixJ,map_sum,map_smul]
  have e := congrArg (fun p : Cart d => p.2.1 i) y
  simp [Prod.fst_sum,Prod.snd_sum] at e
  exact e

lemma radial_mix (n : Row d) (F : Mat d) (W : JetW d) (v : Row d) (i) :
    brow n (radialPart F (mixJ W v)) i = ∑ k, v k * brow n (radialPart F (W k)) i := by
  simp only [brow_radial,brow_mix,mix_pair,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  simp only [mul_left_comm]

lemma flux_edge (t : ℝ) (ht : 0 < t) (n : Row d) (hn : frameOK n) (A : Mat d)
    (a : srow n A = 0) (W : JetW d) :
    edgeErr (fluxTab d) (fixTab d) (state t n A) W = 0 := by
  have b : aMain n (stress t A) W = (∑ i, em i (angle (state t n A)) (tg n W i)) +
      aAdjust (tableAt (fixTab d) (state t n A)) n W := by
    simp only [aMain,aAdjust,← radial_mix,← brow_mix,tableAt]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => edge_id hn ht a i (mixJ W (tp n i))
  rw [edgeErr,(tab_fit ht hn A W).edge]
  change -(∑ i, _) + aMain n (stress t A) W - _ = _
  rw [b,neg_add_cancel_left];exact sub_self _
end

section
open Flux

theorem regularity :
    ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin d, ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w := by
  apply complete_of_criterion
  intro d hd
  have hd' : 0 < d := by omega
  have dim : Fintype.card (Fin d) ≤ 3 := by rw [Fintype.card_fin];omega
  obtain ⟨C,hc,c⟩ := boundB d
  have h : FluxTask (costK C) (fluxTab d) (fixTab d) :=
    ⟨fluxTab_c hd',fix_c,flux_edge,flux_bulk dim hc c⟩
  exact ⟨costK C,by unfold costK;positivity,h.criterion⟩
end

end Bingham
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_18333.main := Bingham.regularity
