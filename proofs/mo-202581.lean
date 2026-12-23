import OMAStatements.S_mo_202581
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

-- Problem: Criterion for weak convergence of probability measures on S' or D'
-- Upstream: formal-conjectures statements/mo-202581.lean:0 (declaration OMA.S_mo_202581.main)
-- Credit: @meishijin10086

namespace OMA_mo_202581

open Filter MeasureTheory Set Topology
open scoped Distributions SchwartzMap NNReal ENNReal BigOperators

noncomputable section

/-! ### Stage 1: Rapidly decreasing sequence space s(N) and its strong dual s'(N) -/

/-- The space of rapidly decreasing real sequences. -/
structure RapidSeq where
  val : ℕ → ℝ
  decay : ∀ k : ℕ, ∃ C : ℝ, ∀ j : ℕ, ((j + 1 : ℝ) ^ k) * |val j| ≤ C

namespace RapidSeq

lemma ext {a b : RapidSeq} (h : ∀ j, a.val j = b.val j) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact funext h

instance : Zero RapidSeq where
  zero := ⟨fun _ => 0, fun _ => ⟨0, fun _ => by simp⟩⟩

@[simp] lemma zero_val (j : ℕ) : (0 : RapidSeq).val j = 0 := rfl

instance : Add RapidSeq where
  add a b := ⟨fun j => a.val j + b.val j, fun k => by
    obtain ⟨Ca, hCa⟩ := a.decay k
    obtain ⟨Cb, hCb⟩ := b.decay k
    refine ⟨Ca + Cb, fun j => ?_⟩
    have hpos : (0 : ℝ) ≤ (j + 1 : ℝ) ^ k := by positivity
    calc ((j + 1 : ℝ) ^ k) * |a.val j + b.val j|
        ≤ ((j + 1 : ℝ) ^ k) * (|a.val j| + |b.val j|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hpos
      _ = ((j + 1 : ℝ) ^ k) * |a.val j| + ((j + 1 : ℝ) ^ k) * |b.val j| := mul_add _ _ _
      _ ≤ Ca + Cb := add_le_add (hCa j) (hCb j)⟩

@[simp] lemma add_val (a b : RapidSeq) (j : ℕ) : (a + b).val j = a.val j + b.val j := rfl

instance : Neg RapidSeq where
  neg a := ⟨fun j => -a.val j, fun k => by
    obtain ⟨Ca, hCa⟩ := a.decay k
    exact ⟨Ca, fun j => by simpa [abs_neg] using hCa j⟩⟩

@[simp] lemma neg_val (a : RapidSeq) (j : ℕ) : (-a).val j = -a.val j := rfl

instance : Sub RapidSeq where
  sub a b := a + (-b)

@[simp] lemma sub_val (a b : RapidSeq) (j : ℕ) : (a - b).val j = a.val j - b.val j := by
  change a.val j + -b.val j = a.val j - b.val j
  ring

instance : SMul ℝ RapidSeq where
  smul c a := ⟨fun j => c * a.val j, fun k => by
    obtain ⟨Ca, hCa⟩ := a.decay k
    refine ⟨|c| * max Ca 0, fun j => ?_⟩
    calc ((j + 1 : ℝ) ^ k) * |c * a.val j|
        = |c| * (((j + 1 : ℝ) ^ k) * |a.val j|) := by rw [abs_mul]; ring
      _ ≤ |c| * Ca := mul_le_mul_of_nonneg_left (hCa j) (abs_nonneg c)
      _ ≤ |c| * max Ca 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c)⟩

@[simp] lemma smul_val (c : ℝ) (a : RapidSeq) (j : ℕ) : (c • a).val j = c * a.val j := rfl

instance : AddCommGroup RapidSeq where
  add_assoc a b c := ext fun j => by simp [add_assoc]
  zero_add a := ext fun j => by simp
  add_zero a := ext fun j => by simp
  add_comm a b := ext fun j => by simp [add_comm]
  neg_add_cancel a := ext fun j => by simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ RapidSeq where
  one_smul a := ext fun j => by simp
  mul_smul c d a := ext fun j => by simp [mul_assoc]
  smul_zero c := ext fun j => by simp
  smul_add c a b := ext fun j => by simp [mul_add]
  add_smul c d a := ext fun j => by simp [add_mul]
  zero_smul a := ext fun j => by simp

lemma bddAbove_term (k : ℕ) (a : RapidSeq) :
    BddAbove (Set.range fun j : ℕ => ((j + 1 : ℝ) ^ k) * |a.val j|) := by
  obtain ⟨C, hC⟩ := a.decay k
  exact ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩

/-- The k-th weighted supremum seminorm on RapidSeq. -/
def snVal (k : ℕ) (a : RapidSeq) : ℝ :=
  ⨆ j : ℕ, ((j + 1 : ℝ) ^ k) * |a.val j|

lemma snVal_nonneg (k : ℕ) (a : RapidSeq) : 0 ≤ snVal k a := by
  have h0 : 0 ≤ (((0 : ℕ) + 1 : ℝ) ^ k) * |a.val 0| := by positivity
  exact h0.trans (le_ciSup (bddAbove_term k a) 0)

lemma term_le_snVal (k : ℕ) (a : RapidSeq) (j : ℕ) :
    ((j + 1 : ℝ) ^ k) * |a.val j| ≤ snVal k a :=
  le_ciSup (bddAbove_term k a) j

lemma snVal_le_of_forall {k : ℕ} {a : RapidSeq} {C : ℝ}
    (h : ∀ j : ℕ, ((j + 1 : ℝ) ^ k) * |a.val j| ≤ C) : snVal k a ≤ C :=
  ciSup_le h

lemma snVal_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (a : RapidSeq) :
    snVal k₁ a ≤ snVal k₂ a := by
  apply snVal_le_of_forall
  intro j
  have h1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith
  have hpow : (j + 1 : ℝ) ^ k₁ ≤ (j + 1 : ℝ) ^ k₂ := pow_le_pow_right₀ h1 hk
  calc ((j + 1 : ℝ) ^ k₁) * |a.val j|
      ≤ ((j + 1 : ℝ) ^ k₂) * |a.val j| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ ≤ snVal k₂ a := term_le_snVal k₂ a j

lemma abs_val_le_snVal (a : RapidSeq) (j : ℕ) : |a.val j| ≤ snVal 0 a := by
  simpa using term_le_snVal 0 a j

def rapidSeminorm (k : ℕ) : Seminorm ℝ RapidSeq where
  toFun := snVal k
  map_zero' := by
    apply le_antisymm _ (snVal_nonneg k 0)
    exact snVal_le_of_forall (fun _ => by simp)
  add_le' a b := by
    apply snVal_le_of_forall
    intro j
    have hpos : (0 : ℝ) ≤ (j + 1 : ℝ) ^ k := by positivity
    calc ((j + 1 : ℝ) ^ k) * |a.val j + b.val j|
        ≤ ((j + 1 : ℝ) ^ k) * (|a.val j| + |b.val j|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hpos
      _ = ((j + 1 : ℝ) ^ k) * |a.val j| + ((j + 1 : ℝ) ^ k) * |b.val j| := mul_add _ _ _
      _ ≤ snVal k a + snVal k b := add_le_add (term_le_snVal k a j) (term_le_snVal k b j)
  neg' a := by
    simp only [snVal, neg_val, abs_neg]
  smul' c a := by
    apply le_antisymm
    · apply snVal_le_of_forall
      intro j
      simp only [smul_val, abs_mul, Real.norm_eq_abs]
      calc ((j + 1 : ℝ) ^ k) * (|c| * |a.val j|)
          = |c| * (((j + 1 : ℝ) ^ k) * |a.val j|) := by ring
        _ ≤ |c| * snVal k a := mul_le_mul_of_nonneg_left (term_le_snVal k a j) (abs_nonneg c)
    · by_cases hc : c = 0
      · simp [hc, snVal_nonneg]
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [Real.norm_eq_abs]
        have hle : snVal k a ≤ |c|⁻¹ * snVal k (c • a) := by
          apply snVal_le_of_forall
          intro j
          have hj := term_le_snVal k (c • a) j
          simp only [smul_val, abs_mul] at hj
          have h1 : |c| * (((j + 1 : ℝ) ^ k) * |a.val j|) ≤ snVal k (c • a) := by linarith
          exact (le_inv_mul_iff₀ hcpos).mpr h1
        calc |c| * snVal k a ≤ |c| * (|c|⁻¹ * snVal k (c • a)) :=
              mul_le_mul_of_nonneg_left hle hcpos.le
          _ = snVal k (c • a) := by field_simp

@[simp] lemma rapidSeminorm_apply (k : ℕ) (a : RapidSeq) :
    rapidSeminorm k a = snVal k a := rfl

/-- The Fréchet family of seminorms on RapidSeq. -/
def rapidFamily : SeminormFamily ℝ RapidSeq ℕ := rapidSeminorm

instance : TopologicalSpace RapidSeq :=
  rapidFamily.moduleFilterBasis.topology'

lemma withSeminorms_rapid : WithSeminorms rapidFamily := ⟨rfl⟩

instance : IsTopologicalAddGroup RapidSeq :=
  rapidFamily.moduleFilterBasis.isTopologicalAddGroup

instance : UniformSpace RapidSeq :=
  IsTopologicalAddGroup.rightUniformSpace RapidSeq

instance : IsUniformAddGroup RapidSeq :=
  isUniformAddGroup_of_addCommGroup

instance : ContinuousSMul ℝ RapidSeq :=
  withSeminorms_rapid.continuousSMul

instance : LocallyConvexSpace ℝ RapidSeq :=
  withSeminorms_rapid.toLocallyConvexSpace

lemma hasBasis_nhds_zero :
    (𝓝 (0 : RapidSeq)).HasBasis (fun p : ℕ × ℝ => 0 < p.2)
      (fun p => { a : RapidSeq | snVal p.1 a < p.2 }) := by
  have hb := withSeminorms_rapid.hasBasis_zero_ball
  rw [Filter.hasBasis_iff]
  intro U
  rw [hb.mem_iff]
  constructor
  · rintro ⟨⟨s, r⟩, hr, hsub⟩
    let k := s.sup id
    refine ⟨(k, r), hr, ?_⟩
    intro a ha
    apply hsub
    rw [Seminorm.mem_ball_zero]
    calc (s.sup rapidFamily) a ≤ rapidFamily k a := by
          apply Seminorm.finset_sup_apply_le (snVal_nonneg k a)
          intro i hi
          exact snVal_mono (Finset.le_sup (f := id) hi) a
      _ < r := ha
  · rintro ⟨⟨k, r⟩, hr, hsub⟩
    refine ⟨({k}, r), hr, ?_⟩
    intro a ha
    apply hsub
    rw [Seminorm.mem_ball_zero] at ha
    simpa [rapidFamily] using ha

lemma hasBasis_nhds (a : RapidSeq) :
    (𝓝 a).HasBasis (fun p : ℕ × ℝ => 0 < p.2)
      (fun p => { b : RapidSeq | snVal p.1 (b - a) < p.2 }) := by
  have h1 : 𝓝 a = Filter.map (fun x : RapidSeq => x + a) (𝓝 0) := by
    simp
  rw [h1]
  refine (hasBasis_nhds_zero.map _).congr (fun _ => Iff.rfl) ?_
  rintro ⟨k, r⟩ -
  ext b
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hb; exact ⟨b - a, hb, sub_add_cancel b a⟩

lemma tendsto_iff_snVal {ι : Type*} {l : Filter ι} {f : ι → RapidSeq} {a : RapidSeq} :
    Tendsto f l (𝓝 a) ↔ ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, snVal k (f i - a) < ε := by
  rw [(hasBasis_nhds a).tendsto_right_iff]
  constructor
  · intro h k ε hε; exact h (k, ε) hε
  · rintro h ⟨k, ε⟩ hε; exact h k ε hε

instance : T2Space RapidSeq := by
  refine t2_iff_nhds.mpr ?_
  intro a b hab
  by_contra hne_ab
  have hne : ∃ j, a.val j ≠ b.val j := by
    by_contra h
    push Not at h
    exact hne_ab (ext h)
  obtain ⟨j, hj⟩ := hne
  let ε := |a.val j - b.val j| / 2
  have hε : 0 < ε := by positivity
  have hA : { x : RapidSeq | snVal 0 (x - a) < ε } ∈ 𝓝 a :=
    (hasBasis_nhds a).mem_of_mem (i := (0, ε)) hε
  have hB : { x : RapidSeq | snVal 0 (x - b) < ε } ∈ 𝓝 b :=
    (hasBasis_nhds b).mem_of_mem (i := (0, ε)) hε
  have hdisj : Disjoint { x : RapidSeq | snVal 0 (x - a) < ε }
      { x : RapidSeq | snVal 0 (x - b) < ε } := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 : |x.val j - a.val j| < ε := (abs_val_le_snVal (x - a) j).trans_lt hxa
    have h2 : |x.val j - b.val j| < ε := (abs_val_le_snVal (x - b) j).trans_lt hxb
    have htri : |a.val j - b.val j| ≤ |x.val j - a.val j| + |x.val j - b.val j| := by
      have : a.val j - b.val j = -(x.val j - a.val j) + (x.val j - b.val j) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [show 2 * ε = |a.val j - b.val j| by simp only [ε]; ring]
  exact hab.ne (Filter.empty_mem_iff_bot.mp (by
    rw [← hdisj.inter_eq]
    exact Filter.inter_mem_inf hA hB))

lemma continuous_snVal (k : ℕ) : Continuous (snVal k) :=
  withSeminorms_rapid.continuous_seminorm k

lemma continuous_eval (j : ℕ) : Continuous (fun a : RapidSeq => a.val j) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rw [(hasBasis_nhds a).eventually_iff]
  refine ⟨(0, ε), hε, ?_⟩
  intro b hb
  rw [Real.dist_eq]
  exact (abs_val_le_snVal (b - a) j).trans_lt hb

lemma isClosed_snVal_le (k : ℕ) (r : ℝ) : IsClosed { a : RapidSeq | snVal k a ≤ r } :=
  isClosed_le (continuous_snVal k) continuous_const

/-- Completeness of RapidSeq for sequences (used directly for BaireSpace). -/
lemma exists_tendsto_of_snVal_cauchy (u : ℕ → RapidSeq)
    (hc : ∀ k : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, snVal k (u m - u n) < ε) :
    ∃ a : RapidSeq, Tendsto u atTop (𝓝 a) := by
  have hcoord : ∀ j : ℕ, ∃ y : ℝ, Tendsto (fun n => (u n).val j) atTop (𝓝 y) := by
    intro j
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc 0 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (abs_val_le_snVal (u m - u n) j).trans_lt (hN m hm n hn)
  choose y hy using hcoord
  have hdecay : ∀ k : ℕ, ∃ C : ℝ, ∀ j : ℕ, ((j + 1 : ℝ) ^ k) * |y j| ≤ C := by
    intro k
    obtain ⟨N, hN⟩ := hc k 1 zero_lt_one
    refine ⟨snVal k (u N) + 1, fun j => ?_⟩
    have hlim : Tendsto (fun n => ((j + 1 : ℝ) ^ k) * |(u n).val j|) atTop
        (𝓝 (((j + 1 : ℝ) ^ k) * |y j|)) :=
      ((continuous_abs.tendsto (y j)).comp (hy j)).const_mul _
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hdiff : ((j + 1 : ℝ) ^ k) * |(u n).val j - (u N).val j| ≤ 1 :=
      (term_le_snVal k (u n - u N) j).trans (hN n hn N le_rfl).le
    have hpos : (0 : ℝ) ≤ (j + 1 : ℝ) ^ k := by positivity
    calc ((j + 1 : ℝ) ^ k) * |(u n).val j|
        = ((j + 1 : ℝ) ^ k) * |((u n).val j - (u N).val j) + (u N).val j| := by ring_nf
      _ ≤ ((j + 1 : ℝ) ^ k) * (|(u n).val j - (u N).val j| + |(u N).val j|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hpos
      _ = ((j + 1 : ℝ) ^ k) * |(u n).val j - (u N).val j| +
            ((j + 1 : ℝ) ^ k) * |(u N).val j| := mul_add _ _ _
      _ ≤ 1 + snVal k (u N) := add_le_add hdiff (term_le_snVal k (u N) j)
      _ = snVal k (u N) + 1 := add_comm _ _
  let a : RapidSeq := ⟨y, hdecay⟩
  refine ⟨a, tendsto_iff_snVal.mpr ?_⟩
  intro k ε hε
  obtain ⟨N, hN⟩ := hc k (ε / 2) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hle : snVal k (u n - a) ≤ ε / 2 := by
    apply snVal_le_of_forall
    intro j
    have hlim : Tendsto (fun m => ((j + 1 : ℝ) ^ k) * |(u n).val j - (u m).val j|) atTop
        (𝓝 (((j + 1 : ℝ) ^ k) * |(u n).val j - y j|)) :=
      ((continuous_abs.tendsto _).comp ((tendsto_const_nhds.sub (hy j)))).const_mul _
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact (term_le_snVal k (u n - u m) j).trans (hN n hn m hm).le
  linarith

instance : BaireSpace RapidSeq where
  baire_property f hopen hdense := by
    rw [dense_iff_inter_open]
    intro W hWopen hWne
    -- Inductively shrink closed seminorm balls inside W ∩ f 0 ∩ ... ∩ f n
    have hstep : ∀ (a : RapidSeq) (k : ℕ) (r : ℝ), 0 < r →
        ∀ n : ℕ, ∃ (a' : RapidSeq) (k' : ℕ) (r' : ℝ),
          0 < r' ∧ r' ≤ r / 2 ∧ k ≤ k' ∧ n ≤ k' ∧
          { x : RapidSeq | snVal k' (x - a') ≤ r' } ⊆
            { x : RapidSeq | snVal k (x - a) < r } ∩ f n := by
      intro a k r hr n
      have hUopen : IsOpen ({ x : RapidSeq | snVal k (x - a) < r } ∩ f n) := by
        refine IsOpen.inter ?_ (hopen n)
        exact isOpen_lt ((continuous_snVal k).comp (continuous_id.sub continuous_const))
          continuous_const
      have hUne : ({ x : RapidSeq | snVal k (x - a) < r } ∩ f n).Nonempty := by
        have hballOpen : IsOpen { x : RapidSeq | snVal k (x - a) < r } :=
          isOpen_lt ((continuous_snVal k).comp (continuous_id.sub continuous_const))
            continuous_const
        have hballNe : ({ x : RapidSeq | snVal k (x - a) < r }).Nonempty :=
          ⟨a, by simp [show snVal k 0 = 0 from map_zero (rapidSeminorm k), hr]⟩
        exact (hdense n).inter_open_nonempty _ hballOpen hballNe
      obtain ⟨a', ha'⟩ := hUne
      have hmem : { x : RapidSeq | snVal k (x - a) < r } ∩ f n ∈ 𝓝 a' :=
        hUopen.mem_nhds ha'
      rw [(hasBasis_nhds a').mem_iff] at hmem
      obtain ⟨⟨k₁, r₁⟩, hr₁, hsub⟩ := hmem
      let k' := max (max k k₁) n
      let r' := min (r₁ / 2) (r / 2)
      refine ⟨a', k', r', by positivity, min_le_right _ _,
        (le_max_left _ _).trans (le_max_left _ _), le_max_right _ _, ?_⟩
      intro x hx
      apply hsub
      have h1 : snVal k₁ (x - a') ≤ snVal k' (x - a') :=
        snVal_mono ((le_max_right _ _).trans (le_max_left _ _)) _
      have h2 : r' < r₁ := (min_le_left _ _).trans_lt (by linarith)
      exact (h1.trans hx).trans_lt h2
    obtain ⟨a₀, ha₀⟩ := hWne
    have hWmem : W ∈ 𝓝 a₀ := hWopen.mem_nhds ha₀
    rw [(hasBasis_nhds a₀).mem_iff] at hWmem
    obtain ⟨⟨k₀, r₀⟩, hr₀, hWsub⟩ := hWmem
    let State := { t : RapidSeq × ℕ × ℝ // 0 < t.2.2 }
    let init : State := ⟨(a₀, k₀, min r₀ 1), lt_min hr₀ zero_lt_one⟩
    have hinitSub : { x : RapidSeq | snVal init.1.2.1 (x - init.1.1) < init.1.2.2 } ⊆ W := by
      intro x hx
      apply hWsub
      change snVal k₀ (x - a₀) < r₀
      exact lt_of_lt_of_le hx (min_le_left r₀ 1)
    choose stepA stepK stepR hstepPos hstepHalf hstepK1 hstepK2 hstepSub using hstep
    let seq : ℕ → State := Nat.rec init (fun n s =>
      ⟨(stepA s.1.1 s.1.2.1 s.1.2.2 s.2 n,
        stepK s.1.1 s.1.2.1 s.1.2.2 s.2 n,
        stepR s.1.1 s.1.2.1 s.1.2.2 s.2 n),
       hstepPos s.1.1 s.1.2.1 s.1.2.2 s.2 n⟩)
    have hr_le : ∀ n : ℕ, (seq n).1.2.2 ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => exact min_le_right r₀ 1
      | succ n ih =>
        calc (seq (n + 1)).1.2.2 ≤ (seq n).1.2.2 / 2 := hstepHalf _ _ _ _ n
          _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
          _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hk_mono : Monotone (fun n => (seq n).1.2.1) := by
      refine monotone_nat_of_le_succ (fun n => hstepK1 _ _ _ _ n)
    have hk_ge : ∀ n : ℕ, n ≤ (seq (n + 1)).1.2.1 := fun n => hstepK2 _ _ _ _ n
    have hnest : ∀ n : ℕ,
        { x : RapidSeq | snVal (seq (n + 1)).1.2.1 (x - (seq (n + 1)).1.1) ≤ (seq (n + 1)).1.2.2 } ⊆
        { x : RapidSeq | snVal (seq n).1.2.1 (x - (seq n).1.1) < (seq n).1.2.2 } ∩ f n :=
      fun n => hstepSub _ _ _ _ n
    have hnest_le : ∀ {m n : ℕ}, m ≤ n →
        { x : RapidSeq | snVal (seq n).1.2.1 (x - (seq n).1.1) ≤ (seq n).1.2.2 } ⊆
        { x : RapidSeq | snVal (seq m).1.2.1 (x - (seq m).1.1) ≤ (seq m).1.2.2 } := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih =>
        intro x hx
        exact ih (show snVal (seq k).1.2.1 (x - (seq k).1.1) ≤ (seq k).1.2.2 from (hnest k hx).1.le)
    have hcenter_mem : ∀ {m n : ℕ}, m ≤ n →
        snVal (seq m).1.2.1 ((seq n).1.1 - (seq m).1.1) ≤ (seq m).1.2.2 := by
      intro m n hmn
      have hself : snVal (seq n).1.2.1 ((seq n).1.1 - (seq n).1.1) ≤ (seq n).1.2.2 := by
        rw [sub_self, show snVal (seq n).1.2.1 0 = 0 from map_zero (rapidSeminorm _)]
        exact (seq n).2.le
      exact hnest_le hmn hself
    have hcauchy : ∀ k : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        snVal k ((seq m).1.1 - (seq n).1.1) < ε := by
      intro k ε hε
      obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (1 / 2 : ℝ) ^ N₁ < ε / 2 := by
        have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact ((tendsto_order.mp ht).2 (ε / 2) (by positivity)).exists
      let N := max (k + 1) N₁
      refine ⟨N, fun m hm n hn => ?_⟩
      have hkN : k ≤ (seq N).1.2.1 :=
        (hk_ge k).trans (hk_mono (le_max_left (k + 1) N₁))
      have hmN : snVal k ((seq m).1.1 - (seq N).1.1) ≤ (seq N).1.2.2 :=
        (snVal_mono hkN _).trans (hcenter_mem hm)
      have hnN : snVal k ((seq n).1.1 - (seq N).1.1) ≤ (seq N).1.2.2 :=
        (snVal_mono hkN _).trans (hcenter_mem hn)
      have htri : snVal k ((seq m).1.1 - (seq n).1.1) ≤
          snVal k ((seq m).1.1 - (seq N).1.1) + snVal k ((seq n).1.1 - (seq N).1.1) := by
        have heq : (seq m).1.1 - (seq n).1.1 =
            ((seq m).1.1 - (seq N).1.1) + -((seq n).1.1 - (seq N).1.1) := by abel
        rw [heq]
        calc rapidSeminorm k (((seq m).1.1 - (seq N).1.1) + -((seq n).1.1 - (seq N).1.1))
            ≤ rapidSeminorm k ((seq m).1.1 - (seq N).1.1) +
              rapidSeminorm k (-((seq n).1.1 - (seq N).1.1)) := map_add_le_add _ _ _
          _ = rapidSeminorm k ((seq m).1.1 - (seq N).1.1) +
              rapidSeminorm k ((seq n).1.1 - (seq N).1.1) := by rw [map_neg_eq_map]
      have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      linarith [hr_le N]
    obtain ⟨x, hx⟩ := exists_tendsto_of_snVal_cauchy (fun n => (seq n).1.1) hcauchy
    have hx_ball : ∀ n : ℕ, snVal (seq n).1.2.1 (x - (seq n).1.1) ≤ (seq n).1.2.2 := by
      intro n
      have hcl : IsClosed { y : RapidSeq | snVal (seq n).1.2.1 (y - (seq n).1.1) ≤ (seq n).1.2.2 } :=
        isClosed_le ((continuous_snVal _).comp (continuous_id.sub continuous_const)) continuous_const
      refine hcl.mem_of_tendsto hx ?_
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      exact hcenter_mem hm
    refine ⟨x, ?_, ?_⟩
    · exact hinitSub ((hnest 0 (hx_ball 1)).1)
    · rw [Set.mem_iInter]
      intro n
      exact (hnest n (hx_ball (n + 1))).2

/-- Standard basis vector e_j in RapidSeq. -/
def basisVec (j : ℕ) : RapidSeq where
  val i := if i = j then 1 else 0
  decay k := ⟨(j + 1 : ℝ) ^ k, fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]; positivity⟩

@[simp] lemma basisVec_val (j i : ℕ) : (basisVec j).val i = if i = j then 1 else 0 := rfl

lemma snVal_basisVec (k j : ℕ) : snVal k (basisVec j) = (j + 1 : ℝ) ^ k := by
  apply le_antisymm
  · apply snVal_le_of_forall
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h]; positivity
  · simpa using term_le_snVal k (basisVec j) j

/-- Truncation of a sequence to its first N coordinates. -/
def truncSeq (N : ℕ) (a : RapidSeq) : RapidSeq where
  val i := if i < N then a.val i else 0
  decay k := by
    obtain ⟨C, hC⟩ := a.decay k
    refine ⟨max C 0, fun i => ?_⟩
    by_cases h : i < N
    · simp only [h, ↓reduceIte]; exact (hC i).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte, abs_zero, mul_zero]; exact le_max_right _ _

lemma truncSeq_eq_sum (N : ℕ) (a : RapidSeq) :
    truncSeq N a = ∑ j ∈ Finset.range N, a.val j • basisVec j := by
  refine ext fun i => ?_
  have hsum : (∑ j ∈ Finset.range N, a.val j • basisVec j).val i =
      ∑ j ∈ Finset.range N, (a.val j • basisVec j).val i := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_val, ih]
  rw [hsum]
  simp only [smul_val, basisVec_val, mul_ite, mul_one, mul_zero]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single i]
    · simp [truncSeq, hi]
    · intro b _ hb; simp [hb.symm]
    · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero]
    · simp [truncSeq, hi]
    · intro b hb
      have hne : i ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      simp [hne]

lemma snVal_sub_truncSeq (k N : ℕ) (a : RapidSeq) :
    snVal k (a - truncSeq N a) ≤ snVal (k + 1) a / (N + 1 : ℝ) := by
  apply snVal_le_of_forall
  intro j
  by_cases hj : j < N
  · simp [truncSeq, hj]
    exact div_nonneg (snVal_nonneg _ _) (by positivity)
  · have hjN : (N + 1 : ℝ) ≤ (j + 1 : ℝ) := by
      have : N ≤ j := not_lt.mp hj
      exact_mod_cast Nat.succ_le_succ this
    have hpos : (0 : ℝ) < N + 1 := by positivity
    rw [le_div_iff₀ hpos]
    simp only [sub_val, truncSeq, hj, ↓reduceIte, sub_zero]
    calc ((j + 1 : ℝ) ^ k * |a.val j|) * (N + 1 : ℝ)
        ≤ ((j + 1 : ℝ) ^ k * |a.val j|) * (j + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left hjN (by positivity)
      _ = (j + 1 : ℝ) ^ (k + 1) * |a.val j| := by rw [pow_succ]; ring
      _ ≤ snVal (k + 1) a := term_le_snVal (k + 1) a j

lemma tendsto_truncSeq (a : RapidSeq) :
    Tendsto (fun N => truncSeq N a) atTop (𝓝 a) := by
  rw [tendsto_iff_snVal]
  intro k ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (snVal (k + 1) a / ε)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have h1 : snVal k (truncSeq N a - a) = snVal k (a - truncSeq N a) := by
    rw [← neg_sub, show snVal k (-(a - truncSeq N a)) = rapidSeminorm k (-(a - truncSeq N a)) from rfl,
      map_neg_eq_map]; rfl
  rw [h1]
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hgt : snVal (k + 1) a / ε < (N + 1 : ℝ) := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc snVal k (a - truncSeq N a) ≤ snVal (k + 1) a / (N + 1 : ℝ) := snVal_sub_truncSeq k N a
    _ < ε := (div_lt_iff₀ hpos).mpr ((div_lt_iff₀ hε).mp hgt |> fun h => by linarith)

/-- Montel property: every closed von Neumann bounded subset of RapidSeq is compact. -/
lemma isCompact_of_isClosed_isVonNBounded {B : Set RapidSeq}
    (hclosed : IsClosed B) (hbdd : Bornology.IsVonNBounded ℝ B) : IsCompact B := by
  have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ B, snVal k a ≤ M := by
    intro k
    obtain ⟨C, hCpos, hC⟩ := (withSeminorms_rapid.isVonNBounded_iff_seminorm_bounded.mp hbdd) k
    refine ⟨C, hCpos.le, fun a ha => (hC a ha).le⟩
  choose M hM0 hM using hM
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F hFB
  have hcoord : ∀ j : ℕ, ∃ y : ℝ, Tendsto (fun a : RapidSeq => a.val j) (F : Filter RapidSeq) (𝓝 y) := by
    intro j
    have hcomp : IsCompact (Icc (-M 0) (M 0)) := isCompact_Icc
    have hmem : Icc (-M 0) (M 0) ∈ (F.map (fun a : RapidSeq => a.val j) : Filter ℝ) := by
      change (fun a : RapidSeq => a.val j) ⁻¹' Icc (-M 0) (M 0) ∈ F
      filter_upwards [Filter.le_principal_iff.mp hFB] with a ha
      exact abs_le.mp ((abs_val_le_snVal a j).trans (hM 0 a ha))
    obtain ⟨y, -, hy⟩ := hcomp.ultrafilter_le_nhds (F.map (fun a : RapidSeq => a.val j))
      (Filter.le_principal_iff.mpr hmem)
    exact ⟨y, hy⟩
  choose y hy using hcoord
  have hdecay : ∀ k : ℕ, ∃ C : ℝ, ∀ j : ℕ, ((j + 1 : ℝ) ^ k) * |y j| ≤ C := by
    intro k
    refine ⟨M k, fun j => ?_⟩
    have hlim : Tendsto (fun a : RapidSeq => ((j + 1 : ℝ) ^ k) * |a.val j|) (F : Filter RapidSeq)
        (𝓝 (((j + 1 : ℝ) ^ k) * |y j|)) :=
      ((continuous_abs.tendsto (y j)).comp (hy j)).const_mul _
    apply le_of_tendsto hlim
    filter_upwards [Filter.le_principal_iff.mp hFB] with a ha
    exact (term_le_snVal k a j).trans (hM k a ha)
  let a₀ : RapidSeq := ⟨y, hdecay⟩
  have ha₀M : ∀ k : ℕ, snVal k a₀ ≤ M k := by
    intro k
    apply snVal_le_of_forall
    intro j
    have hlim : Tendsto (fun a : RapidSeq => ((j + 1 : ℝ) ^ k) * |a.val j|) (F : Filter RapidSeq)
        (𝓝 (((j + 1 : ℝ) ^ k) * |y j|)) :=
      ((continuous_abs.tendsto (y j)).comp (hy j)).const_mul _
    apply le_of_tendsto hlim
    filter_upwards [Filter.le_principal_iff.mp hFB] with a ha
    exact (term_le_snVal k a j).trans (hM k a ha)
  have htend : (F : Filter RapidSeq) ≤ 𝓝 a₀ := by
    change Tendsto id (F : Filter RapidSeq) (𝓝 a₀)
    rw [tendsto_iff_snVal]
    intro k ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M (k + 1) / ε)
    have hfin : ∀ᶠ a in (F : Filter RapidSeq),
        ∀ j ∈ Finset.range N, ((j + 1 : ℝ) ^ k) * |a.val j - a₀.val j| < ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro j _
      have hlim : Tendsto (fun a : RapidSeq => ((j + 1 : ℝ) ^ k) * |a.val j - a₀.val j|)
          (F : Filter RapidSeq) (𝓝 0) := by
        have h1 : Tendsto (fun a : RapidSeq => a.val j - y j) (F : Filter RapidSeq) (𝓝 0) := by
          simpa using (hy j).sub (tendsto_const_nhds (x := y j))
        simpa [a₀] using ((continuous_abs.tendsto 0).comp h1).const_mul ((j + 1 : ℝ) ^ k)
      exact (tendsto_order.mp hlim).2 (ε / 2) (by positivity)
    filter_upwards [Filter.le_principal_iff.mp hFB, hfin] with a ha hfin_a
    have hle : snVal k (a - a₀) ≤ max (ε / 2) (2 * M (k + 1) / (N + 1 : ℝ)) := by
      apply snVal_le_of_forall
      intro j
      by_cases hj : j < N
      · exact (hfin_a j (Finset.mem_range.mpr hj)).le.trans (le_max_left _ _)
      · have hjN : (N + 1 : ℝ) ≤ (j + 1 : ℝ) := by
          have : N ≤ j := not_lt.mp hj
          exact_mod_cast Nat.succ_le_succ this
        have hpos : (0 : ℝ) < N + 1 := by positivity
        refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ hpos]
        calc ((j + 1 : ℝ) ^ k * |a.val j - a₀.val j|) * (N + 1 : ℝ)
            ≤ ((j + 1 : ℝ) ^ k * |a.val j - a₀.val j|) * (j + 1 : ℝ) :=
              mul_le_mul_of_nonneg_left hjN (by positivity)
          _ = (j + 1 : ℝ) ^ (k + 1) * |a.val j - a₀.val j| := by rw [pow_succ]; ring
          _ ≤ snVal (k + 1) (a - a₀) := term_le_snVal (k + 1) (a - a₀) j
          _ ≤ snVal (k + 1) a + snVal (k + 1) a₀ := by
              change rapidSeminorm (k + 1) (a - a₀) ≤ _
              exact map_sub_le_add (rapidSeminorm (k + 1)) a a₀
          _ ≤ M (k + 1) + M (k + 1) := add_le_add (hM (k + 1) a ha) (ha₀M (k + 1))
          _ = 2 * M (k + 1) := by ring
    have htail : 2 * M (k + 1) / (N + 1 : ℝ) < ε := by
      have hpos : (0 : ℝ) < N + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hgt : 2 * M (k + 1) / ε < (N + 1 : ℝ) := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    exact hle.trans_lt (max_lt (by linarith) htail)
  have ha₀B : a₀ ∈ B := hclosed.mem_of_tendsto htend (Filter.le_principal_iff.mp hFB)
  exact ⟨a₀, ha₀B, htend⟩

end RapidSeq

/-- The strong dual of RapidSeq. -/
abbrev RapidDual := RapidSeq →L[ℝ] ℝ

lemma rapidDual_apply_truncSeq (u : RapidDual) (N : ℕ) (a : RapidSeq) :
    u (RapidSeq.truncSeq N a) = ∑ j ∈ Finset.range N, a.val j * u (RapidSeq.basisVec j) := by
  rw [RapidSeq.truncSeq_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

lemma rapidDual_tendsto_sum (u : RapidDual) (a : RapidSeq) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, a.val j * u (RapidSeq.basisVec j)) atTop (𝓝 (u a)) := by
  simp_rw [← rapidDual_apply_truncSeq]
  exact (u.continuous.tendsto a).comp (RapidSeq.tendsto_truncSeq a)

/-- Explicit bound on a continuous linear functional on RapidSeq in terms of a single seminorm. -/
lemma rapidDual_bound (u : RapidDual) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : RapidSeq, |u a| ≤ C * RapidSeq.snVal k a := by
  have hmem : { a : RapidSeq | |u a| < 1 } ∈ 𝓝 (0 : RapidSeq) := by
    have hopen : IsOpen { a : RapidSeq | |u a| < 1 } :=
      isOpen_lt (continuous_abs.comp u.continuous) continuous_const
    exact hopen.mem_nhds (by simp)
  rw [RapidSeq.hasBasis_nhds_zero.mem_iff] at hmem
  obtain ⟨⟨k, r⟩, hr, hsub⟩ := hmem
  refine ⟨k, 2 / r, by positivity, fun a => ?_⟩
  by_cases h0 : RapidSeq.snVal k a = 0
  · have hzero : ∀ t : ℝ, |u (t • a)| < 1 := fun t => by
      apply hsub
      change RapidSeq.snVal k (t • a) < r
      rw [show RapidSeq.snVal k (t • a) = RapidSeq.rapidSeminorm k (t • a) from rfl,
        map_smul_eq_mul, RapidSeq.rapidSeminorm_apply, h0, mul_zero]
      exact hr
    have hua : u a = 0 := by
      by_contra hne
      have h1 := hzero (2 / |u a|)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / |u a|)] at h1
      have : 2 / |u a| * |u a| = 2 := by field_simp
      linarith
    simp [hua, h0]
  · have hpos : 0 < RapidSeq.snVal k a := lt_of_le_of_ne (RapidSeq.snVal_nonneg k a) (Ne.symm h0)
    let c : ℝ := (r / 2) / RapidSeq.snVal k a
    have hcpos : 0 < c := by positivity
    have hlt : RapidSeq.snVal k (c • a) < r := by
      change RapidSeq.rapidSeminorm k (c • a) < r
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hcpos]
      change (r / 2 / RapidSeq.snVal k a) * RapidSeq.snVal k a < r
      have : (r / 2 / RapidSeq.snVal k a) * RapidSeq.snVal k a = r / 2 := by field_simp
      linarith
    have h1 : |u (c • a)| < 1 := hsub hlt
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hcpos] at h1
    have h2 : c * |u a| < 1 := h1
    have h3 : (r / 2) * |u a| < RapidSeq.snVal k a := by
      have : (r / 2) * |u a| = c * |u a| * RapidSeq.snVal k a := by simp [c]; field_simp
      rw [this]
      exact (mul_lt_iff_lt_one_left hpos).mpr h2
    calc |u a| = (2 / r) * ((r / 2) * |u a|) := by field_simp
      _ ≤ (2 / r) * RapidSeq.snVal k a := mul_le_mul_of_nonneg_left h3.le (by positivity)

lemma sum_range_inv_sq_succ_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range (M + 1), ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / ((M + 1 : ℝ)) := by
    intro M
    induction M with
    | zero => simp; norm_num
    | succ p ihp =>
      rw [Finset.sum_range_succ]
      have hp : (0 : ℝ) < p + 1 := by positivity
      have hp2 : (0 : ℝ) < p + 2 := by positivity
      have hstep : ((p + 2 : ℝ) ^ 2)⁻¹ ≤ 1 / (p + 1 : ℝ) - 1 / (p + 2 : ℝ) := by
        have h1 : 1 / (p + 1 : ℝ) - 1 / (p + 2 : ℝ) = 1 / ((p + 1 : ℝ) * (p + 2 : ℝ)) := by
          field_simp; ring
        rw [h1, one_div]
        apply inv_anti₀ (by positivity)
        nlinarith
      have hcast : (↑(p + 1) + 1 : ℝ) = (p + 2 : ℝ) := by push_cast; ring
      rw [hcast]
      calc ∑ j ∈ Finset.range (p + 1), ((j + 1 : ℝ) ^ 2)⁻¹ + ((p + 2 : ℝ) ^ 2)⁻¹
          ≤ (2 - 1 / (p + 1 : ℝ)) + (1 / (p + 1 : ℝ) - 1 / (p + 2 : ℝ)) :=
            add_le_add ihp hstep
        _ = 2 - 1 / (p + 2 : ℝ) := by ring
  cases N with
  | zero => simp
  | succ m =>
    have h0 : (0 : ℝ) ≤ 1 / ((m + 1 : ℝ)) := by positivity
    have hm := htel m
    linarith

/-- Helper: ∑ 1/(j+1)^2 is summable and ≤ 2. -/
lemma summable_inv_sq_succ : Summable (fun j : ℕ => ((j + 1 : ℝ) ^ 2)⁻¹) :=
  summable_of_sum_range_le (fun _ => by positivity) sum_range_inv_sq_succ_le

lemma tsum_inv_sq_succ_le : ∑' j : ℕ, ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 :=
  summable_inv_sq_succ.tsum_le_of_sum_range_le sum_range_inv_sq_succ_le

/-- Compact Hilbert balls in the strong dual RapidDual. -/
def dualHilbertBall (k : ℕ) (R : ℝ) : Set RapidDual :=
  { u : RapidDual | ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2 ≤ R ^ 2 }

lemma isClosed_dualHilbertBall (k : ℕ) (R : ℝ) : IsClosed (dualHilbertBall k R) := by
  have heq : dualHilbertBall k R =
      ⋂ N : ℕ, { u : RapidDual |
        ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2 ≤ R ^ 2 } := by
    ext u; simp [dualHilbertBall]
  rw [heq]
  refine isClosed_iInter fun N => isClosed_le ?_ continuous_const
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((continuous_eval_const (RapidSeq.basisVec j)).pow 2)

lemma dualHilbertBall_coord_bound {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : RapidDual}
    (hu : u ∈ dualHilbertBall k R) (j : ℕ) :
    |u (RapidSeq.basisVec j)| ≤ R * (j + 1 : ℝ) ^ k := by
  have h1 := hu (j + 1)
  have hterm : (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2 ≤ R ^ 2 := by
    refine le_trans ?_ h1
    exact Finset.single_le_sum
      (f := fun i : ℕ => (((i + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec i)) ^ 2)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hsq : (((j + 1 : ℝ) ^ k)⁻¹ * |u (RapidSeq.basisVec j)|) ^ 2 ≤ R ^ 2 := by
    simpa [mul_pow, sq_abs] using hterm
  have h2 : ((j + 1 : ℝ) ^ k)⁻¹ * |u (RapidSeq.basisVec j)| ≤ R := by
    nlinarith [sq_nonneg (((j + 1 : ℝ) ^ k)⁻¹ * |u (RapidSeq.basisVec j)| - R),
      show (0 : ℝ) ≤ ((j + 1 : ℝ) ^ k)⁻¹ * |u (RapidSeq.basisVec j)| by positivity]
  have hpos : (0 : ℝ) < (j + 1 : ℝ) ^ k := by positivity
  calc |u (RapidSeq.basisVec j)|
      = (j + 1 : ℝ) ^ k * (((j + 1 : ℝ) ^ k)⁻¹ * |u (RapidSeq.basisVec j)|) := by field_simp
    _ ≤ (j + 1 : ℝ) ^ k * R := mul_le_mul_of_nonneg_left h2 hpos.le
    _ = R * (j + 1 : ℝ) ^ k := mul_comm _ _

lemma exists_mem_dualHilbertBall (u : RapidDual) :
    ∃ (k R : ℕ), u ∈ dualHilbertBall k R := by
  obtain ⟨m, C, hC, hbound⟩ := rapidDual_bound u
  obtain ⟨R, hR⟩ := exists_nat_ge (2 * C + 1)
  refine ⟨m + 1, R, fun N => ?_⟩
  calc ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ (m + 1))⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2
      ≤ ∑ j ∈ Finset.range N, C ^ 2 * ((j + 1 : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |u (RapidSeq.basisVec j)| ≤ C * (j + 1 : ℝ) ^ m := by
          simpa [RapidSeq.snVal_basisVec] using hbound (RapidSeq.basisVec j)
        have hsq : (u (RapidSeq.basisVec j)) ^ 2 ≤ (C * (j + 1 : ℝ) ^ m) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hj 2
        have hpos : (0 : ℝ) ≤ (((j + 1 : ℝ) ^ (m + 1))⁻¹) ^ 2 := by positivity
        calc (((j + 1 : ℝ) ^ (m + 1))⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2
            ≤ (((j + 1 : ℝ) ^ (m + 1))⁻¹) ^ 2 * (C * (j + 1 : ℝ) ^ m) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hpos
          _ = C ^ 2 * ((j + 1 : ℝ) ^ 2)⁻¹ := by
              have hne : (j + 1 : ℝ) ≠ 0 := by positivity
              rw [pow_succ]
              field_simp
              ring
    _ = C ^ 2 * ∑ j ∈ Finset.range N, ((j + 1 : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ C ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_range_inv_sq_succ_le N) (sq_nonneg C)
    _ ≤ (R : ℝ) ^ 2 := by nlinarith

/-- Construct a RapidDual element from a polynomially bounded coefficient sequence. -/
def mkRapidDual (c : ℕ → ℝ) (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ j : ℕ, |c j| ≤ M * (j + 1 : ℝ) ^ k) : RapidDual :=
  let hterm : ∀ (a : RapidSeq) (j : ℕ),
      |a.val j * c j| ≤ M * RapidSeq.snVal (k + 2) a * ((j + 1 : ℝ) ^ 2)⁻¹ := fun a j => by
    rw [abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℝ) ^ 2)]
    have h1 := RapidSeq.term_le_snVal (k + 2) a j
    have h2 := hc j
    have hpow : (j + 1 : ℝ) ^ k * (j + 1 : ℝ) ^ 2 = (j + 1 : ℝ) ^ (k + 2) := by rw [← pow_add]
    calc |a.val j| * |c j| * (j + 1 : ℝ) ^ 2
        ≤ |a.val j| * (M * (j + 1 : ℝ) ^ k) * (j + 1 : ℝ) ^ 2 := by gcongr
      _ = M * (((j + 1 : ℝ) ^ (k + 2)) * |a.val j|) := by rw [← hpow]; ring
      _ ≤ M * RapidSeq.snVal (k + 2) a := mul_le_mul_of_nonneg_left h1 hM
  let hsumm : ∀ a : RapidSeq, Summable (fun j : ℕ => a.val j * c j) := fun a =>
    Summable.of_norm_bounded (g := fun j => M * RapidSeq.snVal (k + 2) a * ((j + 1 : ℝ) ^ 2)⁻¹)
      (summable_inv_sq_succ.mul_left _) (fun j => by simpa [Real.norm_eq_abs] using hterm a j)
  let L : RapidSeq →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑' j : ℕ, a.val j * c j
      map_add' := fun a b => by
        simp only [RapidSeq.add_val, add_mul]
        exact (hsumm a).tsum_add (hsumm b)
      map_smul' := fun r a => by
        simp only [RapidSeq.smul_val, mul_assoc, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := by
      have hbound : ∀ a : RapidSeq, |L a| ≤ (2 * M) * RapidSeq.snVal (k + 2) a := fun a => by
        have habs : Summable (fun j : ℕ => |a.val j * c j|) := (hsumm a).abs
        have hnorm : |∑' j : ℕ, a.val j * c j| ≤ ∑' j : ℕ, |a.val j * c j| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsumm a).norm
        calc |∑' j : ℕ, a.val j * c j|
            ≤ ∑' j : ℕ, |a.val j * c j| := hnorm
          _ ≤ ∑' j : ℕ, (M * RapidSeq.snVal (k + 2) a * ((j + 1 : ℝ) ^ 2)⁻¹) :=
              habs.tsum_le_tsum (hterm a) (summable_inv_sq_succ.mul_left _)
          _ = M * RapidSeq.snVal (k + 2) a * ∑' j : ℕ, ((j + 1 : ℝ) ^ 2)⁻¹ := tsum_mul_left
          _ ≤ M * RapidSeq.snVal (k + 2) a * 2 :=
              mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le
                (mul_nonneg hM (RapidSeq.snVal_nonneg _ _))
          _ = (2 * M) * RapidSeq.snVal (k + 2) a := by ring
      rw [continuous_iff_continuousAt]
      intro a
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      rw [(RapidSeq.hasBasis_nhds a).eventually_iff]
      refine ⟨(k + 2, ε / (2 * M + 1)), by positivity, fun b hb => ?_⟩
      rw [Real.dist_eq]
      change |L b - L a| < ε
      rw [← map_sub]
      calc |L (b - a)| ≤ (2 * M) * RapidSeq.snVal (k + 2) (b - a) := hbound (b - a)
        _ ≤ (2 * M + 1) * RapidSeq.snVal (k + 2) (b - a) :=
            mul_le_mul_of_nonneg_right (by linarith) (RapidSeq.snVal_nonneg _ _)
        _ < (2 * M + 1) * (ε / (2 * M + 1)) := mul_lt_mul_of_pos_left hb (by positivity)
        _ = ε := by field_simp }

lemma mkRapidDual_basisVec (c : ℕ → ℝ) (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ j : ℕ, |c j| ≤ M * (j + 1 : ℝ) ^ k) (j : ℕ) :
    mkRapidDual c k M hM hc (RapidSeq.basisVec j) = c j := by
  change ∑' i : ℕ, (RapidSeq.basisVec j).val i * c i = c j
  rw [tsum_eq_single j]
  · simp
  · intro i hi; simp [hi]

/-- Compactness of dualHilbertBall k R in the strong dual topology of RapidDual. -/
lemma isCompact_dualHilbertBall (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (dualHilbertBall k R) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F hFB
  have hcoord : ∀ j : ℕ, ∃ c : ℝ,
      Tendsto (fun u : RapidDual => u (RapidSeq.basisVec j)) (F : Filter RapidDual) (𝓝 c) := by
    intro j
    let B : ℝ := R * (j + 1 : ℝ) ^ k
    have hcomp : IsCompact (Icc (-B) B) := isCompact_Icc
    have hmem : Icc (-B) B ∈ (F.map (fun u : RapidDual => u (RapidSeq.basisVec j)) : Filter ℝ) := by
      change (fun u : RapidDual => u (RapidSeq.basisVec j)) ⁻¹' Icc (-B) B ∈ F
      filter_upwards [Filter.le_principal_iff.mp hFB] with u hu
      exact abs_le.mp (dualHilbertBall_coord_bound hR hu j)
    obtain ⟨c, -, hc⟩ := hcomp.ultrafilter_le_nhds
      (F.map (fun u : RapidDual => u (RapidSeq.basisVec j))) (Filter.le_principal_iff.mpr hmem)
    exact ⟨c, hc⟩
  choose c hc using hcoord
  have hc_bound : ∀ j : ℕ, |c j| ≤ R * (j + 1 : ℝ) ^ k := by
    intro j
    have hlim : Tendsto (fun u : RapidDual => |u (RapidSeq.basisVec j)|)
        (F : Filter RapidDual) (𝓝 |c j|) := (continuous_abs.tendsto (c j)).comp (hc j)
    apply le_of_tendsto hlim
    filter_upwards [Filter.le_principal_iff.mp hFB] with u hu
    exact dualHilbertBall_coord_bound hR hu j
  let u₀ : RapidDual := mkRapidDual c k R hR hc_bound
  have hu₀_mem : u₀ ∈ dualHilbertBall k R := by
    intro N
    have hlim : Tendsto
        (fun u : RapidDual =>
          ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2)
        (F : Filter RapidDual)
        (𝓝 (∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (c j) ^ 2)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((hc j).pow 2).const_mul _
    have heq : ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u₀ (RapidSeq.basisVec j)) ^ 2 =
        ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (c j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mkRapidDual_basisVec]
    rw [heq]
    apply le_of_tendsto hlim
    filter_upwards [Filter.le_principal_iff.mp hFB] with u hu
    exact hu N
  refine ⟨u₀, hu₀_mem, ?_⟩
  -- Prove F ≤ 𝓝 u₀ in the strong dual topology (uniform convergence on bounded sets of RapidSeq)
  suffices hsub : Tendsto (fun u : RapidDual => u - u₀) (F : Filter RapidDual) (𝓝 0) by
    have hadd : Tendsto (fun u : RapidDual => (u - u₀) + u₀) (F : Filter RapidDual) (𝓝 (0 + u₀)) :=
      hsub.add tendsto_const_nhds
    have hid : Tendsto (fun u : RapidDual => u) (F : Filter RapidDual) (𝓝 u₀) := by
      simpa [sub_add_cancel, zero_add] using hadd
    exact hid
  rw [(ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
  rintro ⟨S, V⟩ ⟨hS, hV⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨M₀, hM₀pos, hM₀⟩ :=
    (RapidSeq.withSeminorms_rapid.isVonNBounded_iff_seminorm_bounded.mp hS) (k + 2)
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hSM : ∀ a ∈ S, RapidSeq.snVal (k + 2) a ≤ M := fun a ha =>
    (hM₀ a ha).le.trans (le_max_left _ _)
  -- Pick tail index N so that 2 * R * M * ∑_{j ≥ N} (j+1)^{-2} < ε / 2
  have htail_tend : Tendsto (fun N : ℕ => ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h1 := tendsto_sum_nat_add (fun j : ℕ => ((j + 1 : ℝ) ^ 2)⁻¹)
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 * R * M + 1) * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) < ε / 2 := by
    have hmul : Tendsto (fun N : ℕ => (2 * R * M + 1) * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹))
        atTop (𝓝 0) := by
      simpa using htail_tend.const_mul (2 * R * M + 1)
    exact ((tendsto_order.mp hmul).2 (ε / 2) (by positivity)).exists
  have hfin : ∀ᶠ u in (F : Filter RapidDual),
      ∀ j ∈ Finset.range N, |u (RapidSeq.basisVec j) - c j| < ε / (2 * M * (N + 1 : ℝ)) := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hlim : Tendsto (fun u : RapidDual => |u (RapidSeq.basisVec j) - c j|)
        (F : Filter RapidDual) (𝓝 0) := by
      have h1 : Tendsto (fun u : RapidDual => u (RapidSeq.basisVec j) - c j)
          (F : Filter RapidDual) (𝓝 0) := by
        simpa using (hc j).sub (tendsto_const_nhds (x := c j))
      have h2 := (continuous_abs.tendsto (0 : ℝ)).comp h1
      rw [abs_zero] at h2
      exact h2
    exact (tendsto_order.mp hlim).2 _ (by positivity)
  filter_upwards [Filter.le_principal_iff.mp hFB, hfin] with u hu hfin_u
  intro a haS
  apply hεV
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  change |(u - u₀) a| < ε
  -- Bound |(u - u₀) a| by splitting the convergent series at N
  have hsum_tend : Tendsto
      (fun L => ∑ j ∈ Finset.range L, a.val j * (u (RapidSeq.basisVec j) - c j))
      atTop (𝓝 ((u - u₀) a)) := by
    have h1 := rapidDual_tendsto_sum (u - u₀) a
    refine h1.congr fun L => Finset.sum_congr rfl fun j _ => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, u₀, mkRapidDual_basisVec]
  have habs_tend : Tendsto
      (fun L => |∑ j ∈ Finset.range L, a.val j * (u (RapidSeq.basisVec j) - c j)|)
      atTop (𝓝 |(u - u₀) a|) := (continuous_abs.tendsto _).comp hsum_tend
  have hterm_le : ∀ j : ℕ,
      |a.val j * (u (RapidSeq.basisVec j) - c j)| ≤ 2 * R * M * ((j + 1 : ℝ) ^ 2)⁻¹ := by
    intro j
    rw [abs_mul]
    have huc : |u (RapidSeq.basisVec j) - c j| ≤ 2 * R * (j + 1 : ℝ) ^ k := by
      calc |u (RapidSeq.basisVec j) - c j|
          ≤ |u (RapidSeq.basisVec j)| + |c j| := abs_sub _ _
        _ ≤ R * (j + 1 : ℝ) ^ k + R * (j + 1 : ℝ) ^ k :=
            add_le_add (dualHilbertBall_coord_bound hR hu j) (hc_bound j)
        _ = 2 * R * (j + 1 : ℝ) ^ k := by ring
    have haM : ((j + 1 : ℝ) ^ (k + 2)) * |a.val j| ≤ M :=
      (RapidSeq.term_le_snVal (k + 2) a j).trans (hSM a haS)
    have hpos : (0 : ℝ) < (j + 1 : ℝ) ^ 2 := by positivity
    have hpow : (j + 1 : ℝ) ^ k * (j + 1 : ℝ) ^ 2 = (j + 1 : ℝ) ^ (k + 2) := by rw [← pow_add]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc |a.val j| * |u (RapidSeq.basisVec j) - c j| * (j + 1 : ℝ) ^ 2
        ≤ |a.val j| * (2 * R * (j + 1 : ℝ) ^ k) * (j + 1 : ℝ) ^ 2 := by gcongr
      _ = 2 * R * (((j + 1 : ℝ) ^ (k + 2)) * |a.val j|) := by rw [← hpow]; ring
      _ ≤ 2 * R * M := mul_le_mul_of_nonneg_left haM (by positivity)
  have hbound_le : |(u - u₀) a| ≤
      (∑ j ∈ Finset.range N, M * |u (RapidSeq.basisVec j) - c j|) +
      2 * R * M * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) := by
    apply le_of_tendsto habs_tend
    filter_upwards [Filter.eventually_ge_atTop N] with L hL
    have hsplit : ∑ j ∈ Finset.range L, a.val j * (u (RapidSeq.basisVec j) - c j) =
        (∑ j ∈ Finset.range N, a.val j * (u (RapidSeq.basisVec j) - c j)) +
        (∑ j ∈ Finset.range (L - N),
          a.val (j + N) * (u (RapidSeq.basisVec (j + N)) - c (j + N))) := by
      have hLN : N + (L - N) = L := Nat.add_sub_of_le hL
      conv_lhs => rw [← hLN]
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [add_comm N j]
    rw [hsplit]
    calc |(∑ j ∈ Finset.range N, a.val j * (u (RapidSeq.basisVec j) - c j)) +
          (∑ j ∈ Finset.range (L - N),
            a.val (j + N) * (u (RapidSeq.basisVec (j + N)) - c (j + N)))|
        ≤ |∑ j ∈ Finset.range N, a.val j * (u (RapidSeq.basisVec j) - c j)| +
          |∑ j ∈ Finset.range (L - N),
            a.val (j + N) * (u (RapidSeq.basisVec (j + N)) - c (j + N))| := abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.range N, |a.val j * (u (RapidSeq.basisVec j) - c j)|) +
          (∑ j ∈ Finset.range (L - N),
            |a.val (j + N) * (u (RapidSeq.basisVec (j + N)) - c (j + N))|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ j ∈ Finset.range N, M * |u (RapidSeq.basisVec j) - c j|) +
          (∑ j ∈ Finset.range (L - N), 2 * R * M * ((j + N + 1 : ℝ) ^ 2)⁻¹) := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have ha0 : |a.val j| ≤ M :=
              (RapidSeq.abs_val_le_snVal a j).trans
                ((RapidSeq.snVal_mono (Nat.zero_le _) a).trans (hSM a haS))
            exact mul_le_mul_of_nonneg_right ha0 (abs_nonneg _)
          · refine Finset.sum_le_sum fun j _ => ?_
            have := hterm_le (j + N)
            simpa [Nat.cast_add, Nat.cast_one, add_assoc] using this
      _ ≤ (∑ j ∈ Finset.range N, M * |u (RapidSeq.basisVec j) - c j|) +
          2 * R * M * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) := by
          gcongr
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_shift : Summable (fun j : ℕ => (((j + N + 1 : ℝ) ^ 2)⁻¹)) := by
            have := (summable_nat_add_iff N).mpr summable_inv_sq_succ
            simpa [Nat.cast_add, Nat.cast_one, add_assoc] using this
          exact hsum_shift.sum_le_tsum (Finset.range (L - N)) (fun j _ => by positivity)
  have hpart1 : ∑ j ∈ Finset.range N, M * |u (RapidSeq.basisVec j) - c j| < ε / 2 := by
    calc ∑ j ∈ Finset.range N, M * |u (RapidSeq.basisVec j) - c j|
        ≤ ∑ j ∈ Finset.range N, M * (ε / (2 * M * (N + 1 : ℝ))) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hfin_u j hj).le hMpos.le
      _ = (N : ℝ) * (M * (ε / (2 * M * (N + 1 : ℝ)))) := by simp
      _ = ((N : ℝ) / (N + 1 : ℝ)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact (div_lt_one (by positivity : (0 : ℝ) < N + 1)).mpr (by linarith)
      _ = ε / 2 := one_mul _
  have hpart2 : 2 * R * M * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) < ε / 2 := by
    have htsum_nonneg : 0 ≤ ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) := tsum_nonneg (fun _ => by positivity)
    calc 2 * R * M * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹)
        ≤ (2 * R * M + 1) * ∑' j : ℕ, (((j + N + 1 : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (by linarith) htsum_nonneg
      _ < ε / 2 := hN
  linarith

/-! ### Stage 2: Cramér-Wold, Uniform Tightness on s', and Weak Convergence on s' and ∏ s' -/

/-- For any single probability measure on ℝ, the tail {|x| ≥ R} tends to 0 as R → ∞. -/
lemma exists_real_tail_lt (ν : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ (ν : Measure ℝ) { x : ℝ | R ≤ |x| } < ENNReal.ofReal δ := by
  have hmeas : ∀ k : ℕ, NullMeasurableSet { x : ℝ | (k : ℝ) ≤ |x| } (ν : Measure ℝ) := fun k =>
    (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet
  have hanti : Antitone (fun k : ℕ => { x : ℝ | (k : ℝ) ≤ |x| }) := fun a b hab x hx => by
    change (b : ℝ) ≤ |x| at hx
    change (a : ℝ) ≤ |x|
    exact (Nat.cast_le.mpr hab).trans hx
  have hfin : ∃ k : ℕ, (ν : Measure ℝ) { x : ℝ | (k : ℝ) ≤ |x| } ≠ ⊤ :=
    ⟨0, measure_ne_top _ _⟩
  have htend := tendsto_measure_iInter_atTop hmeas hanti hfin
  have hempty : (⋂ k : ℕ, { x : ℝ | (k : ℝ) ≤ |x| }) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt |x|
  rw [hempty, measure_empty] at htend
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 (ENNReal.ofReal δ) hpos).exists
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  have hsub : { x : ℝ | (N : ℝ) + 1 ≤ |x| } ⊆ { x : ℝ | (N : ℝ) ≤ |x| } := fun x hx => by
    change (N : ℝ) + 1 ≤ |x| at hx
    change (N : ℝ) ≤ |x|
    linarith
  exact (measure_mono hsub).trans_lt hN

/-- 1D uniform tightness of a weakly convergent sequence of probability measures on ℝ. -/
lemma uniform_tight_real (μ : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (hconv : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ x, h x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, h x ∂(μ₀ : Measure ℝ))))
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧
      (∀ n : ℕ, (μ n : Measure ℝ) { x : ℝ | M ≤ |x| } ≤ ENNReal.ofReal η) ∧
      (μ₀ : Measure ℝ) { x : ℝ | M ≤ |x| } ≤ ENNReal.ofReal η := by
  obtain ⟨R₀, hR₀, htail₀⟩ := exists_real_tail_lt μ₀ (show 0 < η / 2 by positivity)
  -- Tent cutoff h(x) = max 0 (min 1 (2 - |x| / R₀)) ∈ [0, 1]
  let hfun : ℝ → ℝ := fun x => max 0 (min 1 (2 - |x| / R₀))
  have hh_cont : Continuous hfun :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const R₀)))
  have hh_nonneg : ∀ x, 0 ≤ hfun x := fun x => le_max_left _ _
  have hh_le_one : ∀ x, hfun x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  let h : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨hfun, hh_cont⟩ 1 fun x y => by
      rw [Real.dist_eq]
      simp only [ContinuousMap.coe_mk]
      have hx0 := hh_nonneg x
      have hx1 := hh_le_one x
      have hy0 := hh_nonneg y
      have hy1 := hh_le_one y
      rw [abs_le]
      constructor <;> linarith
  have h1_le_int₀ : 1 - ((μ₀ : Measure ℝ) { x : ℝ | R₀ ≤ |x| }).toReal ≤
      ∫ x, h x ∂(μ₀ : Measure ℝ) := by
    have hind : ∀ x : ℝ, (Set.indicator { y : ℝ | |y| < R₀ } (fun _ => (1 : ℝ)) x) ≤ h x := by
      intro x
      by_cases hx : x ∈ { y : ℝ | |y| < R₀ }
      · rw [Set.indicator_of_mem hx]
        change 1 ≤ max 0 (min 1 (2 - |x| / R₀))
        have hdiv : |x| / R₀ < 1 := (div_lt_one hR₀).mpr hx
        have hmin : min 1 (2 - |x| / R₀) = 1 := min_eq_left (by linarith)
        rw [hmin]; simp
      · rw [Set.indicator_of_notMem hx]; exact hh_nonneg x
    have hint_ind : Integrable (Set.indicator { y : ℝ | |y| < R₀ } (fun _ => (1 : ℝ)))
        (μ₀ : Measure ℝ) :=
      (integrable_const (1 : ℝ)).indicator (isOpen_lt continuous_abs continuous_const).measurableSet
    have hle := integral_mono hint_ind (h.integrable (μ₀ : Measure ℝ)) hind
    rw [integral_indicator_const _ (isOpen_lt continuous_abs continuous_const).measurableSet,
      smul_eq_mul, mul_one] at hle
    have hcompl : { y : ℝ | |y| < R₀ } = { y : ℝ | R₀ ≤ |y| }ᶜ := by
      ext y; simp [not_le]
    simp only [Measure.real] at hle
    rw [hcompl, measure_compl (isClosed_le continuous_const continuous_abs).measurableSet
      (measure_ne_top _ _), measure_univ] at hle
    have hsub_toReal :
        (1 - (μ₀ : Measure ℝ) { y : ℝ | R₀ ≤ |y| }).toReal =
        1 - ((μ₀ : Measure ℝ) { y : ℝ | R₀ ≤ |y| }).toReal := by
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rwa [hsub_toReal] at hle
  have hint_le_n : ∀ n : ℕ,
      ∫ x, h x ∂(μ n : Measure ℝ) ≤ 1 - ((μ n : Measure ℝ) { x : ℝ | 2 * R₀ ≤ |x| }).toReal := by
    intro n
    have hind : ∀ x : ℝ, h x ≤ Set.indicator { y : ℝ | |y| < 2 * R₀ } (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ { y : ℝ | |y| < 2 * R₀ }
      · rw [Set.indicator_of_mem hx]; exact hh_le_one x
      · rw [Set.indicator_of_notMem hx]
        have hge : 2 * R₀ ≤ |x| := not_lt.mp hx
        have hdiv : 2 ≤ |x| / R₀ := (le_div_iff₀ hR₀).mpr (by linarith)
        change max 0 (min 1 (2 - |x| / R₀)) ≤ 0
        exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
    have hint_ind : Integrable (Set.indicator { y : ℝ | |y| < 2 * R₀ } (fun _ => (1 : ℝ)))
        (μ n : Measure ℝ) :=
      (integrable_const (1 : ℝ)).indicator (isOpen_lt continuous_abs continuous_const).measurableSet
    have hle := integral_mono (h.integrable (μ n : Measure ℝ)) hint_ind hind
    rw [integral_indicator_const _ (isOpen_lt continuous_abs continuous_const).measurableSet,
      smul_eq_mul, mul_one] at hle
    have hcompl : { y : ℝ | |y| < 2 * R₀ } = { y : ℝ | 2 * R₀ ≤ |y| }ᶜ := by
      ext y; simp [not_le]
    simp only [Measure.real] at hle
    rw [hcompl, measure_compl (isClosed_le continuous_const continuous_abs).measurableSet
      (measure_ne_top _ _), measure_univ] at hle
    have hsub_toReal :
        (1 - (μ n : Measure ℝ) { y : ℝ | 2 * R₀ ≤ |y| }).toReal =
        1 - ((μ n : Measure ℝ) { y : ℝ | 2 * R₀ ≤ |y| }).toReal := by
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rwa [hsub_toReal] at hle
  have htoReal₀ : ((μ₀ : Measure ℝ) { x : ℝ | R₀ ≤ |x| }).toReal < η / 2 := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top htail₀
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hev := (tendsto_order.mp (hconv h)).1 (1 - η) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hfin : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ (μ n : Measure ℝ) { x : ℝ | R ≤ |x| } ≤ ENNReal.ofReal η := by
    intro n
    obtain ⟨R, hR, hlt⟩ := exists_real_tail_lt (μ n) hη
    exact ⟨R, hR, hlt.le⟩
  choose Rfin hRfin_pos hRfin using hfin
  let M' : ℝ := (Finset.range N₀).fold max (2 * R₀) Rfin
  have hM'_ge_2R₀ : 2 * R₀ ≤ M' := by
    show 2 * R₀ ≤ (Finset.range N₀).fold max (2 * R₀) Rfin
    induction (Finset.range N₀) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.fold_insert has]
      exact ih.trans (le_max_right _ _)
  have hM'_ge_fin : ∀ n < N₀, Rfin n ≤ M' := by
    intro n hn
    have hgen : ∀ s : Finset ℕ, n ∈ s → Rfin n ≤ s.fold max (2 * R₀) Rfin := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | @insert a t hat ih =>
        rw [Finset.fold_insert hat]
        rcases Finset.mem_insert.mp hs with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    exact hgen (Finset.range N₀) (Finset.mem_range.mpr hn)
  refine ⟨M', lt_of_lt_of_le (by positivity) hM'_ge_2R₀, ?_, ?_⟩
  · intro n
    by_cases hn : n < N₀
    · exact (measure_mono (fun x hx => (hM'_ge_fin n hn).trans hx)).trans (hRfin n)
    · have hge : N₀ ≤ n := not_lt.mp hn
      have hlt := hN₀ n hge
      have hle := hint_le_n n
      have htoReal : ((μ n : Measure ℝ) { x : ℝ | 2 * R₀ ≤ |x| }).toReal ≤ η := by linarith
      have hmeas_le : (μ n : Measure ℝ) { x : ℝ | 2 * R₀ ≤ |x| } ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal htoReal
      exact (measure_mono (fun x hx => hM'_ge_2R₀.trans hx)).trans hmeas_le
  · have hle_R₀ : R₀ ≤ M' := by linarith
    exact (measure_mono (fun x hx => hle_R₀.trans hx)).trans
      (htail₀.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))

/-- Cramér-Wold theorem via Mathlib's Lévy convergence theorem on EuclideanSpace ℝ (Fin m). -/
lemma cramer_wold_fin {Dual : Type*} [TopologicalSpace Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    (laws : ℕ → ProbabilityMeasure Dual) (law : ProbabilityMeasure Dual)
    {m : ℕ} (ev : Fin m → Dual → ℝ)
    (hev_cont : ∀ i, Continuous (ev i))
    (heval : ∀ (t : Fin m → ℝ) (h : BoundedContinuousFunction ℝ ℝ),
      Tendsto (fun n => ∫ u, h (∑ i : Fin m, t i * ev i u) ∂(laws n : Measure Dual)) atTop
        (𝓝 (∫ u, h (∑ i : Fin m, t i * ev i u) ∂(law : Measure Dual))))
    (G : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ) :
    Tendsto (fun n => ∫ u, G (WithLp.toLp 2 (fun i => ev i u)) ∂(laws n : Measure Dual)) atTop
      (𝓝 (∫ u, G (WithLp.toLp 2 (fun i => ev i u)) ∂(law : Measure Dual))) := by
  let Φ : Dual → EuclideanSpace ℝ (Fin m) := fun u => WithLp.toLp 2 (fun i => ev i u)
  have hΦ_cont : Continuous Φ :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi hev_cont)
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  let ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    fun n => (laws n).map hΦ_meas.aemeasurable
  let ν₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    law.map hΦ_meas.aemeasurable
  have hchar : ∀ t : EuclideanSpace ℝ (Fin m),
      Tendsto (fun n => charFun (ν n : Measure (EuclideanSpace ℝ (Fin m))) t) atTop
        (𝓝 (charFun (ν₀ : Measure (EuclideanSpace ℝ (Fin m))) t)) := by
    intro t
    let hcos_bcf : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨Real.cos, Real.continuous_cos⟩ 2 fun x y => by
        rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
        have := Real.abs_cos_le_one x
        have := Real.abs_cos_le_one y
        rw [abs_le] at *
        constructor <;> linarith
    let hsin_bcf : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2 fun x y => by
        rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
        have := Real.abs_sin_le_one x
        have := Real.abs_sin_le_one y
        rw [abs_le] at *
        constructor <;> linarith
    have hchar_eq : ∀ (μ : ProbabilityMeasure Dual),
        charFun (μ.map hΦ_meas.aemeasurable : Measure (EuclideanSpace ℝ (Fin m))) t =
          ((∫ u, hcos_bcf (∑ i : Fin m, t.ofLp i * ev i u) ∂(μ : Measure Dual) : ℝ) : ℂ) +
          ((∫ u, hsin_bcf (∑ i : Fin m, t.ofLp i * ev i u) ∂(μ : Measure Dual) : ℝ) : ℂ) *
            Complex.I := by
      intro μ
      rw [charFun_apply]
      change ∫ x, Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I)
          ∂((μ : Measure Dual).map Φ) = _
      have hint_exp : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin m) => Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I))
          ((μ : Measure Dual).map Φ) := by
        refine (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
      rw [integral_map hΦ_meas.aemeasurable hint_exp]
      have hinner : ∀ u : Dual, inner ℝ (Φ u) t = ∑ i : Fin m, t.ofLp i * ev i u := by
        intro u
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Φ, mul_comm]
      simp_rw [hinner, Complex.exp_mul_I]
      have hcos_eq : ∀ u : Dual, Complex.cos ((∑ i : Fin m, t.ofLp i * ev i u : ℝ) : ℂ) =
          ((hcos_bcf (∑ i : Fin m, t.ofLp i * ev i u) : ℝ) : ℂ) := fun u => by
        simp [hcos_bcf, Complex.ofReal_cos]
      have hsin_eq : ∀ u : Dual, Complex.sin ((∑ i : Fin m, t.ofLp i * ev i u : ℝ) : ℂ) * Complex.I =
          ((hsin_bcf (∑ i : Fin m, t.ofLp i * ev i u) : ℝ) : ℂ) * Complex.I := fun u => by
        simp [hsin_bcf, Complex.ofReal_sin]
      simp_rw [hcos_eq, hsin_eq]
      have h1 : Integrable (fun u => ((hcos_bcf (∑ i : Fin m, t.ofLp i * ev i u) : ℝ) : ℂ))
          (μ : Measure Dual) :=
        ((hcos_bcf.compContinuous ⟨fun u => ∑ i : Fin m, t.ofLp i * ev i u,
          continuous_finsetSum _ fun i _ => continuous_const.mul (hev_cont i)⟩).integrable
            (μ : Measure Dual)).ofReal
      have h2 : Integrable (fun u => ((hsin_bcf (∑ i : Fin m, t.ofLp i * ev i u) : ℝ) : ℂ) * Complex.I)
          (μ : Measure Dual) :=
        (((hsin_bcf.compContinuous ⟨fun u => ∑ i : Fin m, t.ofLp i * ev i u,
          continuous_finsetSum _ fun i _ => continuous_const.mul (hev_cont i)⟩).integrable
            (μ : Measure Dual)).ofReal).mul_const _
      rw [integral_add h1 h2, integral_mul_const]
      congr 1
      · exact integral_ofReal (μ := (μ : Measure Dual))
          (f := fun u => hcos_bcf (∑ i : Fin m, t.ofLp i * ev i u))
      · congr 1
        exact integral_ofReal (μ := (μ : Measure Dual))
          (f := fun u => hsin_bcf (∑ i : Fin m, t.ofLp i * ev i u))
    simp_rw [ν, ν₀, hchar_eq]
    have htcos := heval t.ofLp hcos_bcf
    have htsin := heval t.ofLp hsin_bcf
    exact (Complex.continuous_ofReal.tendsto _ |>.comp htcos).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp htsin).mul tendsto_const_nhds)
  have htend_ν : Tendsto ν atTop (𝓝 ν₀) := ProbabilityMeasure.tendsto_of_tendsto_charFun hchar
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at htend_ν
  have hG := htend_ν G
  have heq_int : ∀ (μ : ProbabilityMeasure Dual),
      ∫ x, G x ∂(μ.map hΦ_meas.aemeasurable : Measure (EuclideanSpace ℝ (Fin m))) =
      ∫ u, G (Φ u) ∂(μ : Measure Dual) := fun μ => by
    change ∫ x, G x ∂((μ : Measure Dual).map Φ) = _
    exact integral_map hΦ_meas.aemeasurable G.continuous.aestronglyMeasurable
  have hG' : Tendsto (fun n => ∫ x, G x ∂(ν n : Measure (EuclideanSpace ℝ (Fin m)))) atTop
      (𝓝 (∫ x, G x ∂(ν₀ : Measure (EuclideanSpace ℝ (Fin m))))) := hG
  simpa only [ν, ν₀, heq_int] using hG'

/-- 1-Lipschitz bound for t ↦ 1 - exp(-t^2 / 2). -/
lemma abs_sub_exp_neg_half_sq_le (x y : ℝ) :
    |(1 - Real.exp (-x ^ 2 / 2)) - (1 - Real.exp (-y ^ 2 / 2))| ≤ |x - y| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - Real.exp (-s ^ 2 / 2))
      (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
      have h0 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-(2 * t ^ (2 - 1)) / 2) t :=
        ((hasDerivAt_pow 2 t).neg).div_const 2
      convert h0 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := (Real.hasDerivAt_exp _).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s ^ 2 / 2))
        (0 - Real.exp (-t ^ 2 / 2) * (-t)) t := (hasDerivAt_const t (1 : ℝ)).sub h2
    convert h3 using 1
    ring
  have hnorm : ∀ t : ℝ, |t * Real.exp (-t ^ 2 / 2)| ≤ 1 := by
    intro t
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |t| ≤ 1 + t ^ 2 / 2 := by
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (t ^ 2 / 2)
    have h3 : |t| ≤ Real.exp (t ^ 2 / 2) := h1.trans h2
    have h4 : Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    rw [h4, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h3
  have hmvt : ∀ a b : ℝ, a < b →
      |(1 - Real.exp (-b ^ 2 / 2)) - (1 - Real.exp (-a ^ 2 / 2))| ≤ b - a := by
    intro a b hab
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => 1 - Real.exp (-s ^ 2 / 2))
      (fun t => t * Real.exp (-t ^ 2 / 2)) hab
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    have hsub : (1 - Real.exp (-b ^ 2 / 2)) - (1 - Real.exp (-a ^ 2 / 2)) =
        (c * Real.exp (-c ^ 2 / 2)) * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [eq_div_iff hne] at hc
      exact hc.symm
    rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    calc |c * Real.exp (-c ^ 2 / 2)| * (b - a) ≤ 1 * (b - a) :=
          mul_le_mul_of_nonneg_right (hnorm c) (sub_pos.mpr hab).le
      _ = b - a := one_mul _
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
    exact hmvt x y hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact hmvt y x hyx

/-- Subadditivity inequality: 1 - exp(-(x-y)^2/4) ≤ (1 - exp(-x^2/2)) + (1 - exp(-y^2/2)). -/
lemma one_sub_exp_sub_le (x y : ℝ) :
    1 - Real.exp (-(x - y) ^ 2 / 4) ≤ (1 - Real.exp (-x ^ 2 / 2)) + (1 - Real.exp (-y ^ 2 / 2)) := by
  have hsq : -(x ^ 2 / 2) + -(y ^ 2 / 2) ≤ -(x - y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x + y)]
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) ≤ Real.exp (-(x - y) ^ 2 / 4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h01 : 0 ≤ (1 - Real.exp (-x ^ 2 / 2)) * (1 - Real.exp (-y ^ 2 / 2)) := by
    have hx : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hy : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    exact mul_nonneg (by linarith) (by linarith)
  linarith

/-- Continuity of the Gaussian-damped functional a ↦ ∫ (1 - exp(-u(a)^2/2)) dμ on RapidSeq. -/
lemma continuous_gaussFunc [MeasurableSpace RapidDual] [BorelSpace RapidDual]
    (μ : ProbabilityMeasure RapidDual) :
    Continuous (fun a : RapidSeq =>
      ∫ u, (1 - Real.exp (-(u a) ^ 2 / 2)) ∂(μ : Measure RapidDual)) := by
  -- First show RapidDual is covered by the increasing countable union of dualHilbertBall k k
  have hunion : (⋃ m : ℕ, dualHilbertBall m m) = Set.univ := by
    ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, R, hkR⟩ := exists_mem_dualHilbertBall u
    refine ⟨max k R, fun N => ?_⟩
    calc ∑ j ∈ Finset.range N,
          (((j + 1 : ℝ) ^ (max k R))⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2
        ≤ ∑ j ∈ Finset.range N,
          (((j + 1 : ℝ) ^ k)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have h1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith
          have hpow : (j + 1 : ℝ) ^ k ≤ (j + 1 : ℝ) ^ (max k R) :=
            pow_le_pow_right₀ h1 (le_max_left k R)
          have hinv : ((j + 1 : ℝ) ^ (max k R))⁻¹ ≤ ((j + 1 : ℝ) ^ k)⁻¹ :=
            inv_anti₀ (by positivity) hpow
          exact pow_le_pow_left₀ (by positivity) hinv 2
      _ ≤ (R : ℝ) ^ 2 := hkR N
      _ ≤ ((max k R : ℕ) : ℝ) ^ 2 := by
          gcongr; exact_mod_cast le_max_right k R
  have hmono : Monotone (fun m : ℕ => dualHilbertBall m m) := by
    intro a b hab u hu N
    calc ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ b)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2
        ≤ ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ a)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hpow : (j + 1 : ℝ) ^ a ≤ (j + 1 : ℝ) ^ b := pow_le_pow_right₀ (by linarith) hab
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hpow) 2
      _ ≤ (a : ℝ) ^ 2 := hu N
      _ ≤ (b : ℝ) ^ 2 := by gcongr
  have htend_m : Tendsto (fun m : ℕ => (μ : Measure RapidDual) (dualHilbertBall m m)ᶜ)
      atTop (𝓝 0) := by
    have hmeas : ∀ m : ℕ, NullMeasurableSet (dualHilbertBall m m)ᶜ (μ : Measure RapidDual) :=
      fun m => (isClosed_dualHilbertBall m m).measurableSet.compl.nullMeasurableSet
    have hanti : Antitone (fun m : ℕ => (dualHilbertBall m m)ᶜ) := fun a b hab =>
      Set.compl_subset_compl.mpr (hmono hab)
    have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, (dualHilbertBall m m)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hunion, Set.compl_univ]
    rwa [hempty, measure_empty] at ht
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_order.mp htend_m).2 (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))).exists
  let K : Set RapidDual := dualHilbertBall m m
  have hK_meas : MeasurableSet K := (isClosed_dualHilbertBall m m).measurableSet
  have hK_toReal : ((μ : Measure RapidDual) Kᶜ).toReal < ε / 4 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hK_bound : ∀ u ∈ K, ∀ c : RapidSeq, |u c| ≤ (2 * (m : ℝ)) * RapidSeq.snVal (m + 2) c := by
    intro u hu c
    have hlim := (continuous_abs.tendsto (u c)).comp (rapidDual_tendsto_sum u c)
    apply le_of_tendsto hlim
    filter_upwards with N
    calc |∑ j ∈ Finset.range N, c.val j * u (RapidSeq.basisVec j)|
        ≤ ∑ j ∈ Finset.range N, |c.val j * u (RapidSeq.basisVec j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, (m : ℝ) * RapidSeq.snVal (m + 2) c * ((j + 1 : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℝ) ^ 2)]
          have h1 := RapidSeq.term_le_snVal (m + 2) c j
          have h2 := dualHilbertBall_coord_bound (Nat.cast_nonneg m) hu j
          have hpow : (j + 1 : ℝ) ^ m * (j + 1 : ℝ) ^ 2 = (j + 1 : ℝ) ^ (m + 2) := by rw [← pow_add]
          calc |c.val j| * |u (RapidSeq.basisVec j)| * (j + 1 : ℝ) ^ 2
              ≤ |c.val j| * ((m : ℝ) * (j + 1 : ℝ) ^ m) * (j + 1 : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) * (((j + 1 : ℝ) ^ (m + 2)) * |c.val j|) := by rw [← hpow]; ring
            _ ≤ (m : ℝ) * RapidSeq.snVal (m + 2) c := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (m : ℝ) * RapidSeq.snVal (m + 2) c * ∑ j ∈ Finset.range N, ((j + 1 : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℝ) * RapidSeq.snVal (m + 2) c * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_inv_sq_succ_le N)
            (mul_nonneg (Nat.cast_nonneg _) (RapidSeq.snVal_nonneg _ _))
      _ = (2 * (m : ℝ)) * RapidSeq.snVal (m + 2) c := by ring
  rw [(RapidSeq.hasBasis_nhds a).eventually_iff]
  refine ⟨(m + 2, ε / (4 * (m : ℝ) + 2)), by positivity, fun b hb => ?_⟩
  rw [Real.dist_eq]
  have hint_fn : ∀ c : RapidSeq,
      Integrable (fun u : RapidDual => 1 - Real.exp (-(u c) ^ 2 / 2)) (μ : Measure RapidDual) := by
    intro c
    have hcont : Continuous (fun u : RapidDual => 1 - Real.exp (-(u c) ^ 2 / 2)) :=
      continuous_const.sub (Real.continuous_exp.comp
        (((continuous_eval_const c).pow 2).neg.div_const 2))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hpos := Real.exp_pos (-(u c) ^ 2 / 2)
    have hle1 : Real.exp (-(u c) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u c)])
    constructor <;> linarith
  rw [← integral_sub (hint_fn b) (hint_fn a)]
  have hstep1 : |∫ u, ((1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2)))
      ∂(μ : Measure RapidDual)| ≤
      ∫ u, |(1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2))|
      ∂(μ : Measure RapidDual) :=
    abs_integral_le_integral_abs
  have hbound_pt : ∀ u : RapidDual,
      |(1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2))| ≤
      (2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a)) +
      Set.indicator Kᶜ (fun _ => (2 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ K
    · rw [Set.indicator_of_notMem (by simp [hu]), add_zero]
      calc |(1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2))|
          ≤ |u b - u a| := abs_sub_exp_neg_half_sq_le (u b) (u a)
        _ = |u (b - a)| := by rw [map_sub]
        _ ≤ 2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a) := hK_bound u hu (b - a)
    · rw [Set.indicator_of_mem (by simp [hu])]
      have h1 : |(1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2))| ≤ 2 := by
        have hb0 := Real.exp_pos (-(u b) ^ 2 / 2)
        have hb1 : Real.exp (-(u b) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u b)])
        have ha0 := Real.exp_pos (-(u a) ^ 2 / 2)
        have ha1 : Real.exp (-(u a) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u a)])
        rw [abs_le]; constructor <;> linarith
      have hnn : 0 ≤ 2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a) :=
        mul_nonneg (by positivity) (RapidSeq.snVal_nonneg _ _)
      linarith
  have hint_rhs : Integrable (fun u : RapidDual =>
      (2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a)) + Set.indicator Kᶜ (fun _ => (2 : ℝ)) u)
      (μ : Measure RapidDual) :=
    (integrable_const _).add ((integrable_const (2 : ℝ)).indicator hK_meas.compl)
  have hstep2 := integral_mono ((hint_fn b).sub (hint_fn a)).abs hint_rhs hbound_pt
  rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hK_meas.compl),
    integral_const, integral_indicator_const _ hK_meas.compl, smul_eq_mul, smul_eq_mul] at hstep2
  have hprob1 : ((μ : Measure RapidDual).real Set.univ) = 1 := by
    simp [Measure.real, measure_univ]
  rw [hprob1, one_mul] at hstep2
  have hpart1 : 2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a) < ε / 2 := by
    calc 2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a)
        ≤ (2 * (m : ℝ) + 1) * RapidSeq.snVal (m + 2) (b - a) :=
          mul_le_mul_of_nonneg_right (by linarith) (RapidSeq.snVal_nonneg _ _)
      _ < (2 * (m : ℝ) + 1) * (ε / (4 * (m : ℝ) + 2)) :=
          mul_lt_mul_of_pos_left hb (by positivity)
      _ = ε / 2 := by field_simp; ring
  have hpart2 : ((μ : Measure RapidDual).real Kᶜ) * 2 < ε / 2 := by
    change ((μ : Measure RapidDual) Kᶜ).toReal * 2 < ε / 2
    linarith
  have hstep12 : |∫ u, ((1 - Real.exp (-(u b) ^ 2 / 2)) - (1 - Real.exp (-(u a) ^ 2 / 2)))
      ∂(μ : Measure RapidDual)| ≤
      2 * (m : ℝ) * RapidSeq.snVal (m + 2) (b - a) + ((μ : Measure RapidDual).real Kᶜ) * 2 :=
    hstep1.trans hstep2
  linarith

/-- Hubbard-Stratonovich multivariate Gaussian integral identity without orthogonal matrices. -/
lemma gaussianPi_integral_exp_neg_sq {N : ℕ} (v : Fin N → ℝ) :
    ∫ z : Fin N → ℝ, Real.exp (-(∑ j : Fin N, v j * z j) ^ 2)
      ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1) =
    1 / Real.sqrt (1 + 2 * ∑ j : Fin N, (v j) ^ 2) := by
  let γ₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => γ₁
  have hγ1_char : ∀ s : ℝ,
      ∫ t : ℝ, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) ∂γ₁ =
        Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 2) := by
    intro s
    have h := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) s
    rw [charFun_apply_real] at h
    have h1 : (∫ t : ℝ, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) ∂γ₁) =
        ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) ∂ProbabilityTheory.gaussianReal 0 1 := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      push_cast; rfl
    rw [h1, h]
    push_cast
    ring_nf
  have hstep1 : ∀ z : Fin N → ℝ,
      (Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) : ℂ) =
      ∫ t : ℝ, Complex.exp (((Real.sqrt 2 * t * ∑ j : Fin N, v j * z j : ℝ) : ℂ) * Complex.I) ∂γ₁ := by
    intro z
    let s : ℝ := ∑ j : Fin N, v j * z j
    have h := hγ1_char (Real.sqrt 2 * s)
    have hsq : -((Real.sqrt 2 * s) ^ 2 : ℝ) / 2 = -(s ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hcast : Complex.exp (-(((Real.sqrt 2 * s) ^ 2 : ℝ) : ℂ) / 2) = (Real.exp (-s ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have : (-(((Real.sqrt 2 * s) ^ 2 : ℝ) : ℂ) / 2) = (((-((Real.sqrt 2 * s) ^ 2) / 2 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [this, hsq]
    rw [← hcast, ← h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    congr 1
    simp only [s]
    push_cast
    ring
  have hLHS : ((∫ z : Fin N → ℝ, Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) ∂γN : ℝ) : ℂ) =
      ∫ t : ℝ, Complex.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2 : ℝ)) ∂γ₁ := by
    have hofR : ((∫ z : Fin N → ℝ, Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) ∂γN : ℝ) : ℂ) =
        ∫ z : Fin N → ℝ, (Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) : ℂ) ∂γN :=
      (integral_ofReal (μ := γN) (f := fun z : Fin N → ℝ => Real.exp (-(∑ j : Fin N, v j * z j) ^ 2))).symm
    rw [hofR]
    simp_rw [hstep1]
    have hint_prod : Integrable
        (Function.uncurry fun (z : Fin N → ℝ) (t : ℝ) =>
          Complex.exp (((Real.sqrt 2 * t * ∑ j : Fin N, v j * z j : ℝ) : ℂ) * Complex.I))
        (γN.prod γ₁) := by
      have hcont : Continuous
          (Function.uncurry fun (z : Fin N → ℝ) (t : ℝ) =>
            Complex.exp (((Real.sqrt 2 * t * ∑ j : Fin N, v j * z j : ℝ) : ℂ) * Complex.I)) := by
        refine Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
        refine (continuous_const.mul continuous_snd).mul ?_
        exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hprod_fn : ∀ z : Fin N → ℝ,
        Complex.exp (((Real.sqrt 2 * t * ∑ j : Fin N, v j * z j : ℝ) : ℂ) * Complex.I) =
        ∏ j : Fin N, Complex.exp (((Real.sqrt 2 * t * v j * z j : ℝ) : ℂ) * Complex.I) := by
      intro z
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp_rw [hprod_fn]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin N => γ₁)
      (f := fun j x => Complex.exp (((Real.sqrt 2 * t * v j * x : ℝ) : ℂ) * Complex.I))]
    simp_rw [hγ1_char]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc -(↑√2 * (t : ℂ) * (v j : ℂ)) ^ 2 / 2
        = -((Real.sqrt 2 : ℂ) ^ 2 * (t : ℂ) ^ 2 * (v j : ℂ) ^ 2 / 2) := by ring
      _ = -(2 * (t : ℂ) ^ 2 * (v j : ℂ) ^ 2 / 2) := by rw [hsq2]
      _ = -((t : ℂ) ^ 2 * (v j : ℂ) ^ 2) := by ring
  have hRHS : ∫ t : ℝ, Real.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2)) ∂γ₁ =
      1 / Real.sqrt (1 + 2 * ∑ j : Fin N, (v j) ^ 2) := by
    let S : ℝ := ∑ j : Fin N, (v j) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show γ₁ = ProbabilityTheory.gaussianReal 0 1 from rfl,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hdens : ∀ t : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 t • Real.exp (-(t ^ 2 * S)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + S) * t ^ 2) := by
      intro t
      simp only [smul_eq_mul, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    change ∫ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 t • Real.exp (-(t ^ 2 * S)) = _
    simp_rw [hdens]
    rw [integral_const_mul, integral_gaussian (1 / 2 + S)]
    have hpos1 : 0 < 2 * Real.pi := by positivity
    have hpos2 : 0 < 1 + 2 * S := by linarith
    have hpi : Real.pi / (1 / 2 + S) = (2 * Real.pi) / (1 + 2 * S) := by field_simp
    rw [hpi, Real.sqrt_div hpos1.le]
    change (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt (1 + 2 * S)) =
      1 / Real.sqrt (1 + 2 * S)
    field_simp [Real.sqrt_ne_zero'.mpr hpos1, Real.sqrt_ne_zero'.mpr hpos2]
  have hLHS_real : ∫ z : Fin N → ℝ, Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) ∂γN =
      ∫ t : ℝ, Real.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2)) ∂γ₁ := by
    have h1 := congrArg Complex.re hLHS
    have h2 : (∫ t : ℝ, Complex.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2 : ℝ)) ∂γ₁) =
        ((∫ t : ℝ, Real.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2)) ∂γ₁ : ℝ) : ℂ) := by
      have h1 : (∫ t : ℝ, Complex.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2 : ℝ)) ∂γ₁) =
          ∫ t : ℝ, ((Real.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2)) : ℝ) : ℂ) ∂γ₁ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Complex.ofReal_exp]; push_cast; rfl
      rw [h1]
      exact integral_ofReal (μ := γ₁)
        (f := fun t : ℝ => Real.exp (-(t ^ 2 * ∑ j : Fin N, (v j) ^ 2)))
    rw [h2, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  exact hLHS_real.trans hRHS

/-- Uniform tightness on RapidDual from scalar evaluation convergence. -/
lemma uniform_tightness_rapidDual [MeasurableSpace RapidDual] [BorelSpace RapidDual]
    (laws : ℕ → ProbabilityMeasure RapidDual) (law : ProbabilityMeasure RapidDual)
    (heval : ∀ (a : RapidSeq) (h : BoundedContinuousFunction ℝ ℝ),
      Tendsto (fun n => ∫ u, h (u a) ∂(laws n : Measure RapidDual)) atTop
        (𝓝 (∫ u, h (u a) ∂(law : Measure RapidDual))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (R : ℝ), 0 ≤ R ∧
      (∀ n : ℕ, (laws n : Measure RapidDual) (dualHilbertBall k R)ᶜ ≤ ENNReal.ofReal ε) ∧
      (law : Measure RapidDual) (dualHilbertBall k R)ᶜ ≤ ENNReal.ofReal ε := by
  let η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  let g : ProbabilityMeasure RapidDual → RapidSeq → ℝ := fun μ a =>
    ∫ u, (1 - Real.exp (-(u a) ^ 2 / 2)) ∂(μ : Measure RapidDual)
  let F : ℕ → Set RapidSeq := fun m =>
    { a : RapidSeq | (∀ n : ℕ, g (laws n) ((1 / ((m : ℝ) + 1)) • a) ≤ η) ∧
        g law ((1 / ((m : ℝ) + 1)) • a) ≤ η }
  have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m => by
    have hsmul : Continuous (fun a : RapidSeq => (1 / ((m : ℝ) + 1)) • a) :=
      continuous_const_smul (1 / ((m : ℝ) + 1))
    have h1 : IsClosed { a : RapidSeq | ∀ n : ℕ, g (laws n) ((1 / ((m : ℝ) + 1)) • a) ≤ η } := by
      have : { a : RapidSeq | ∀ n : ℕ, g (laws n) ((1 / ((m : ℝ) + 1)) • a) ≤ η } =
          ⋂ n : ℕ, { a : RapidSeq | g (laws n) ((1 / ((m : ℝ) + 1)) • a) ≤ η } := by
        ext a; simp
      rw [this]
      exact isClosed_iInter fun n => isClosed_le ((continuous_gaussFunc (laws n)).comp hsmul) continuous_const
    have h2 : IsClosed { a : RapidSeq | g law ((1 / ((m : ℝ) + 1)) • a) ≤ η } :=
      isClosed_le ((continuous_gaussFunc law).comp hsmul) continuous_const
    exact h1.inter h2
  have hF_cover : (⋃ m : ℕ, F m) = Set.univ := by
    ext a
    simp only [mem_iUnion, mem_univ, iff_true]
    have hev_meas : Measurable (fun u : RapidDual => u a) := (continuous_eval_const a).measurable
    let μ_a : ℕ → ProbabilityMeasure ℝ := fun n => (laws n).map hev_meas.aemeasurable
    let μ₀_a : ProbabilityMeasure ℝ := law.map hev_meas.aemeasurable
    have hconv_a : ∀ h : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ x, h x ∂(μ_a n : Measure ℝ)) atTop
          (𝓝 (∫ x, h x ∂(μ₀_a : Measure ℝ))) := by
      intro h
      have heq : ∀ (μ : ProbabilityMeasure RapidDual),
          ∫ x, h x ∂(μ.map hev_meas.aemeasurable : Measure ℝ) =
          ∫ u, h (u a) ∂(μ : Measure RapidDual) := fun μ => by
        change ∫ x, h x ∂((μ : Measure RapidDual).map (fun u => u a)) = _
        exact integral_map hev_meas.aemeasurable h.continuous.aestronglyMeasurable
      have ht := heval a h
      simpa only [μ_a, μ₀_a, heq] using ht
    obtain ⟨M, hMpos, hM_n, hM_0⟩ := uniform_tight_real μ_a μ₀_a hconv_a (show 0 < η / 2 by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (M / Real.sqrt η)
    have hm1 : M / Real.sqrt η < (m : ℝ) + 1 := by linarith
    have hm_sq : M ^ 2 / (2 * ((m : ℝ) + 1) ^ 2) ≤ η / 2 := by
      have h1 : M < ((m : ℝ) + 1) * Real.sqrt η := (div_lt_iff₀ (Real.sqrt_pos.mpr hη)).mp hm1
      have h2 : M ^ 2 ≤ (((m : ℝ) + 1) * Real.sqrt η) ^ 2 :=
        pow_le_pow_left₀ hMpos.le h1.le 2
      rw [mul_pow, Real.sq_sqrt hη.le] at h2
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ 2)]
      linarith
    have hbound_g : ∀ (μ : ProbabilityMeasure RapidDual),
        (μ.map hev_meas.aemeasurable : Measure ℝ) { x : ℝ | M ≤ |x| } ≤ ENNReal.ofReal (η / 2) →
        g μ ((1 / ((m : ℝ) + 1)) • a) ≤ η := by
      intro μ hμ_tail
      let B : Set RapidDual := { u : RapidDual | M ≤ |u a| }
      have hB_meas : MeasurableSet B :=
        (isClosed_le continuous_const (continuous_abs.comp (continuous_eval_const a))).measurableSet
      have hB_le : (μ : Measure RapidDual) B ≤ ENNReal.ofReal (η / 2) := by
        have hmap : (μ.map hev_meas.aemeasurable : Measure ℝ) { x : ℝ | M ≤ |x| } =
            (μ : Measure RapidDual) B := by
          change ((μ : Measure RapidDual).map (fun u => u a)) { x : ℝ | M ≤ |x| } = _
          rw [Measure.map_apply hev_meas (isClosed_le continuous_const continuous_abs).measurableSet]
          rfl
        rwa [← hmap]
      have hpt : ∀ u : RapidDual,
          1 - Real.exp (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2) ≤
          (η / 2) + Set.indicator B (fun _ => (1 : ℝ)) u := by
        intro u
        by_cases hu : u ∈ B
        · rw [Set.indicator_of_mem hu]
          have hpos := Real.exp_pos (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2)
          linarith
        · rw [Set.indicator_of_notMem hu, add_zero]
          have hlt : |u a| < M := not_le.mp hu
          have hscale : (u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2 ≤ M ^ 2 / (2 * ((m : ℝ) + 1) ^ 2) := by
            rw [map_smul, smul_eq_mul, mul_pow, one_div, inv_pow]
            have hsq : (u a) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
            calc (((m : ℝ) + 1) ^ 2)⁻¹ * (u a) ^ 2 / 2
                ≤ (((m : ℝ) + 1) ^ 2)⁻¹ * M ^ 2 / 2 := by gcongr
              _ = M ^ 2 / (2 * ((m : ℝ) + 1) ^ 2) := by field_simp
          have hexp : 1 - (u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2 ≤
              Real.exp (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2) := by
            have hneg : -(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2 =
                -((u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2) := by ring
            rw [hneg]
            have := Real.add_one_le_exp (-((u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2))
            linarith
          linarith
      have hint_l : Integrable
          (fun u : RapidDual => 1 - Real.exp (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2))
          (μ : Measure RapidDual) := by
        have hc : Continuous (fun u : RapidDual =>
            1 - Real.exp (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2)) :=
          continuous_const.sub (Real.continuous_exp.comp
            (((continuous_eval_const _).pow 2).neg.div_const 2))
        refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hpos := Real.exp_pos (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2)
        have hle1 : Real.exp (-(u ((1 / ((m : ℝ) + 1)) • a)) ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u ((1 / ((m : ℝ) + 1)) • a))])
        constructor <;> linarith
      have hint_r : Integrable (fun u : RapidDual =>
          (η / 2) + Set.indicator B (fun _ => (1 : ℝ)) u) (μ : Measure RapidDual) :=
        (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hB_meas)
      calc g μ ((1 / ((m : ℝ) + 1)) • a)
          ≤ ∫ u, ((η / 2) + Set.indicator B (fun _ => (1 : ℝ)) u) ∂(μ : Measure RapidDual) :=
            integral_mono hint_l hint_r hpt
        _ = (η / 2) + ((μ : Measure RapidDual) B).toReal := by
            rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hB_meas),
              integral_const, integral_indicator_const _ hB_meas, smul_eq_mul, smul_eq_mul]
            simp [Measure.real, measure_univ]
        _ ≤ η / 2 + η / 2 := by
            gcongr
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
        _ = η := by ring
    exact ⟨m, fun n => hbound_g (laws n) (hM_n n), hbound_g law hM_0⟩
  -- Apply Baire category on RapidSeq to find some F m₀ with nonempty interior
  have hbaire : ∃ m₀ : ℕ, (interior (F m₀)).Nonempty := by
    by_contra hall
    push Not at hall
    have hdense_compl : ∀ m : ℕ, Dense (F m)ᶜ := fun m => by
      rw [dense_iff_inter_open]
      intro U hUopen hUne
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hsub : U ⊆ F m := fun x hx => by
        by_contra hnot
        have : x ∈ U ∩ (F m)ᶜ := ⟨hx, hnot⟩
        rw [hdisj] at this
        exact this
      obtain ⟨x, hx⟩ := hUne
      have hne_int : (interior (F m)).Nonempty :=
        ⟨x, mem_interior.mpr ⟨U, hsub, hUopen, hx⟩⟩
      rw [hall m] at hne_int
      exact Set.not_nonempty_empty hne_int
    have hdense_iInter : Dense (⋂ m : ℕ, (F m)ᶜ) :=
      BaireSpace.baire_property (fun m => (F m)ᶜ) (fun m => (hF_closed m).isOpen_compl) hdense_compl
    have hempty : (⋂ m : ℕ, (F m)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hF_cover, Set.compl_univ]
    rw [hempty] at hdense_iInter
    exact Set.not_nonempty_empty (hdense_iInter.nonempty)
  obtain ⟨m₀, a₀, ha₀⟩ := hbaire
  have hmem_nhds : F m₀ ∈ 𝓝 a₀ := mem_interior_iff_mem_nhds.mp ha₀
  rw [(RapidSeq.hasBasis_nhds a₀).mem_iff] at hmem_nhds
  obtain ⟨⟨k₀, r₀⟩, hr₀, hball_sub⟩ := hmem_nhds
  -- Uniform bound centered at 0 via subadditivity
  let c₀ : ℝ := r₀ / (4 * ((m₀ : ℝ) + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  have hunif_ball : ∀ (μ : ProbabilityMeasure RapidDual),
      (∀ a ∈ F m₀, g μ ((1 / ((m₀ : ℝ) + 1)) • a) ≤ η) →
      ∀ b : RapidSeq, RapidSeq.snVal k₀ b ≤ 1 →
        ∫ u, (1 - Real.exp (-(c₀ * u b) ^ 2)) ∂(μ : Measure RapidDual) ≤ 2 * η := by
    intro μ hμ b hb
    have ha₀_mem : a₀ ∈ F m₀ := interior_subset ha₀
    have hab_mem : a₀ + (r₀ / 2) • b ∈ F m₀ := by
      apply hball_sub
      change RapidSeq.snVal k₀ ((a₀ + (r₀ / 2) • b) - a₀) < r₀
      rw [add_sub_cancel_left]
      change RapidSeq.rapidSeminorm k₀ ((r₀ / 2) • b) < r₀
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r₀ / 2),
        RapidSeq.rapidSeminorm_apply]
      nlinarith
    have h1 := hμ (a₀ + (r₀ / 2) • b) hab_mem
    have h2 := hμ a₀ ha₀_mem
    have hpt : ∀ u : RapidDual,
        1 - Real.exp (-(c₀ * u b) ^ 2) ≤
        (1 - Real.exp (-(u ((1 / ((m₀ : ℝ) + 1)) • (a₀ + (r₀ / 2) • b))) ^ 2 / 2)) +
        (1 - Real.exp (-(u ((1 / ((m₀ : ℝ) + 1)) • a₀)) ^ 2 / 2)) := by
      intro u
      have hdiff : u ((1 / ((m₀ : ℝ) + 1)) • (a₀ + (r₀ / 2) • b)) -
          u ((1 / ((m₀ : ℝ) + 1)) • a₀) = 2 * c₀ * u b := by
        rw [← map_sub, ← smul_sub, add_sub_cancel_left, smul_smul, map_smul, smul_eq_mul]
        simp only [c₀]
        have hmne : (m₀ : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hmne]
        ring
      have hsq : -(c₀ * u b) ^ 2 = -(2 * c₀ * u b) ^ 2 / 4 := by ring
      rw [hsq, ← hdiff]
      exact one_sub_exp_sub_le _ _
    have hint_f : ∀ c : RapidSeq,
        Integrable (fun u : RapidDual => 1 - Real.exp (-(u c) ^ 2 / 2)) (μ : Measure RapidDual) := by
      intro c
      have hc : Continuous (fun u : RapidDual => 1 - Real.exp (-(u c) ^ 2 / 2)) :=
        continuous_const.sub (Real.continuous_exp.comp
          (((continuous_eval_const c).pow 2).neg.div_const 2))
      refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hpos := Real.exp_pos (-(u c) ^ 2 / 2)
      have hle1 : Real.exp (-(u c) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u c)])
      constructor <;> linarith
    have hint_l : Integrable (fun u : RapidDual => 1 - Real.exp (-(c₀ * u b) ^ 2))
        (μ : Measure RapidDual) := by
      have hc : Continuous (fun u : RapidDual => 1 - Real.exp (-(c₀ * u b) ^ 2)) :=
        continuous_const.sub (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_eval_const b)).pow 2).neg))
      refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hpos := Real.exp_pos (-(c₀ * u b) ^ 2)
      have hle1 : Real.exp (-(c₀ * u b) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (c₀ * u b)])
      constructor <;> linarith
    have hint_sum : Integrable (fun u : RapidDual =>
        (1 - Real.exp (-(u ((1 / ((m₀ : ℝ) + 1)) • (a₀ + (r₀ / 2) • b))) ^ 2 / 2)) +
        (1 - Real.exp (-(u ((1 / ((m₀ : ℝ) + 1)) • a₀)) ^ 2 / 2))) (μ : Measure RapidDual) :=
      (hint_f _).add (hint_f _)
    have hle := integral_mono hint_l hint_sum hpt
    rw [integral_add (hint_f _) (hint_f _)] at hle
    exact hle.trans (by linarith)
  -- Gaussian averaging step: set k₁ = k₀ + 2, M = √(2 / η), R so that 1 - (1 + 2 (c₀/M)^2 R^2)^{-1/2} ≥ 1/2
  let k₁ : ℕ := k₀ + 2
  let M : ℝ := Real.sqrt (2 / η)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 2 / η := Real.sq_sqrt (by positivity)
  let R : ℝ := 2 * M / c₀
  have hR_pos : 0 < R := by positivity
  have htail_core : ∀ (μ : ProbabilityMeasure RapidDual),
      (∀ a ∈ F m₀, g μ ((1 / ((m₀ : ℝ) + 1)) • a) ≤ η) →
      (μ : Measure RapidDual) (dualHilbertBall k₁ R)ᶜ ≤ ENNReal.ofReal ε := by
    intro μ hμ
    -- Bound μ { u | R^2 < S_N(u) } ≤ 6 * η for every N
    let S : ℕ → RapidDual → ℝ := fun N u =>
      ∑ j ∈ Finset.range N, (((j + 1 : ℝ) ^ k₁)⁻¹) ^ 2 * (u (RapidSeq.basisVec j)) ^ 2
    have hN_bound : ∀ N : ℕ,
        (μ : Measure RapidDual) { u : RapidDual | R ^ 2 < S N u } ≤ ENNReal.ofReal (6 * η) := by
      intro N
      let γ₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
      let γN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => γ₁
      let B_N : (Fin N → ℝ) → RapidSeq := fun z =>
        ∑ j : Fin N, ((((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * z j) • RapidSeq.basisVec j
      have hBN_sn : ∀ z : Fin N → ℝ,
          (RapidSeq.snVal k₀ (B_N z)) ^ 2 ≤
          ∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2 := by
        intro z
        have hle : RapidSeq.snVal k₀ (B_N z) ≤
            Real.sqrt (∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2) := by
          apply RapidSeq.snVal_le_of_forall
          intro i
          have hval : (B_N z).val i =
              if hi : i < N then (((i + 1 : ℝ) ^ k₁)⁻¹ * z ⟨i, hi⟩) else 0 := by
            have hsum_val : ∀ (s : Finset (Fin N)),
                (∑ j ∈ s, ((((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * z j) • RapidSeq.basisVec j).val i =
                ∑ j ∈ s, ((((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * z j) * (if i = (j : ℕ) then 1 else 0) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s has ih =>
                rw [Finset.sum_insert has, Finset.sum_insert has, RapidSeq.add_val, ih]
                simp [RapidSeq.smul_val, RapidSeq.basisVec_val]
            rw [hsum_val]
            by_cases hi : i < N
            · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
              · simp
              · intro j _ hj
                have : i ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [dif_neg hi, Finset.sum_eq_zero]
              intro j _
              have : i ≠ (j : ℕ) := fun heq => hi (heq ▸ j.isLt)
              simp [this]
          rw [hval]
          by_cases hi : i < N
          · rw [dif_pos hi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((i + 1 : ℝ) ^ k₁)⁻¹)]
            have hpow : (i + 1 : ℝ) ^ k₀ * ((i + 1 : ℝ) ^ k₁)⁻¹ = ((i + 1 : ℝ) ^ 2)⁻¹ := by
              simp only [k₁, pow_add]
              have hne : (i + 1 : ℝ) ≠ 0 := by positivity
              field_simp
            have hterm : (i + 1 : ℝ) ^ k₀ * (((i + 1 : ℝ) ^ k₁)⁻¹ * |z ⟨i, hi⟩|) =
                ((i + 1 : ℝ) ^ 2)⁻¹ * |z ⟨i, hi⟩| := by
              rw [← mul_assoc, hpow]
            rw [hterm]
            refine Real.le_sqrt_of_sq_le ?_
            have hinv_le : ((i + 1 : ℝ) ^ 2)⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (by positivity)]
              have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
              nlinarith
            have hsq_le : (((i + 1 : ℝ) ^ 2)⁻¹ * |z ⟨i, hi⟩|) ^ 2 ≤
                (((i + 1 : ℝ) ^ 2)⁻¹) * (z ⟨i, hi⟩) ^ 2 := by
              rw [mul_pow, sq_abs, sq]
              calc ((i + 1 : ℝ) ^ 2)⁻¹ * ((i + 1 : ℝ) ^ 2)⁻¹ * (z ⟨i, hi⟩) ^ 2
                  ≤ ((i + 1 : ℝ) ^ 2)⁻¹ * 1 * (z ⟨i, hi⟩) ^ 2 := by gcongr
                _ = ((i + 1 : ℝ) ^ 2)⁻¹ * (z ⟨i, hi⟩) ^ 2 := by ring
            exact hsq_le.trans (Finset.single_le_sum
              (f := fun j : Fin N => (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2)
              (fun j _ => by positivity) (Finset.mem_univ ⟨i, hi⟩))
          · rw [dif_neg hi, abs_zero, mul_zero]; exact Real.sqrt_nonneg _
        have hsq := pow_le_pow_left₀ (RapidSeq.snVal_nonneg _ _) hle 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at hsq
      -- Markov bound on γN { z | M < snVal k₀ (B_N z) } ≤ ofReal η
      let Ebad : Set (Fin N → ℝ) := { z | M ^ 2 < ∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2 }
      have hEbad_meas : MeasurableSet Ebad :=
        (isOpen_lt continuous_const (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).pow 2))).measurableSet
      have hint_sq_coord : ∀ j : Fin N, ∫ z : Fin N → ℝ, (z j) ^ 2 ∂γN = 1 := by
        intro j
        have hproj : MeasurePreserving (fun z : Fin N → ℝ => z j) γN γ₁ :=
          measurePreserving_eval (fun _ : Fin N => γ₁) j
        have heq_map : ∫ z : Fin N → ℝ, (z j) ^ 2 ∂γN = ∫ x : ℝ, x ^ 2 ∂γ₁ := by
          rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable
            ((continuous_pow 2).aestronglyMeasurable)]
        rw [heq_map]
        have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        change ProbabilityTheory.variance id _ = _ at hvar
        rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
        simpa [γ₁, hmean] using hvar
      have hint_sq_int : ∀ j : Fin N, Integrable (fun z : Fin N → ℝ => (z j) ^ 2) γN := by
        intro j
        have hproj : MeasurePreserving (fun z : Fin N → ℝ => z j) γN γ₁ :=
          measurePreserving_eval (fun _ : Fin N => γ₁) j
        have hmem : MemLp (fun x : ℝ => x) 2 γ₁ :=
          ProbabilityTheory.memLp_id_gaussianReal 2
        have h1 : Integrable (fun x : ℝ => x ^ 2) γ₁ := hmem.integrable_sq
        exact (integrable_map_measure ((continuous_pow 2).aestronglyMeasurable)
          hproj.measurable.aemeasurable).mp (by rwa [hproj.map_eq])
      have hint_sum : Integrable (fun z : Fin N → ℝ =>
          ∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2) γN :=
        integrable_finsetSum _ fun j _ => (hint_sq_int j).const_mul _
      have hint_sum_le : ∫ z : Fin N → ℝ,
          (∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2) ∂γN ≤ 2 := by
        rw [integral_finsetSum _ fun j _ => (hint_sq_int j).const_mul _]
        simp_rw [integral_const_mul, hint_sq_coord, mul_one]
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j + 1 : ℝ) ^ 2)⁻¹) N]
        exact sum_range_inv_sq_succ_le N
      have hEbad_le : γN Ebad ≤ ENNReal.ofReal η := by
        have hmarkov : M ^ 2 * (γN Ebad).toReal ≤
            ∫ z : Fin N → ℝ, (∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2) ∂γN := by
          have h1 : ∀ z : Fin N → ℝ,
              Set.indicator Ebad (fun _ => M ^ 2) z ≤
              ∑ j : Fin N, (((j : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (z j) ^ 2 := by
            intro z
            by_cases hz : z ∈ Ebad
            · rw [Set.indicator_of_mem hz]; exact le_of_lt hz
            · rw [Set.indicator_of_notMem hz]; exact Finset.sum_nonneg fun _ _ => by positivity
          have hle := integral_mono ((integrable_const (M ^ 2)).indicator hEbad_meas) hint_sum h1
          rw [integral_indicator_const _ hEbad_meas, smul_eq_mul, mul_comm] at hle
          exact hle
        have htoReal : (γN Ebad).toReal ≤ η := by
          rw [hM_sq] at hmarkov
          have : (2 / η) * (γN Ebad).toReal ≤ 2 := hmarkov.trans hint_sum_le
          have hpos : 0 < 2 / η := by positivity
          have hle1 : (γN Ebad).toReal ≤ 2 / (2 / η) := (le_div_iff₀' hpos).mpr this
          have hsimp : 2 / (2 / η) = η := by field_simp
          linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal htoReal
      -- Fubini step on μ × γN with integrand f(u, z) = 1 - exp(-((c₀ / M) * u (B_N z))^2)
      let f : RapidDual → (Fin N → ℝ) → ℝ := fun u z =>
        1 - Real.exp (-((c₀ / M) * u (B_N z)) ^ 2)
      have hf_eq : ∀ (u : RapidDual) (z : Fin N → ℝ),
          u (B_N z) = ∑ j : Fin N, ((((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * u (RapidSeq.basisVec j)) * z j := by
        intro u z
        simp only [B_N, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hf_cont : Continuous (Function.uncurry f) := by
        have heq : Function.uncurry f = fun p : RapidDual × (Fin N → ℝ) =>
            1 - Real.exp (-((c₀ / M) * ∑ j : Fin N,
              ((((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * p.1 (RapidSeq.basisVec j)) * p.2 j) ^ 2) := by
          ext ⟨u, z⟩; simp [Function.uncurry, f, hf_eq]
        rw [heq]
        refine continuous_const.sub (Real.continuous_exp.comp (((continuous_const.mul ?_).pow 2).neg))
        exact continuous_finsetSum _ fun j _ =>
          (continuous_const.mul ((continuous_eval_const (RapidSeq.basisVec j)).comp continuous_fst)).mul
            ((continuous_apply j).comp continuous_snd)
      have hf_int : Integrable (Function.uncurry f) ((μ : Measure RapidDual).prod γN) := by
        refine Integrable.of_bound hf_cont.aestronglyMeasurable 1 (Eventually.of_forall fun ⟨u, z⟩ => ?_)
        simp only [Function.uncurry, f]
        rw [Real.norm_eq_abs, abs_le]
        have hpos := Real.exp_pos (-((c₀ / M) * u (B_N z)) ^ 2)
        have hle1 : Real.exp (-((c₀ / M) * u (B_N z)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((c₀ / M) * u (B_N z))])
        constructor <;> linarith
      -- Upper bound via ∫_z (∫_u f(u, z) dμ) dγN ≤ 3 * η
      have hinner_z : ∀ z : Fin N → ℝ,
          ∫ u, f u z ∂(μ : Measure RapidDual) ≤ 2 * η + Set.indicator Ebad (fun _ => (1 : ℝ)) z := by
        intro z
        by_cases hz : z ∈ Ebad
        · rw [Set.indicator_of_mem hz]
          have hle1 : ∫ u, f u z ∂(μ : Measure RapidDual) ≤ ∫ _ : RapidDual, (1 : ℝ) ∂(μ : Measure RapidDual) := by
            refine integral_mono ?_ (integrable_const 1) (fun u => ?_)
            · exact Integrable.of_bound (hf_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
                1 (Eventually.of_forall fun u => by
                  rw [Real.norm_eq_abs, abs_le]
                  have := Real.exp_pos (-((c₀ / M) * u (B_N z)) ^ 2)
                  have : Real.exp (-((c₀ / M) * u (B_N z)) ^ 2) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((c₀ / M) * u (B_N z))])
                  constructor <;> linarith)
            · have := Real.exp_pos (-((c₀ / M) * u (B_N z)) ^ 2); linarith
          rw [integral_const, smul_eq_mul] at hle1
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hle1
          linarith
        · rw [Set.indicator_of_notMem hz, add_zero]
          have hsn_le : RapidSeq.snVal k₀ ((1 / M) • B_N z) ≤ 1 := by
            change RapidSeq.rapidSeminorm k₀ ((1 / M) • B_N z) ≤ 1
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / M),
              RapidSeq.rapidSeminorm_apply, one_div, inv_mul_le_iff₀ hM_pos, mul_one]
            have h1 : (RapidSeq.snVal k₀ (B_N z)) ^ 2 ≤ M ^ 2 :=
              (hBN_sn z).trans (not_lt.mp hz)
            nlinarith [sq_nonneg (RapidSeq.snVal k₀ (B_N z) - M), RapidSeq.snVal_nonneg k₀ (B_N z)]
          have h2 := hunif_ball μ hμ ((1 / M) • B_N z) hsn_le
          refine le_trans (le_of_eq ?_) h2
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [f, map_smul, smul_eq_mul]
          congr 2
          ring
      have hdouble_le : ∫ u, (∫ z, f u z ∂γN) ∂(μ : Measure RapidDual) ≤ 3 * η := by
        rw [MeasureTheory.integral_integral_swap hf_int]
        have hint_lhs : Integrable (fun z => ∫ u, f u z ∂(μ : Measure RapidDual)) γN :=
          hf_int.swap.integral_prod_left
        have hint_rhs : Integrable (fun z => 2 * η + Set.indicator Ebad (fun _ => (1 : ℝ)) z) γN :=
          (integrable_const _).add ((integrable_const 1).indicator hEbad_meas)
        calc ∫ z, (∫ u, f u z ∂(μ : Measure RapidDual)) ∂γN
            ≤ ∫ z, (2 * η + Set.indicator Ebad (fun _ => (1 : ℝ)) z) ∂γN :=
              integral_mono hint_lhs hint_rhs hinner_z
          _ = 2 * η + (γN Ebad).toReal := by
              rw [integral_add (integrable_const _) ((integrable_const 1).indicator hEbad_meas),
                integral_const, integral_indicator_const _ hEbad_meas, smul_eq_mul, smul_eq_mul]
              simp [Measure.real, measure_univ]
          _ ≤ 2 * η + η := by
              gcongr
              have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEbad_le
              rwa [ENNReal.toReal_ofReal hη.le] at this
          _ = 3 * η := by ring
      -- Evaluate inner integral ∫_z f(u, z) dγN = 1 - 1 / √(1 + 2 (c₀/M)^2 S_N(u))
      have hinner_u : ∀ u : RapidDual,
          ∫ z, f u z ∂γN = 1 - 1 / Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) := by
        intro u
        let v : Fin N → ℝ := fun j =>
          (c₀ / M) * (((j : ℕ) + 1 : ℝ) ^ k₁)⁻¹ * u (RapidSeq.basisVec j)
        have hfeq : ∀ z : Fin N → ℝ, f u z = 1 - Real.exp (-(∑ j : Fin N, v j * z j) ^ 2) := by
          intro z
          simp only [f, hf_eq, v]
          congr 4
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hfeq]
        have hint_exp : Integrable (fun z : Fin N → ℝ => Real.exp (-(∑ j : Fin N, v j * z j) ^ 2)) γN := by
          have hc : Continuous (fun z : Fin N → ℝ => Real.exp (-(∑ j : Fin N, v j * z j) ^ 2)) :=
            Real.continuous_exp.comp (((continuous_finsetSum _ fun j _ =>
              continuous_const.mul (continuous_apply j)).pow 2).neg)
          refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (∑ j : Fin N, v j * z j)])
        rw [integral_sub (integrable_const 1) hint_exp, integral_const, smul_eq_mul]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        rw [gaussianPi_integral_exp_neg_sq v]
        congr 2
        have hsum_v : ∑ j : Fin N, (v j) ^ 2 = (c₀ / M) ^ 2 * S N u := by
          simp only [v, S]
          rw [Fin.sum_univ_eq_sum_range
            (fun j : ℕ => ((c₀ / M) * (((j + 1 : ℝ) ^ k₁)⁻¹) * u (RapidSeq.basisVec j)) ^ 2) N,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_v]
        ring
      -- Markov on u: if R^2 < S N u then 1 - 1 / √(1 + 2 (c₀/M)^2 S N u) ≥ 1/2
      let Ubad : Set RapidDual := { u : RapidDual | R ^ 2 < S N u }
      have hUbad_meas : MeasurableSet Ubad :=
        (isOpen_lt continuous_const (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_eval_const (RapidSeq.basisVec j)).pow 2))).measurableSet
      have hmarkov_u : ∀ u : RapidDual,
          Set.indicator Ubad (fun _ => (1 / 2 : ℝ)) u ≤ ∫ z, f u z ∂γN := by
        intro u
        rw [hinner_u u]
        have hS_nn : 0 ≤ S N u := Finset.sum_nonneg fun _ _ => by positivity
        by_cases hu : u ∈ Ubad
        · rw [Set.indicator_of_mem hu]
          have hge4 : 4 ≤ 1 + 2 * (c₀ / M) ^ 2 * S N u := by
            have hR2 : (c₀ / M) ^ 2 * R ^ 2 = 4 := by
              simp only [R]
              field_simp
              ring
            have hlt : (c₀ / M) ^ 2 * R ^ 2 < (c₀ / M) ^ 2 * S N u :=
              mul_lt_mul_of_pos_left hu (by positivity)
            linarith
          have hsqrt : 2 ≤ Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) :=
            calc (2 : ℝ) = Real.sqrt 4 :=
                  ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)).symm
              _ ≤ Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) := Real.sqrt_le_sqrt hge4
          have hinv : 1 / Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hsqrt
          linarith
        · rw [Set.indicator_of_notMem hu]
          have hge1 : 1 ≤ Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) :=
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) :=
                  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c₀ / M), hS_nn])
          have hinv : 1 / Real.sqrt (1 + 2 * (c₀ / M) ^ 2 * S N u) ≤ 1 := by
            simpa using one_div_le_one_div_of_le zero_lt_one hge1
          linarith
      have hle_u := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hUbad_meas)
        hf_int.integral_prod_left hmarkov_u
      rw [integral_indicator_const _ hUbad_meas, smul_eq_mul] at hle_u
      have htoReal_u : ((μ : Measure RapidDual) Ubad).toReal ≤ 6 * η := by
        simp only [Measure.real, Function.uncurry] at hle_u
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal htoReal_u
    -- Pass to the increasing union over N: (dualHilbertBall k₁ R)ᶜ = ⋃ N, { u | R^2 < S N u }
    have hcompl_eq : (dualHilbertBall k₁ R)ᶜ = ⋃ N : ℕ, { u : RapidDual | R ^ 2 < S N u } := by
      ext u
      simp [dualHilbertBall, S, not_le]
    have hmono_S : Monotone (fun N : ℕ => { u : RapidDual | R ^ 2 < S N u }) := by
      intro a b hab u hu
      change R ^ 2 < S a u at hu
      change R ^ 2 < S b u
      refine lt_of_lt_of_le hu ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => by positivity
    have htend_U := tendsto_measure_iUnion_atTop (μ := (μ : Measure RapidDual)) hmono_S
    rw [hcompl_eq]
    have hle6 : (μ : Measure RapidDual) (⋃ N : ℕ, { u : RapidDual | R ^ 2 < S N u }) ≤
        ENNReal.ofReal (6 * η) :=
      le_of_tendsto htend_U (Eventually.of_forall hN_bound)
    exact hle6.trans (ENNReal.ofReal_le_ofReal (by simp only [η]; linarith))
  refine ⟨k₁, R, hR_pos.le, ?_, ?_⟩
  · intro n
    exact htail_core (laws n) (fun a ha => ha.1 n)
  · exact htail_core law (fun a ha => ha.2)

/-- Unified weak convergence from uniform tightness and scalar evaluation convergence. -/
lemma weak_conv_of_tight_and_eval
    {Test Dual : Type*} [AddCommGroup Test] [Module ℝ Test]
    [TopologicalSpace Dual] [T2Space Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    (eval : Test → Dual → ℝ)
    (heval_cont : ∀ φ : Test, Continuous (eval φ))
    (heval_add : ∀ φ ψ u, eval (φ + ψ) u = eval φ u + eval ψ u)
    (heval_smul : ∀ (c : ℝ) φ u, eval (c • φ) u = c * eval φ u)
    (heval_sep : ∀ u v : Dual, (∀ φ : Test, eval φ u = eval φ v) → u = v)
    (laws : ℕ → ProbabilityMeasure Dual) (law : ProbabilityMeasure Dual)
    (htight : ∀ ε > 0, ∃ K : Set Dual, IsCompact K ∧
      (∀ n : ℕ, (laws n : Measure Dual) Kᶜ ≤ ENNReal.ofReal ε) ∧
      (law : Measure Dual) Kᶜ ≤ ENNReal.ofReal ε)
    (heval : ∀ (φ : Test) (h : BoundedContinuousFunction ℝ ℝ),
      Tendsto (fun n => ∫ u, h (eval φ u) ∂(laws n : Measure Dual)) atTop
        (𝓝 (∫ u, h (eval φ u) ∂(law : Measure Dual))))
    (h : BoundedContinuousFunction Dual ℝ) :
    Tendsto (fun n => ∫ u, h u ∂(laws n : Measure Dual)) atTop
      (𝓝 (∫ u, h u ∂(law : Measure Dual))) := by
  -- Bound |h u| ≤ Mh
  let Mh : ℝ := ‖h‖ + 1
  have hMh_pos : 0 < Mh := by positivity
  have hh_bound : ∀ u : Dual, |h u| ≤ Mh := fun u =>
    (h.norm_coe_le_norm u).trans (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (8 * Mh + 4)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hK_n, hK_0⟩ := htight δ hδ
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  -- Define the subalgebra of C(K, ℝ) of finite-dim bounded continuous cylinder functions
  let cylSet : Set C(K, ℝ) :=
    { f : C(K, ℝ) | ∃ (m : ℕ) (φ : Fin m → Test) (G : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ),
        ∀ u : K, f u = G (WithLp.toLp 2 (fun i => eval (φ i) u.1)) }
  have hcyl_zero : (0 : C(K, ℝ)) ∈ cylSet := by
    refine ⟨0, Fin.elim0, 0, fun _ => rfl⟩
  have hcyl_one : (1 : C(K, ℝ)) ∈ cylSet := by
    refine ⟨0, Fin.elim0, BoundedContinuousFunction.const _ 1, fun _ => rfl⟩
  have hcyl_add : ∀ f₁ f₂ : C(K, ℝ), f₁ ∈ cylSet → f₂ ∈ cylSet → f₁ + f₂ ∈ cylSet := by
    rintro f₁ f₂ ⟨m₁, φ₁, G₁, h₁⟩ ⟨m₂, φ₂, G₂, h₂⟩
    let φ : Fin (m₁ + m₂) → Test := Fin.append φ₁ φ₂
    let p₁ : EuclideanSpace ℝ (Fin (m₁ + m₂)) → EuclideanSpace ℝ (Fin m₁) :=
      fun x => WithLp.toLp 2 (fun i => x.ofLp (Fin.castAdd m₂ i))
    let p₂ : EuclideanSpace ℝ (Fin (m₁ + m₂)) → EuclideanSpace ℝ (Fin m₂) :=
      fun x => WithLp.toLp 2 (fun i => x.ofLp (Fin.natAdd m₁ i))
    have hp₁ : Continuous p₁ :=
      (EuclideanSpace.equiv (Fin m₁) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply _).comp (EuclideanSpace.equiv (Fin (m₁ + m₂)) ℝ).continuous)
    have hp₂ : Continuous p₂ :=
      (EuclideanSpace.equiv (Fin m₂) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply _).comp (EuclideanSpace.equiv (Fin (m₁ + m₂)) ℝ).continuous)
    refine ⟨m₁ + m₂, φ, G₁.compContinuous ⟨p₁, hp₁⟩ + G₂.compContinuous ⟨p₂, hp₂⟩, fun u => ?_⟩
    simp only [ContinuousMap.add_apply, h₁ u, h₂ u, BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    congr 1
    · congr 1; ext i; simp [p₁, φ]
    · congr 1; ext i; simp [p₂, φ]
  have hcyl_mul : ∀ f₁ f₂ : C(K, ℝ), f₁ ∈ cylSet → f₂ ∈ cylSet → f₁ * f₂ ∈ cylSet := by
    rintro f₁ f₂ ⟨m₁, φ₁, G₁, h₁⟩ ⟨m₂, φ₂, G₂, h₂⟩
    let φ : Fin (m₁ + m₂) → Test := Fin.append φ₁ φ₂
    let p₁ : EuclideanSpace ℝ (Fin (m₁ + m₂)) → EuclideanSpace ℝ (Fin m₁) :=
      fun x => WithLp.toLp 2 (fun i => x.ofLp (Fin.castAdd m₂ i))
    let p₂ : EuclideanSpace ℝ (Fin (m₁ + m₂)) → EuclideanSpace ℝ (Fin m₂) :=
      fun x => WithLp.toLp 2 (fun i => x.ofLp (Fin.natAdd m₁ i))
    have hp₁ : Continuous p₁ :=
      (EuclideanSpace.equiv (Fin m₁) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply _).comp (EuclideanSpace.equiv (Fin (m₁ + m₂)) ℝ).continuous)
    have hp₂ : Continuous p₂ :=
      (EuclideanSpace.equiv (Fin m₂) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply _).comp (EuclideanSpace.equiv (Fin (m₁ + m₂)) ℝ).continuous)
    refine ⟨m₁ + m₂, φ, G₁.compContinuous ⟨p₁, hp₁⟩ * G₂.compContinuous ⟨p₂, hp₂⟩, fun u => ?_⟩
    simp only [ContinuousMap.mul_apply, h₁ u, h₂ u, BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    congr 1
    · congr 1; ext i; simp [p₁, φ]
    · congr 1; ext i; simp [p₂, φ]
  have hcyl_smul : ∀ (c : ℝ) (f : C(K, ℝ)), f ∈ cylSet → c • f ∈ cylSet := by
    rintro c f ⟨m, φ, G, hf⟩
    exact ⟨m, φ, c • G, fun u => by simp [hf u]⟩
  let cylAlg : Subalgebra ℝ C(K, ℝ) :=
    { carrier := cylSet
      mul_mem' := fun ha hb => hcyl_mul _ _ ha hb
      one_mem' := hcyl_one
      add_mem' := fun ha hb => hcyl_add _ _ ha hb
      zero_mem' := hcyl_zero
      algebraMap_mem' := fun c => by
        have : algebraMap ℝ C(K, ℝ) c = c • (1 : C(K, ℝ)) := by ext u; simp
        rw [this]; exact hcyl_smul c 1 hcyl_one }
  -- cylAlg separates points of K via u ↦ arctan(eval φ u)
  have hsep : cylAlg.SeparatesPoints := by
    intro u v huv
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hex : ∃ φ : Test, eval φ u.1 ≠ eval φ v.1 := by
      by_contra hall
      push Not at hall
      exact hne (heval_sep u.1 v.1 hall)
    obtain ⟨φ, hφ⟩ := hex
    let G : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => Real.arctan (x.ofLp 0),
          Real.continuous_arctan.comp ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)⟩
        Real.pi fun x y => by
          rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
          have hx1 := Real.arctan_lt_pi_div_two (x.ofLp 0)
          have hx2 := Real.neg_pi_div_two_lt_arctan (x.ofLp 0)
          have hy1 := Real.arctan_lt_pi_div_two (y.ofLp 0)
          have hy2 := Real.neg_pi_div_two_lt_arctan (y.ofLp 0)
          rw [abs_le]; constructor <;> linarith
    let f : C(K, ℝ) :=
      ⟨fun w : K => Real.arctan (eval φ w.1),
        Real.continuous_arctan.comp ((heval_cont φ).comp continuous_subtype_val)⟩
    have hf_mem : f ∈ cylAlg := ⟨1, fun _ => φ, G, fun w => by simp [f, G]⟩
    refine ⟨f, ⟨f, hf_mem, rfl⟩, ?_⟩
    simp only [f, ContinuousMap.coe_mk]
    intro heq
    exact hφ (Real.arctan_injective heq)
  -- Apply Stone-Weierstrass to h|_K on the compact space K
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let hK_map : C(K, ℝ) := ⟨fun w : K => h w.1, h.continuous.comp continuous_subtype_val⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints cylAlg hsep
  have hmem_cl : hK_map ∈ closure (cylAlg : Set C(K, ℝ)) := by
    have : hK_map ∈ cylAlg.topologicalClosure := by rw [hdense]; exact Algebra.mem_top
    exact this
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨f, hf_mem, hdist⟩ := hmem_cl δ hδ
  obtain ⟨m, φ, G, hf_eq⟩ := hf_mem
  -- Clamp G to [-Mh, Mh]
  let clamp : ℝ → ℝ := fun t => max (-Mh) (min Mh t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_bd : ∀ t : ℝ, |clamp t| ≤ Mh := fun t => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_lip : ∀ s t : ℝ, |s| ≤ Mh → |s - clamp t| ≤ |s - t| := fun s t hs => by
    rw [abs_le] at hs
    simp only [clamp]
    by_cases h1 : t < -Mh
    · have : max (-Mh) (min Mh t) = -Mh := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · by_cases h2 : Mh < t
      · have : max (-Mh) (min Mh t) = Mh := by
          rw [min_eq_left h2.le, max_eq_right (by linarith)]
        rw [this, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have : max (-Mh) (min Mh t) = t := by
          rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]
        rw [this]
  let Gc : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => clamp (G x), hclamp_cont.comp G.continuous⟩ (2 * Mh) fun x y => by
        rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
        have hx := hclamp_bd (G x)
        have hy := hclamp_bd (G y)
        rw [abs_le] at *; constructor <;> linarith
  -- Cramér-Wold convergence for Gc
  have hcw : Tendsto
      (fun n => ∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual)) atTop
      (𝓝 (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual))) := by
    refine cramer_wold_fin laws law (fun i u => eval (φ i) u) (fun i => heval_cont (φ i)) ?_ Gc
    intro t hbcf
    let ψ : Test := ∑ i : Fin m, t i • φ i
    have hlin : ∀ u : Dual, ∑ i : Fin m, t i * eval (φ i) u = eval ψ u := by
      intro u
      have hsum_eval : ∀ (s : Finset (Fin m)),
          eval (∑ i ∈ s, t i • φ i) u = ∑ i ∈ s, t i * eval (φ i) u := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have h0 : eval (0 : Test) u = 0 := by
            have := heval_smul 0 (0 : Test) u
            simpa using this
          simpa using h0
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, heval_add, heval_smul, ih]
      exact (hsum_eval Finset.univ).symm
    simp_rw [hlin]
    exact heval ψ hbcf
  -- Error bound |∫ h dμ - ∫ Gc(Φ) dμ| ≤ δ + 2 * Mh * δ for every μ with μ(Kᶜ) ≤ δ
  have herr : ∀ (μ : ProbabilityMeasure Dual),
      (μ : Measure Dual) Kᶜ ≤ ENNReal.ofReal δ →
      |∫ u, h u ∂(μ : Measure Dual) -
        ∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(μ : Measure Dual)| ≤
        δ + 2 * Mh * δ := by
    intro μ hμK
    let g_u : Dual → ℝ := fun u => Gc (WithLp.toLp 2 (fun i => eval (φ i) u))
    have hg_cont : Continuous g_u :=
      Gc.continuous.comp ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i => heval_cont (φ i)))
    have hg_int : Integrable g_u (μ : Measure Dual) :=
      Integrable.of_bound hg_cont.aestronglyMeasurable Mh
        (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs, g_u, Gc] using hclamp_bd _)
    rw [← integral_sub (h.integrable (μ : Measure Dual)) hg_int]
    have hpt : ∀ u : Dual, |h u - g_u u| ≤ δ + Set.indicator Kᶜ (fun _ => 2 * Mh) u := by
      intro u
      by_cases hu : u ∈ K
      · rw [Set.indicator_of_notMem (by simp [hu]), add_zero]
        have hfu : |h u - f ⟨u, hu⟩| ≤ δ := by
          have h1 := ContinuousMap.norm_coe_le_norm (hK_map - f) ⟨u, hu⟩
          have h2 : ‖hK_map - f‖ < δ := by rwa [← dist_eq_norm]
          simpa [hK_map, Real.norm_eq_abs] using h1.trans h2.le
        have hcl : |h u - g_u u| ≤ |h u - f ⟨u, hu⟩| := by
          have : g_u u = clamp (f ⟨u, hu⟩) := by
            change clamp (G (WithLp.toLp 2 (fun i => eval (φ i) u))) = clamp (f ⟨u, hu⟩)
            rw [hf_eq ⟨u, hu⟩]
          rw [this]
          exact hclamp_lip (h u) (f ⟨u, hu⟩) (hh_bound u)
        exact hcl.trans hfu
      · rw [Set.indicator_of_mem (by simp [hu])]
        have h1 : |h u - g_u u| ≤ 2 * Mh := by
          have ha := hh_bound u
          have hb : |g_u u| ≤ Mh := hclamp_bd _
          calc |h u - g_u u| ≤ |h u| + |g_u u| := abs_sub _ _
            _ ≤ Mh + Mh := add_le_add ha hb
            _ = 2 * Mh := by ring
        linarith
    have hint_rhs : Integrable (fun u : Dual => δ + Set.indicator Kᶜ (fun _ => 2 * Mh) u)
        (μ : Measure Dual) :=
      (integrable_const δ).add ((integrable_const (2 * Mh)).indicator hK_meas.compl)
    calc |∫ u, (h u - g_u u) ∂(μ : Measure Dual)|
        ≤ ∫ u, |h u - g_u u| ∂(μ : Measure Dual) := abs_integral_le_integral_abs
      _ ≤ ∫ u, (δ + Set.indicator Kᶜ (fun _ => 2 * Mh) u) ∂(μ : Measure Dual) :=
          integral_mono ((h.integrable _).sub hg_int).abs hint_rhs hpt
      _ = δ + ((μ : Measure Dual) Kᶜ).toReal * (2 * Mh) := by
          rw [integral_add (integrable_const δ) ((integrable_const (2 * Mh)).indicator hK_meas.compl),
            integral_const, integral_indicator_const _ hK_meas.compl, smul_eq_mul, smul_eq_mul]
          simp [Measure.real, measure_univ]
      _ ≤ δ + δ * (2 * Mh) := by
          gcongr
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμK
          rwa [ENNReal.toReal_ofReal hδ.le] at this
      _ = δ + 2 * Mh * δ := by ring
  rw [Metric.tendsto_nhds] at hcw
  filter_upwards [hcw (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have he1 := herr (laws n) (hK_n n)
  have he2 := herr law hK_0
  have htri : |∫ u, h u ∂(laws n : Measure Dual) - ∫ u, h u ∂(law : Measure Dual)| ≤
      |∫ u, h u ∂(laws n : Measure Dual) - ∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual)| +
      |∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual) -
        ∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual)| +
      |∫ u, h u ∂(law : Measure Dual) - ∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual)| := by
    have : (∫ u, h u ∂(laws n : Measure Dual)) - (∫ u, h u ∂(law : Measure Dual)) =
        ((∫ u, h u ∂(laws n : Measure Dual)) -
          (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual))) +
        ((∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual)) -
          (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual))) -
        ((∫ u, h u ∂(law : Measure Dual)) -
          (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual))) := by ring
    rw [this]
    calc _ ≤ |((∫ u, h u ∂(laws n : Measure Dual)) -
            (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual))) +
          ((∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(laws n : Measure Dual)) -
            (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual)))| +
          |((∫ u, h u ∂(law : Measure Dual)) -
            (∫ u, Gc (WithLp.toLp 2 (fun i => eval (φ i) u)) ∂(law : Measure Dual)))| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  have h2δ : 2 * (δ + 2 * Mh * δ) = ε / 2 := by
    simp only [δ]; field_simp; ring
  linarith

/-- Lévy-Fernique criterion on RapidDual = s'(N). -/
lemma evaluationsDetermineConvergence_rapidDual :
    OMA.S_mo_202581.evaluationsDetermineConvergence RapidSeq RapidDual (fun a u => u a) := by
  letI : MeasurableSpace RapidDual := borel RapidDual
  haveI : BorelSpace RapidDual := ⟨rfl⟩
  intro laws law
  constructor
  · intro heval h
    refine weak_conv_of_tight_and_eval (fun a (u : RapidDual) => u a)
      (fun a => continuous_eval_const a)
      (fun a b u => map_add u a b)
      (fun c a u => by rw [map_smul, smul_eq_mul])
      (fun u v huv => by ext a; exact huv a)
      laws law ?_ heval h
    intro ε hε
    obtain ⟨k, R, hR, hn, h0⟩ := uniform_tightness_rapidDual laws law heval hε
    exact ⟨dualHilbertBall k R, isCompact_dualHilbertBall k R hR, hn, h0⟩
  · intro hweak a h
    exact hweak (h.compContinuous ⟨fun u : RapidDual => u a, continuous_eval_const a⟩)

/-- Lévy-Fernique criterion on the countable product ℕ → RapidDual. -/
lemma evaluationsDetermineConvergence_pi_rapidDual :
    OMA.S_mo_202581.evaluationsDetermineConvergence (ℕ →₀ RapidSeq) (ℕ → RapidDual)
      (fun φ u => φ.sum fun r a => u r a) := by
  intro laws law
  letI : MeasurableSpace (ℕ → RapidDual) := borel (ℕ → RapidDual)
  haveI : BorelSpace (ℕ → RapidDual) := ⟨rfl⟩
  let evalPi : (ℕ →₀ RapidSeq) → (ℕ → RapidDual) → ℝ := fun φ u => φ.sum fun r a => u r a
  have heval_cont : ∀ φ : ℕ →₀ RapidSeq, Continuous (evalPi φ) := fun φ => by
    simp only [evalPi, Finsupp.sum]
    exact continuous_finsetSum _ fun r _ => (continuous_eval_const (φ r)).comp (continuous_apply r)
  have heval_add : ∀ φ ψ u, evalPi (φ + ψ) u = evalPi φ u + evalPi ψ u := fun φ ψ u => by
    simp only [evalPi]
    exact Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)
  have heval_smul : ∀ (c : ℝ) φ u, evalPi (c • φ) u = c * evalPi φ u := fun c φ u => by
    simp only [evalPi, Finsupp.sum]
    rw [Finset.mul_sum]
    have hsub : (c • φ).support ⊆ φ.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp [Finsupp.smul_apply, map_smul, smul_eq_mul]
    · intro r _ hr
      rw [Finsupp.notMem_support_iff.mp hr, map_zero]
  have heval_sep : ∀ u v : ℕ → RapidDual, (∀ φ, evalPi φ u = evalPi φ v) → u = v := by
    intro u v huv
    ext r a
    have h1 := huv (Finsupp.single r a)
    simpa [evalPi, Finsupp.sum_single_index] using h1
  constructor
  · intro heval h
    refine weak_conv_of_tight_and_eval evalPi heval_cont heval_add heval_smul heval_sep
      laws law ?_ heval h
    intro ε hε
    letI : MeasurableSpace RapidDual := borel RapidDual
    haveI : BorelSpace RapidDual := ⟨rfl⟩
    have hcoord_tight : ∀ r : ℕ, ∃ (k : ℕ) (R : ℝ), 0 ≤ R ∧
        (∀ n : ℕ, (laws n : Measure (ℕ → RapidDual))
          ((fun u : ℕ → RapidDual => u r) ⁻¹' (dualHilbertBall k R)ᶜ) ≤
          ENNReal.ofReal (ε / 2 ^ (r + 1))) ∧
        (law : Measure (ℕ → RapidDual))
          ((fun u : ℕ → RapidDual => u r) ⁻¹' (dualHilbertBall k R)ᶜ) ≤
          ENNReal.ofReal (ε / 2 ^ (r + 1)) := by
      intro r
      have hproj_meas : Measurable (fun u : ℕ → RapidDual => u r) := (continuous_apply r).measurable
      let laws_r : ℕ → ProbabilityMeasure RapidDual := fun n => (laws n).map hproj_meas.aemeasurable
      let law_r : ProbabilityMeasure RapidDual := law.map hproj_meas.aemeasurable
      have heval_r : ∀ (a : RapidSeq) (g : BoundedContinuousFunction ℝ ℝ),
          Tendsto (fun n => ∫ v, g (v a) ∂(laws_r n : Measure RapidDual)) atTop
            (𝓝 (∫ v, g (v a) ∂(law_r : Measure RapidDual))) := by
        intro a g
        have heq : ∀ (μ : ProbabilityMeasure (ℕ → RapidDual)),
            ∫ v, g (v a) ∂(μ.map hproj_meas.aemeasurable : Measure RapidDual) =
            ∫ u, g (evalPi (Finsupp.single r a) u) ∂(μ : Measure (ℕ → RapidDual)) := fun μ => by
          change ∫ v, g (v a) ∂((μ : Measure (ℕ → RapidDual)).map (fun u => u r)) = _
          rw [integral_map hproj_meas.aemeasurable (f := fun v : RapidDual => g (v a))
            (g.continuous.comp (continuous_eval_const a)).aestronglyMeasurable]
          simp [evalPi, Finsupp.sum_single_index]
        have ht := heval (Finsupp.single r a) g
        simpa only [laws_r, law_r, heq] using ht
      obtain ⟨k, R, hR, hn, h0⟩ :=
        uniform_tightness_rapidDual laws_r law_r heval_r (show 0 < ε / 2 ^ (r + 1) by positivity)
      have hpre : ∀ (μ : ProbabilityMeasure (ℕ → RapidDual)),
          (μ.map hproj_meas.aemeasurable : Measure RapidDual) (dualHilbertBall k R)ᶜ =
          (μ : Measure (ℕ → RapidDual)) ((fun u => u r) ⁻¹' (dualHilbertBall k R)ᶜ) := fun μ => by
        change ((μ : Measure (ℕ → RapidDual)).map (fun u => u r)) (dualHilbertBall k R)ᶜ = _
        exact Measure.map_apply hproj_meas (isClosed_dualHilbertBall k R).measurableSet.compl
      refine ⟨k, R, hR, ?_, ?_⟩
      · intro n
        have := hn n
        rwa [hpre (laws n)] at this
      · rwa [hpre law] at h0
    choose kr Rr hRr_nn hRr_n hRr_0 using hcoord_tight
    let K : Set (ℕ → RapidDual) := Set.univ.pi fun r => dualHilbertBall (kr r) (Rr r)
    have hK_comp : IsCompact K :=
      isCompact_univ_pi fun r => isCompact_dualHilbertBall (kr r) (Rr r) (hRr_nn r)
    have hcompl_eq : Kᶜ = ⋃ r : ℕ, (fun u : ℕ → RapidDual => u r) ⁻¹' (dualHilbertBall (kr r) (Rr r))ᶜ := by
      ext u; simp [K, Set.mem_pi]
    have htsum_eps : (∑' r : ℕ, ENNReal.ofReal (ε / 2 ^ (r + 1))) ≤ ENNReal.ofReal ε := by
      have hterm : (fun r : ℕ => ε / 2 ^ (r + 1)) = fun r => (ε / 2) * (1 / 2 : ℝ) ^ r := by
        ext r
        rw [pow_succ, one_div, inv_pow]
        ring
      have hgeom : Summable (fun r : ℕ => ε / 2 ^ (r + 1)) := by
        rw [hterm]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_eq : ∑' r : ℕ, (ε / 2 ^ (r + 1)) = ε := by
        rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom, hsum_eq]
    refine ⟨K, hK_comp, ?_, ?_⟩
    · intro n
      rw [hcompl_eq]
      exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun r => hRr_n r n)).trans htsum_eps)
    · rw [hcompl_eq]
      exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun r => hRr_0 r)).trans htsum_eps)
  · intro hweak φ h
    exact hweak (h.compContinuous ⟨evalPi φ, heval_cont φ⟩)

/-- Retraction transfer lemma for evaluationsDetermineConvergence. -/
lemma evaluationsDetermineConvergence_of_retract
    {Test₁ Dual₁ Test₂ Dual₂ : Type}
    [TopologicalSpace Dual₁] [TopologicalSpace Dual₂]
    {eval₁ : Test₁ → Dual₁ → ℝ} {eval₂ : Test₂ → Dual₂ → ℝ}
    (h₂ : OMA.S_mo_202581.evaluationsDetermineConvergence Test₂ Dual₂ eval₂)
    (heval₁_cont : ∀ φ : Test₁, Continuous (eval₁ φ))
    (heval₂_cont : ∀ ψ : Test₂, Continuous (eval₂ ψ))
    (Rstar : Dual₁ → Dual₂) (Jstar : Dual₂ → Dual₁)
    (hR_cont : Continuous Rstar) (hJ_cont : Continuous Jstar)
    (hretract : ∀ u : Dual₁, Jstar (Rstar u) = u)
    (hR_eval : ∀ ψ : Test₂, ∃ φ : Test₁, ∀ u : Dual₁, eval₂ ψ (Rstar u) = eval₁ φ u) :
    OMA.S_mo_202581.evaluationsDetermineConvergence Test₁ Dual₁ eval₁ := by
  intro laws law
  letI : MeasurableSpace Dual₁ := borel Dual₁
  letI : MeasurableSpace Dual₂ := borel Dual₂
  haveI : BorelSpace Dual₁ := ⟨rfl⟩
  haveI : BorelSpace Dual₂ := ⟨rfl⟩
  constructor
  · intro heval₁ h
    let laws₂ : ℕ → ProbabilityMeasure Dual₂ := fun n => (laws n).map hR_cont.measurable.aemeasurable
    let law₂ : ProbabilityMeasure Dual₂ := law.map hR_cont.measurable.aemeasurable
    have heval₂ : ∀ (ψ : Test₂) (g : BoundedContinuousFunction ℝ ℝ),
        Tendsto (fun n => ∫ v, g (eval₂ ψ v) ∂(laws₂ n : Measure Dual₂)) atTop
          (𝓝 (∫ v, g (eval₂ ψ v) ∂(law₂ : Measure Dual₂))) := by
      intro ψ g
      obtain ⟨φ, hφ⟩ := hR_eval ψ
      have heq : ∀ (μ : ProbabilityMeasure Dual₁),
          ∫ v, g (eval₂ ψ v) ∂(μ.map hR_cont.measurable.aemeasurable : Measure Dual₂) =
          ∫ u, g (eval₁ φ u) ∂(μ : Measure Dual₁) := fun μ => by
        change ∫ v, g (eval₂ ψ v) ∂((μ : Measure Dual₁).map Rstar) = _
        rw [integral_map hR_cont.measurable.aemeasurable
          (f := fun v => g (eval₂ ψ v)) (g.continuous.comp (heval₂_cont ψ)).aestronglyMeasurable]
        simp_rw [hφ]
      have ht := heval₁ φ g
      simpa only [laws₂, law₂, heq] using ht
    have hweak₂ := (h₂ laws₂ law₂).mp heval₂ (h.compContinuous ⟨Jstar, hJ_cont⟩)
    have heq_h : ∀ (μ : ProbabilityMeasure Dual₁),
        ∫ v, h (Jstar v) ∂(μ.map hR_cont.measurable.aemeasurable : Measure Dual₂) =
        ∫ u, h u ∂(μ : Measure Dual₁) := fun μ => by
      change ∫ v, h (Jstar v) ∂((μ : Measure Dual₁).map Rstar) = _
      rw [integral_map hR_cont.measurable.aemeasurable
        (f := fun v => h (Jstar v)) (h.continuous.comp hJ_cont).aestronglyMeasurable]
      simp_rw [hretract]
    simpa only [laws₂, law₂, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      heq_h] using hweak₂
  · intro hweak φ h
    exact hweak (h.compContinuous ⟨eval₁ φ, heval₁_cont φ⟩)

/-! ### Stage 3A: Polynomial-growth bijections and unified cube Fourier engine -/

/-- Explicit zigzag bijection Z -> N with linear growth bounds. -/
def zToNat (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs - 1

def natToZ (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -(((n + 1) / 2 : ℕ) : ℤ)

lemma natToZ_zToNat (z : ℤ) : natToZ (zToNat z) = z := by
  unfold zToNat natToZ
  split_ifs with h1 h2 h3
  · omega
  · omega
  · exfalso
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

lemma zToNat_natToZ (n : ℕ) : zToNat (natToZ n) = n := by
  unfold zToNat natToZ
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

def zEquivNat : ℤ ≃ ℕ where
  toFun := zToNat
  invFun := natToZ
  left_inv := natToZ_zToNat
  right_inv := zToNat_natToZ

lemma natAbs_le_zEquivNat (z : ℤ) : z.natAbs ≤ zEquivNat z := by
  change z.natAbs ≤ zToNat z
  unfold zToNat
  split_ifs with h
  · omega
  · have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

lemma zEquivNat_le_two_mul (z : ℤ) : zEquivNat z ≤ 2 * z.natAbs := by
  change zToNat z ≤ 2 * z.natAbs
  unfold zToNat
  split_ifs <;> omega

/-- Polynomial-growth bijection (Fin (d + 1) -> Z) ≃ N. -/
def vecZEquiv : ∀ (d : ℕ), (Fin (d + 1) → ℤ) ≃ ℕ
  | 0 => (Equiv.funUnique (Fin 1) ℤ).trans zEquivNat
  | d + 1 =>
    ((Fin.consEquiv (fun _ : Fin (d + 2) => ℤ)).symm.trans
      (Equiv.prodCongr zEquivNat (vecZEquiv d))).trans Nat.pairEquiv

lemma sum_natAbs_le_vecZEquiv : ∀ (d : ℕ) (m : Fin (d + 1) → ℤ),
    ∑ i : Fin (d + 1), (m i).natAbs ≤ vecZEquiv d m
  | 0, m => by
    rw [Fin.sum_univ_one]
    simp only [vecZEquiv, Equiv.trans_apply, Equiv.funUnique_apply]
    exact natAbs_le_zEquivNat (m 0)
  | d + 1, m => by
    rw [Fin.sum_univ_succ]
    have h0 : (m 0).natAbs ≤ zEquivNat (m 0) := natAbs_le_zEquivNat (m 0)
    have h1 : ∑ i : Fin (d + 1), (m i.succ).natAbs ≤ vecZEquiv d (fun i => m i.succ) :=
      sum_natAbs_le_vecZEquiv d (fun i => m i.succ)
    have hpair := Nat.add_le_pair (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ))
    have hveq : vecZEquiv (d + 1) m = Nat.pair (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ)) := rfl
    rw [hveq]
    omega

lemma vecZEquiv_add_one_le : ∀ (d : ℕ) (m : Fin (d + 1) → ℤ),
    vecZEquiv d m + 1 ≤ (2 * (∑ i : Fin (d + 1), (m i).natAbs) + 2) ^ (2 ^ d)
  | 0, m => by
    rw [Fin.sum_univ_one]
    simp only [vecZEquiv, Equiv.trans_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
      pow_zero, pow_one]
    have := zEquivNat_le_two_mul (m 0)
    omega
  | d + 1, m => by
    set X : ℕ := 2 * (∑ i : Fin (d + 2), (m i).natAbs) + 2
    have h0 : zEquivNat (m 0) + 1 ≤ X := by
      have hz := zEquivNat_le_two_mul (m 0)
      have hle : (m 0).natAbs ≤ ∑ i : Fin (d + 2), (m i).natAbs :=
        Finset.single_le_sum (f := fun i : Fin (d + 2) => (m i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega
    have h0_pow : zEquivNat (m 0) + 1 ≤ X ^ (2 ^ d) :=
      h0.trans (Nat.le_self_pow (Nat.ne_of_gt (pow_pos (by norm_num) d)) X)
    have h1 : vecZEquiv d (fun i => m i.succ) + 1 ≤ X ^ (2 ^ d) := by
      refine (vecZEquiv_add_one_le d (fun i => m i.succ)).trans ?_
      refine Nat.pow_le_pow_left ?_ _
      have hsum : ∑ i : Fin (d + 1), (m i.succ).natAbs ≤ ∑ i : Fin (d + 2), (m i).natAbs := by
        rw [Fin.sum_univ_succ (f := fun i : Fin (d + 2) => (m i).natAbs)]; omega
      omega
    have hmax : max (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ)) + 1 ≤ X ^ (2 ^ d) := by
      rw [← max_add_add_right]
      exact max_le h0_pow h1
    have hveq : vecZEquiv (d + 1) m = Nat.pair (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ)) := rfl
    rw [hveq]
    calc Nat.pair (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ)) + 1
        ≤ (max (zEquivNat (m 0)) (vecZEquiv d (fun i => m i.succ)) + 1) ^ 2 :=
          Nat.pair_lt_max_add_one_sq _ _
      _ ≤ (X ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left hmax 2
      _ = X ^ (2 ^ (d + 1)) := by rw [← pow_mul, pow_succ]

/-- Polynomial-growth bijection (Fin (d + 1) -> Z) x Bool ≃ N. -/
def modeEquiv (d : ℕ) : (Fin (d + 1) → ℤ) × Bool ≃ ℕ where
  toFun p := 2 * vecZEquiv d p.1 + if p.2 then 1 else 0
  invFun n := ((vecZEquiv d).symm (n / 2), decide (n % 2 = 1))
  left_inv p := by
    rcases p with ⟨m, b⟩
    cases b
    · simp
    · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rw [show (2 * vecZEquiv d m + 1) / 2 = vecZEquiv d m by omega]
        exact (vecZEquiv d).symm_apply_apply m
      · omega
  right_inv n := by
    by_cases h : n % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

lemma sum_natAbs_le_modeEquiv (d : ℕ) (p : (Fin (d + 1) → ℤ) × Bool) :
    ∑ i : Fin (d + 1), (p.1 i).natAbs ≤ modeEquiv d p := by
  have h := sum_natAbs_le_vecZEquiv d p.1
  change _ ≤ 2 * vecZEquiv d p.1 + if p.2 then 1 else 0
  omega

lemma modeEquiv_add_one_le (d : ℕ) (p : (Fin (d + 1) → ℤ) × Bool) :
    modeEquiv d p + 1 ≤ 2 * (2 * (∑ i : Fin (d + 1), (p.1 i).natAbs) + 2) ^ (2 ^ d) := by
  have h := vecZEquiv_add_one_le d p.1
  change 2 * vecZEquiv d p.1 + (if p.2 then 1 else 0) + 1 ≤ _
  cases p.2 <;> simp <;> omega

/-- Polynomial-growth bijection (Fin (d + 1) -> Z) x ((Fin (d + 1) -> Z) x Bool) ≃ N. -/
def shiftModeEquiv (d : ℕ) : (Fin (d + 1) → ℤ) × ((Fin (d + 1) → ℤ) × Bool) ≃ ℕ :=
  (Equiv.prodCongr (vecZEquiv d) (modeEquiv d)).trans Nat.pairEquiv

lemma sum_natAbs_le_shiftModeEquiv (d : ℕ)
    (p : (Fin (d + 1) → ℤ) × ((Fin (d + 1) → ℤ) × Bool)) :
    (∑ i : Fin (d + 1), (p.1 i).natAbs) + (∑ i : Fin (d + 1), (p.2.1 i).natAbs) ≤
      shiftModeEquiv d p := by
  have h1 := sum_natAbs_le_vecZEquiv d p.1
  have h2 := sum_natAbs_le_modeEquiv d p.2
  have hp := Nat.add_le_pair (vecZEquiv d p.1) (modeEquiv d p.2)
  change _ ≤ Nat.pair (vecZEquiv d p.1) (modeEquiv d p.2)
  omega

lemma shiftModeEquiv_add_one_le (d : ℕ)
    (p : (Fin (d + 1) → ℤ) × ((Fin (d + 1) → ℤ) × Bool)) :
    shiftModeEquiv d p + 1 ≤
      (2 * (2 * ((∑ i : Fin (d + 1), (p.1 i).natAbs) +
        (∑ i : Fin (d + 1), (p.2.1 i).natAbs)) + 2) ^ (2 ^ d)) ^ 2 := by
  set S := (∑ i : Fin (d + 1), (p.1 i).natAbs) + (∑ i : Fin (d + 1), (p.2.1 i).natAbs)
  set B := 2 * (2 * S + 2) ^ (2 ^ d)
  have h1 : vecZEquiv d p.1 + 1 ≤ B := by
    have hv := vecZEquiv_add_one_le d p.1
    have hmono : (2 * (∑ i : Fin (d + 1), (p.1 i).natAbs) + 2) ^ (2 ^ d) ≤ (2 * S + 2) ^ (2 ^ d) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  have h2 : modeEquiv d p.2 + 1 ≤ B := by
    have hm := modeEquiv_add_one_le d p.2
    have hmono : (2 * (∑ i : Fin (d + 1), (p.2.1 i).natAbs) + 2) ^ (2 ^ d) ≤ (2 * S + 2) ^ (2 ^ d) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  have hmax : max (vecZEquiv d p.1) (modeEquiv d p.2) + 1 ≤ B := by
    rw [← max_add_add_right]
    exact max_le h1 h2
  have hse : shiftModeEquiv d p = Nat.pair (vecZEquiv d p.1) (modeEquiv d p.2) := rfl
  rw [hse]
  exact (Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left hmax 2)

lemma continuous_fin_cons (d : ℕ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

lemma contDiff_fin_cons (d : ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => (Fin.cons t y : Fin (d + 1) → ℝ)) := by
  refine contDiff_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin d → ℝ => t))
  · simpa using (contDiff_apply ℝ ℝ j)

/-- Recursive normalized integral over the cube [-1, 1]^d. -/
def cubeIntegral : ∀ (d : ℕ), ((Fin d → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | d + 1, f => (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, cubeIntegral d (fun y => f (Fin.cons t y))

lemma cubeIntegral_congr_cube : ∀ {d : ℕ} {f g : (Fin d → ℝ) → ℂ},
    (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → f x = g x) →
    cubeIntegral d f = cubeIntegral d g
  | 0, _, _, h => h Fin.elim0 (fun i => Fin.elim0 i)
  | d + 1, f, g, h => by
    simp only [cubeIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    refine cubeIntegral_congr_cube fun y hy => h (Fin.cons t y) fun i => ?_
    refine Fin.cases ht hy i

lemma continuous_cubeIntegral : ∀ {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → (Fin d → ℝ) → ℂ},
    Continuous (Function.uncurry f) →
    Continuous (fun a : X => cubeIntegral d (f a))
  | _, _, 0, f, hf =>
    hf.comp (continuous_id.prodMk continuous_const)
  | X, _, d + 1, f, hf => by
    simp only [cubeIntegral]
    refine continuous_const.mul ?_
    let g : (X × ℝ) → (Fin d → ℝ) → ℂ := fun p y => f p.1 (Fin.cons p.2 y)
    have hg_cont : Continuous (Function.uncurry g) := by
      have hcons : Continuous (fun q : (X × ℝ) × (Fin d → ℝ) =>
          (q.1.1, (Fin.cons q.1.2 q.2 : Fin (d + 1) → ℝ))) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_fin_cons d).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact hf.comp hcons
    have hinner : Continuous (fun p : X × ℝ => cubeIntegral d (g p)) :=
      continuous_cubeIntegral hg_cont
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a t => cubeIntegral d (fun y => f a (Fin.cons t y))) hinner (-1) 1

lemma cubeIntegral_add : ∀ {d : ℕ} {f g : (Fin d → ℝ) → ℂ},
    Continuous f → Continuous g →
    cubeIntegral d (fun x => f x + g x) = cubeIntegral d f + cubeIntegral d g
  | 0, _, _, _, _ => rfl
  | d + 1, f, g, hf, hg => by
    simp only [cubeIntegral]
    have hcons : ∀ t : ℝ, Continuous (fun y : Fin d → ℝ => (Fin.cons t y : Fin (d + 1) → ℝ)) :=
      fun t => (continuous_fin_cons d).comp (continuous_const.prodMk continuous_id)
    have hcongr : ∀ t : ℝ,
        cubeIntegral d (fun y => f (Fin.cons t y) + g (Fin.cons t y)) =
        cubeIntegral d (fun y => f (Fin.cons t y)) + cubeIntegral d (fun y => g (Fin.cons t y)) :=
      fun t => cubeIntegral_add (hf.comp (hcons t)) (hg.comp (hcons t))
    simp_rw [hcongr]
    have hf_cont : Continuous (fun t : ℝ => cubeIntegral d (fun y => f (Fin.cons t y))) :=
      continuous_cubeIntegral (hf.comp (continuous_fin_cons d))
    have hg_cont : Continuous (fun t : ℝ => cubeIntegral d (fun y => g (Fin.cons t y))) :=
      continuous_cubeIntegral (hg.comp (continuous_fin_cons d))
    rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), mul_add]

lemma cubeIntegral_const_mul : ∀ {d : ℕ} (c : ℂ) {f : (Fin d → ℝ) → ℂ},
    Continuous f →
    cubeIntegral d (fun x => c * f x) = c * cubeIntegral d f
  | 0, _, _, _ => rfl
  | d + 1, c, f, hf => by
    simp only [cubeIntegral]
    have hcons : ∀ t : ℝ, Continuous (fun y : Fin d → ℝ => (Fin.cons t y : Fin (d + 1) → ℝ)) :=
      fun t => (continuous_fin_cons d).comp (continuous_const.prodMk continuous_id)
    have hcongr : ∀ t : ℝ,
        cubeIntegral d (fun y => c * f (Fin.cons t y)) =
        c * cubeIntegral d (fun y => f (Fin.cons t y)) :=
      fun t => cubeIntegral_const_mul c (hf.comp (hcons t))
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    ring

lemma norm_cubeIntegral_le : ∀ {d : ℕ} {f : (Fin d → ℝ) → ℂ} {M : ℝ},
    0 ≤ M →
    (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ‖f x‖ ≤ M) →
    ‖cubeIntegral d f‖ ≤ M
  | 0, _, _, _, h => h Fin.elim0 (fun i => Fin.elim0 i)
  | d + 1, f, M, hM, h => by
    simp only [cubeIntegral, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hint : ‖∫ t in (-1 : ℝ)..1, cubeIntegral d (fun y => f (Fin.cons t y))‖ ≤ M * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      exact norm_cubeIntegral_le hM fun y hy => h (Fin.cons t y) (Fin.cases ht' hy)
    have h2 : |1 - (-1 : ℝ)| = 2 := by norm_num
    rw [h2] at hint
    linarith

lemma hasDerivAt_cubeIntegral : ∀ {d : ℕ} {f f' : ℝ → (Fin d → ℝ) → ℂ},
    Continuous (Function.uncurry f) →
    Continuous (Function.uncurry f') →
    (∀ s x, HasDerivAt (fun t => f t x) (f' s x) s) →
    ∀ s : ℝ, HasDerivAt (fun t => cubeIntegral d (f t)) (cubeIntegral d (f' s)) s
  | 0, _, _, _, _, hdiff, s => hdiff s Fin.elim0
  | d + 1, f, f', hf, hf', hdiff, s => by
    simp only [cubeIntegral]
    let g : ℝ → ℝ → (Fin d → ℝ) → ℂ := fun a t y => f a (Fin.cons t y)
    let g' : ℝ → ℝ → (Fin d → ℝ) → ℂ := fun a t y => f' a (Fin.cons t y)
    have hcons_cont : Continuous (fun q : (ℝ × ℝ) × (Fin d → ℝ) =>
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (d + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fin_cons d).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hF_cont : Continuous (fun p : ℝ × ℝ => cubeIntegral d (g p.1 p.2)) :=
      continuous_cubeIntegral (hf.comp hcons_cont)
    have hF'_cont : Continuous (fun p : ℝ × ℝ => cubeIntegral d (g' p.1 p.2)) :=
      continuous_cubeIntegral (hf'.comp hcons_cont)
    have hK_comp : IsCompact (Set.Icc (s - 1) (s + 1) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hdiff_inner : ∀ (a t : ℝ),
        HasDerivAt (fun u => cubeIntegral d (g u t)) (cubeIntegral d (g' a t)) a := by
      intro a t
      have h1 : Continuous (Function.uncurry fun u y => g u t y) :=
        hf.comp (continuous_fst.prodMk ((continuous_fin_cons d).comp (continuous_const.prodMk continuous_snd)))
      have h2 : Continuous (Function.uncurry fun u y => g' u t y) :=
        hf'.comp (continuous_fst.prodMk ((continuous_fin_cons d).comp (continuous_const.prodMk continuous_snd)))
      exact hasDerivAt_cubeIntegral h1 h2 (fun u y => hdiff u (Fin.cons t y)) a
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun a t => cubeIntegral d (g a t))
      (F' := fun a t => cubeIntegral d (g' a t))
      (x₀ := s) (s := Set.Icc (s - 1) (s + 1)) (bound := fun _ => M)
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun a =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ht a ha => by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        exact hM (a, t) ⟨ha, Set.Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ a _ => hdiff_inner a t)
    exact hderiv.2.const_mul (1 / 2 : ℂ)

/-- Multivariate Fourier coefficient on [-1, 1]^d (period 2 in each coordinate). -/
def cubeFourierCoeff (d : ℕ) (f : (Fin d → ℝ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  cubeIntegral d (fun x =>
    Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) * f x)

lemma cubeFourierCoeff_add {d : ℕ} {f g : (Fin d → ℝ) → ℂ} (m : Fin d → ℤ)
    (hf : Continuous f) (hg : Continuous g) :
    cubeFourierCoeff d (fun x => f x + g x) m =
      cubeFourierCoeff d f m + cubeFourierCoeff d g m := by
  have hexp : Continuous (fun x : Fin d → ℝ =>
      Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I))) := by
    refine Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp ?_).mul continuous_const).neg)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  simp only [cubeFourierCoeff, mul_add]
  exact cubeIntegral_add (hexp.mul hf) (hexp.mul hg)

lemma cubeFourierCoeff_const_mul {d : ℕ} (c : ℂ) {f : (Fin d → ℝ) → ℂ} (m : Fin d → ℤ)
    (hf : Continuous f) :
    cubeFourierCoeff d (fun x => c * f x) m = c * cubeFourierCoeff d f m := by
  have hexp : Continuous (fun x : Fin d → ℝ =>
      Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I))) := by
    refine Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp ?_).mul continuous_const).neg)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  have hfn : (fun x : Fin d → ℝ =>
      Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) * (c * f x)) =
      (fun x : Fin d → ℝ =>
      c * (Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) * f x)) := by
    ext x; ring
  simp only [cubeFourierCoeff]
  rw [hfn]
  exact cubeIntegral_const_mul c (hexp.mul hf)

lemma norm_cubeFourierCoeff_le {d : ℕ} {f : (Fin d → ℝ) → ℂ} {M : ℝ} (m : Fin d → ℤ)
    (hM : 0 ≤ M) (hf : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ‖f x‖ ≤ M) :
    ‖cubeFourierCoeff d f m‖ ≤ M := by
  refine norm_cubeIntegral_le hM fun x hx => ?_
  rw [norm_mul]
  have h1 : ‖Complex.exp (-(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have : -(((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi * ∑ i : Fin d, (m i : ℝ) * x i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  exact hf x hx

lemma fourier_neg_period_two (k : ℤ) (t : ℝ) :
    fourier (-k) (t : AddCircle (2 : ℝ)) =
      Complex.exp (-(((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma fourier_pos_period_two (k : ℤ) (t : ℝ) :
    fourier k (t : AddCircle (2 : ℝ)) =
      Complex.exp ((((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma cubeFourierCoeff_succ {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℂ} (hf : Continuous f)
    (m : Fin (d + 1) → ℤ) :
    cubeFourierCoeff (d + 1) f m =
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
        (fun t => cubeFourierCoeff d (fun y => f (Fin.cons t y)) (fun j => m j.succ)) (m 0) := by
  rw [fourierCoeffOn_eq_integral]
  have hsub : ((1 : ℝ) - (-1 : ℝ)) = 2 := by norm_num
  simp only [cubeFourierCoeff, cubeIntegral, smul_eq_mul, Complex.real_smul, hsub]
  congr 1
  · norm_num
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcons : Continuous (fun y : Fin d → ℝ => (Fin.cons t y : Fin (d + 1) → ℝ)) :=
    (continuous_fin_cons d).comp (continuous_const.prodMk continuous_id)
  have hcont_inner : Continuous (fun y : Fin d → ℝ =>
      Complex.exp (-(((Real.pi * ∑ j : Fin d, (m j.succ : ℝ) * y j : ℝ) : ℂ) * Complex.I)) *
        f (Fin.cons t y)) := by
    refine (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp ?_).mul continuous_const).neg)).mul (hf.comp hcons)
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  rw [fourier_coe_apply, ← cubeIntegral_const_mul _ hcont_inner]
  refine cubeIntegral_congr_cube fun y _ => ?_
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have h12 : (((1 : ℝ) - (-1 : ℝ) : ℝ) : ℂ) = 2 := by norm_num
  rw [h12]
  push_cast
  ring

/-- Partial derivative along coordinate i using fderiv. -/
def coordDeriv {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  fun x => fderiv ℝ f x (Pi.single i 1)

lemma contDiff_coordDeriv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (coordDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma coordDeriv_zero_of_out {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0) :
    ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → coordDeriv i f x = 0 := by
  intro x ⟨j, hj⟩
  have hopen : IsOpen { y : Fin d → ℝ | (7 / 8 : ℝ) < |y j| } :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_apply j))
  have hev : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds hj] with y hy
    exact hsupp y ⟨j, hy⟩
  have h0 : fderiv ℝ (fun _ : Fin d → ℝ => (0 : ℂ)) x = 0 := fderiv_const_apply (0 : ℂ)
  simp only [coordDeriv, hev.fderiv_eq, h0, ContinuousLinearMap.zero_apply]

lemma hasDerivAt_update_coordDeriv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => f (Function.update x i s)) (coordDeriv i f (Function.update x i t)) t := by
  have hupd : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i 1) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id t
    · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const t (x j)
  exact ((hf.differentiable (by simp)) (Function.update x i t)).hasFDerivAt.comp_hasDerivAt t hupd

lemma norm_iteratedFDeriv_coordDeriv_le {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (coordDeriv i f) x‖ ≤ ‖iteratedFDeriv ℝ (r + 1) f x‖ := by
  let ev : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    have hpinorm : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    calc ‖L (Pi.single i 1)‖ ≤ ‖L‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := by gcongr
      _ = 1 * ‖L‖ := by ring
  have hcomp : coordDeriv i f = ev ∘ (fderiv ℝ f) := rfl
  rw [hcomp, ev.iteratedFDeriv_comp_left ((hf.fderiv_right (by simp)).contDiffAt)
    (WithTop.coe_le_coe.mpr le_top)]
  calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ f) x)‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ f) x‖ :=
        ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ r (fderiv ℝ f) x‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ (r + 1) f x‖ := by
        rw [one_mul, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.norm_map]

lemma cubeFourierCoeff_coordDeriv : ∀ {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0)
    (m : Fin d → ℤ) (i : Fin d) (hmi : m i ≠ 0),
    cubeFourierCoeff d f m =
      (1 / (Complex.I * Real.pi * (m i : ℂ))) * cubeFourierCoeff d (coordDeriv i f) m
  | 0, _, _, _, _, i, _ => Fin.elim0 i
  | d + 1, f, hf, hsupp, m, i, hmi => by
    revert hmi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hmi0
      rw [cubeFourierCoeff_succ hf.continuous m,
        cubeFourierCoeff_succ (contDiff_coordDeriv 0 hf).continuous m]
      let F : ℝ → ℂ := fun t => cubeFourierCoeff d (fun y => f (Fin.cons t y)) (fun j => m j.succ)
      let F' : ℝ → ℂ := fun t => cubeFourierCoeff d (fun y => coordDeriv 0 f (Fin.cons t y)) (fun j => m j.succ)
      have hcons_cont : Continuous (fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) :=
        continuous_fin_cons d
      have hexp_cont : Continuous (fun p : ℝ × (Fin d → ℝ) =>
          Complex.exp (-(((Real.pi * ∑ j : Fin d, (m j.succ : ℝ) * p.2 j : ℝ) : ℂ) * Complex.I))) := by
        refine Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp ?_).mul continuous_const).neg)
        exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp continuous_snd))
      have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
        intro t
        have hcont1 : Continuous (Function.uncurry fun (s : ℝ) (y : Fin d → ℝ) =>
            Complex.exp (-(((Real.pi * ∑ j : Fin d, (m j.succ : ℝ) * y j : ℝ) : ℂ) * Complex.I)) *
              f (Fin.cons s y)) := hexp_cont.mul (hf.continuous.comp hcons_cont)
        have hcont2 : Continuous (Function.uncurry fun (s : ℝ) (y : Fin d → ℝ) =>
            Complex.exp (-(((Real.pi * ∑ j : Fin d, (m j.succ : ℝ) * y j : ℝ) : ℂ) * Complex.I)) *
              coordDeriv 0 f (Fin.cons s y)) :=
          hexp_cont.mul ((contDiff_coordDeriv 0 hf).continuous.comp hcons_cont)
        refine hasDerivAt_cubeIntegral hcont1 hcont2 (fun s y => ?_) t
        have hupd_eq : (fun u => f (Fin.cons u y)) =
            (fun u => f (Function.update (Fin.cons s y : Fin (d + 1) → ℝ) 0 u)) := by
          ext u; congr 1; ext k; refine Fin.cases ?_ ?_ k <;> simp
        have hupd_self : Function.update (Fin.cons s y : Fin (d + 1) → ℝ) 0 s = Fin.cons s y := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp
        have hd := hasDerivAt_update_coordDeriv 0 hf (Fin.cons s y) s
        rw [hupd_self, ← hupd_eq] at hd
        exact hd.const_mul _
      have hF'_cont : Continuous F' :=
        continuous_cubeIntegral (hexp_cont.mul ((contDiff_coordDeriv 0 hf).continuous.comp hcons_cont))
      have hbdry : F 1 - F (-1) = 0 := by
        have h0 : cubeIntegral d (fun _ => (0 : ℂ)) = 0 := by
          have := cubeIntegral_const_mul (0 : ℂ) (f := fun _ : Fin d → ℝ => (0 : ℂ)) continuous_const
          simpa using this
        have hF1 : F 1 = 0 := by
          have hz : ∀ y : Fin d → ℝ, f (Fin.cons (1 : ℝ) y) = 0 :=
            fun y => hsupp (Fin.cons 1 y) ⟨0, by norm_num⟩
          simp only [F, cubeFourierCoeff, hz, mul_zero, h0]
        have hFm1 : F (-1) = 0 := by
          have hz : ∀ y : Fin d → ℝ, f (Fin.cons (-1 : ℝ) y) = 0 :=
            fun y => hsupp (Fin.cons (-1) y) ⟨0, by norm_num⟩
          simp only [F, cubeFourierCoeff, hz, mul_zero, h0]
        rw [hF1, hFm1, sub_zero]
      have hibp := fourierCoeffOn_of_hasDerivAt (by norm_num : (-1 : ℝ) < 1) hmi0
        (fun x _ => hF_deriv x) (hF'_cont.intervalIntegrable _ _)
      rw [hbdry, mul_zero, zero_sub] at hibp
      rw [hibp]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm0 : ((m 0 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hmi0
      push_cast
      field_simp [hpi, hm0, Complex.I_ne_zero]
      ring
    · intro hmij
      rw [cubeFourierCoeff_succ hf.continuous m,
        cubeFourierCoeff_succ (contDiff_coordDeriv j.succ hf).continuous m]
      simp only [fourierCoeffOn_eq_integral, smul_eq_mul]
      have hmul : (1 / (1 - (-1 : ℝ)) : ℝ) •
          ((1 / (Complex.I * Real.pi * (m j.succ : ℂ))) *
            ∫ x in (-1 : ℝ)..1, fourier (-m 0) ((x : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) *
              cubeFourierCoeff d (fun y => coordDeriv j.succ f (Fin.cons x y)) (fun k => m k.succ)) =
          (1 / (Complex.I * Real.pi * (m j.succ : ℂ))) *
          ((1 / (1 - (-1 : ℝ)) : ℝ) •
            ∫ x in (-1 : ℝ)..1, fourier (-m 0) ((x : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) *
              cubeFourierCoeff d (fun y => coordDeriv j.succ f (Fin.cons x y)) (fun k => m k.succ)) := by
        simp [Complex.real_smul]; ring
      rw [← hmul]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hft : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => f (Fin.cons t y)) :=
        hf.comp (contDiff_fin_cons d t)
      have hsuppt : ∀ y : Fin d → ℝ, (∃ k, (7 / 8 : ℝ) < |y k|) → f (Fin.cons t y) = 0 :=
        fun y ⟨k, hk⟩ => hsupp (Fin.cons t y) ⟨k.succ, by simpa using hk⟩
      have hih := cubeFourierCoeff_coordDeriv hft hsuppt (fun k => m k.succ) j hmij
      have hderiv_eq : coordDeriv j (fun y : Fin d → ℝ => f (Fin.cons t y)) =
          fun y => coordDeriv j.succ f (Fin.cons t y) := by
        ext y
        have h1 := hasDerivAt_update_coordDeriv j hft y (y j)
        have h2 := hasDerivAt_update_coordDeriv j.succ hf (Fin.cons t y) (y j)
        rw [Function.update_eq_self] at h1
        have heq_fn : (fun s => f (Fin.cons t (Function.update y j s))) =
            (fun s => f (Function.update (Fin.cons t y : Fin (d + 1) → ℝ) j.succ s)) := by
          ext s; congr 1; ext k; refine Fin.cases ?_ (fun l => ?_) k
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hlj : l = j <;> simp [hlj]
        rw [heq_fn] at h1
        have hupd_self : Function.update (Fin.cons t y : Fin (d + 1) → ℝ) j.succ (y j) = Fin.cons t y := by
          ext k; refine Fin.cases ?_ (fun l => ?_) k
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hlj : l = j <;> simp [hlj]
        rw [hupd_self] at h2
        exact h1.unique h2
      rw [hderiv_eq] at hih
      rw [hih]; ring

lemma norm_cubeFourierCoeff_pow_le {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0)
    (m : Fin d → ℤ) (i : Fin d) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : Fin d → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ((m i).natAbs : ℝ) ^ k * ‖cubeFourierCoeff d f m‖ ≤ M := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, one_mul]
    refine norm_cubeFourierCoeff_le m hM fun x hx => ?_
    have := hbound x hx
    rwa [norm_iteratedFDeriv_zero] at this
  | succ k ih =>
    by_cases hmi : m i = 0
    · simp [hmi, hM]
    · rw [cubeFourierCoeff_coordDeriv hf hsupp m i hmi, norm_mul, norm_div, norm_one]
      have hdenom : ‖Complex.I * Real.pi * (m i : ℂ)‖ = Real.pi * ((m i).natAbs : ℝ) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, ← Int.cast_abs,
          Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hdenom]
      have hmi_pos : (0 : ℝ) < ((m i).natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hmi)
      have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have hih := ih (contDiff_coordDeriv i hf) (coordDeriv_zero_of_out i hsupp) fun x hx =>
        (norm_iteratedFDeriv_coordDeriv_le i hf k x).trans (hbound x hx)
      calc ((m i).natAbs : ℝ) ^ (k + 1) * (1 / (Real.pi * ((m i).natAbs : ℝ)) *
              ‖cubeFourierCoeff d (coordDeriv i f) m‖)
          = (1 / Real.pi) * (((m i).natAbs : ℝ) ^ k * ‖cubeFourierCoeff d (coordDeriv i f) m‖) := by
            rw [pow_succ]; field_simp [Real.pi_ne_zero, hmi_pos.ne']
        _ ≤ 1 * M := by
            have h1 : (1 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi_ge
            exact mul_le_mul h1 hih (by positivity) zero_le_one
        _ = M := one_mul M

lemma norm_cubeFourierCoeff_rapid {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0)
    (m : Fin d → ℤ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x : Fin d → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → ‖f x‖ ≤ M)
    (hk : ∀ x : Fin d → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    (1 + ∑ i : Fin d, ((m i).natAbs : ℝ)) ^ k * ‖cubeFourierCoeff d f m‖ ≤
      (2 * (d : ℝ) + 2) ^ k * M := by
  by_cases hm : ∀ i : Fin d, m i = 0
  · have hsum0 : ∑ i : Fin d, ((m i).natAbs : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hm i]
    rw [hsum0, add_zero, one_pow, one_mul]
    have h1 : (1 : ℝ) ≤ (2 * (d : ℝ) + 2) ^ k :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    calc ‖cubeFourierCoeff d f m‖ ≤ M := norm_cubeFourierCoeff_le m hM h0
      _ = 1 * M := (one_mul M).symm
      _ ≤ (2 * (d : ℝ) + 2) ^ k * M := by gcongr
  · push Not at hm
    obtain ⟨i₁, hi₁⟩ := hm
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => (m i).natAbs) hne
    have hmi₀_ge1 : (1 : ℝ) ≤ ((m i₀).natAbs : ℝ) := by
      have h1 : 1 ≤ (m i₁).natAbs := Int.natAbs_pos.mpr hi₁
      have h2 : (m i₁).natAbs ≤ (m i₀).natAbs := hi₀ i₁ (Finset.mem_univ i₁)
      exact_mod_cast h1.trans h2
    have hsum_le : 1 + ∑ i : Fin d, ((m i).natAbs : ℝ) ≤ (2 * (d : ℝ) + 2) * ((m i₀).natAbs : ℝ) := by
      have hle : ∑ i : Fin d, ((m i).natAbs : ℝ) ≤ (d : ℝ) * ((m i₀).natAbs : ℝ) := by
        calc ∑ i : Fin d, ((m i).natAbs : ℝ)
            ≤ ∑ _i : Fin d, ((m i₀).natAbs : ℝ) :=
              Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hi₀ i (Finset.mem_univ i))
          _ = (d : ℝ) * ((m i₀).natAbs : ℝ) := by simp
      nlinarith
    have hpow := norm_cubeFourierCoeff_pow_le hf hsupp m i₀ k hM hk
    calc (1 + ∑ i : Fin d, ((m i).natAbs : ℝ)) ^ k * ‖cubeFourierCoeff d f m‖
        ≤ ((2 * (d : ℝ) + 2) * ((m i₀).natAbs : ℝ)) ^ k * ‖cubeFourierCoeff d f m‖ := by
          gcongr
      _ = (2 * (d : ℝ) + 2) ^ k * (((m i₀).natAbs : ℝ) ^ k * ‖cubeFourierCoeff d f m‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ (2 * (d : ℝ) + 2) ^ k * M := by gcongr

lemma summable_cubeFourierCoeff : ∀ {d : ℕ} {f : (Fin d → ℝ) → ℂ},
    ContDiff ℝ (⊤ : ℕ∞) f →
    (∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0) →
    Summable (fun m : Fin d → ℤ => ‖cubeFourierCoeff d f m‖)
  | 0, _, _, _ => summable_of_finite_support (Set.toFinite _)
  | d + 1, f, hf, hsupp => by
    have hK : IsCompact (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    let p : ℕ := 2 * (2 ^ d)
    obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    obtain ⟨Mp, hMp⟩ := hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
    let M : ℝ := max (max M0 Mp) 0
    have hM : 0 ≤ M := le_max_right _ _
    have h0 : ∀ x : Fin (d + 1) → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) → ‖f x‖ ≤ M :=
      fun x hx => (hM0 x (fun j _ => hx j)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hp : ∀ x : Fin (d + 1) → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) →
        ‖iteratedFDeriv ℝ p f x‖ ≤ M :=
      fun x hx => (hMp x (fun j _ => hx j)).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [← (vecZEquiv d).symm.summable_iff]
    refine (summable_inv_sq_succ.mul_left
        ((2 : ℝ) ^ p * (2 * ((d + 1 : ℕ) : ℝ) + 2) ^ p * M)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    let m := (vecZEquiv d).symm n
    have hnat := vecZEquiv_add_one_le d m
    have hveq : vecZEquiv d m = n := (vecZEquiv d).apply_symm_apply n
    rw [hveq] at hnat
    have hreal : ((n : ℝ) + 1) ^ 2 ≤
        (2 * (1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ))) ^ p := by
      have h1 : ((n : ℝ) + 1) ≤ (2 * (∑ i : Fin (d + 1), ((m i).natAbs : ℝ)) + 2) ^ (2 ^ d) := by
        exact_mod_cast hnat
      have h2 : (2 * (∑ i : Fin (d + 1), ((m i).natAbs : ℝ)) + 2) =
          2 * (1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ)) := by ring
      rw [h2] at h1
      calc ((n : ℝ) + 1) ^ 2
          ≤ ((2 * (1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ))) ^ (2 ^ d)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (2 * (1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ))) ^ p := by
            rw [← pow_mul, show 2 ^ d * 2 = p by simp only [p]; ring]
    have hrap := norm_cubeFourierCoeff_rapid hf hsupp m p hM h0 hp
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [mul_comm _ ((((n : ℝ) + 1) ^ 2)⁻¹), ← div_eq_inv_mul, le_div_iff₀ hpos]
    calc ‖cubeFourierCoeff (d + 1) f m‖ * ((n : ℝ) + 1) ^ 2
        ≤ ‖cubeFourierCoeff (d + 1) f m‖ *
            (2 * (1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ))) ^ p := by gcongr
      _ = (2 : ℝ) ^ p * ((1 + ∑ i : Fin (d + 1), ((m i).natAbs : ℝ)) ^ p *
            ‖cubeFourierCoeff (d + 1) f m‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ p * ((2 * ((d + 1 : ℕ) : ℝ) + 2) ^ p * M) := by gcongr
      _ = (2 : ℝ) ^ p * (2 * ((d + 1 : ℕ) : ℝ) + 2) ^ p * M := by ring

/-- Multivariate Fourier inversion on (-1, 1)^d for smooth functions supported in (-7/8, 7/8)^d. -/
lemma hasSum_cubeFourier : ∀ {d : ℕ} {f : (Fin d → ℝ) → ℂ},
    ContDiff ℝ (⊤ : ℕ∞) f →
    (∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → f x = 0) →
    ∀ x : Fin d → ℝ, (∀ j, |x j| < 1) →
    HasSum (fun m : Fin d → ℤ =>
      cubeFourierCoeff d f m * Complex.exp (((Real.pi * ∑ i : Fin d, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I))
      (f x)
  | 0, f, _, _, x, _ => by
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hx]
    have h := hasSum_fintype (fun m : Fin 0 → ℤ =>
      cubeFourierCoeff 0 f m * Complex.exp (((Real.pi * ∑ i : Fin 0, (m i : ℝ) * Fin.elim0 i : ℝ) : ℂ) * Complex.I))
    simpa [cubeFourierCoeff, cubeIntegral] using h
  | d + 1, f, hf, hsupp, x, hx => by
    have hsum_norm : Summable (fun m : Fin (d + 1) → ℤ =>
        ‖cubeFourierCoeff (d + 1) f m *
          Complex.exp (((Real.pi * ∑ i : Fin (d + 1), (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I)‖) := by
      refine (summable_cubeFourierCoeff hf hsupp).congr fun m => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_all : Summable (fun m : Fin (d + 1) → ℤ =>
        cubeFourierCoeff (d + 1) f m *
          Complex.exp (((Real.pi * ∑ i : Fin (d + 1), (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) :=
      hsum_norm.of_norm
    -- Split m : Fin (d + 1) -> Z as (m 0, m ∘ Fin.succ)
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    rw [← e.hasSum_iff]
    have hsum_prod : Summable (fun p : ℤ × (Fin d → ℤ) =>
        cubeFourierCoeff (d + 1) f (e p) *
          Complex.exp (((Real.pi * ∑ i : Fin (d + 1), ((e p) i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) :=
      e.summable_iff.mpr hsum_all
    -- For each m' : Fin d -> Z, the 1D sum over m0 converges to cubeFourierCoeff d (f(x 0, ·)) m' * exp(...)
    have h1d : ∀ m' : Fin d → ℤ,
        HasSum (fun m0 : ℤ =>
          cubeFourierCoeff (d + 1) f (e (m0, m')) *
            Complex.exp (((Real.pi * ∑ i : Fin (d + 1), ((e (m0, m')) i : ℝ) * x i : ℝ) : ℂ) * Complex.I))
          (cubeFourierCoeff d (fun y => f (Fin.cons (x 0) y)) m' *
            Complex.exp (((Real.pi * ∑ j : Fin d, (m' j : ℝ) * x j.succ : ℝ) : ℂ) * Complex.I)) := by
      intro m'
      let F : ℝ → ℂ := fun t => cubeFourierCoeff d (fun y => f (Fin.cons t y)) m'
      have hcons_cont : Continuous (fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) :=
        continuous_fin_cons d
      have hexp_cont : Continuous (fun p : ℝ × (Fin d → ℝ) =>
          Complex.exp (-(((Real.pi * ∑ j : Fin d, (m' j : ℝ) * p.2 j : ℝ) : ℂ) * Complex.I))) := by
        refine Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp ?_).mul continuous_const).neg)
        exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp continuous_snd))
      have hF_cont : Continuous F :=
        continuous_cubeIntegral (hexp_cont.mul (hf.continuous.comp hcons_cont))
      have hF_zero : ∀ t : ℝ, (7 / 8 : ℝ) < |t| → F t = 0 := by
        intro t ht
        have hz : ∀ y : Fin d → ℝ, f (Fin.cons t y) = 0 :=
          fun y => hsupp (Fin.cons t y) ⟨0, by simpa using ht⟩
        have h0 : cubeIntegral d (fun _ => (0 : ℂ)) = 0 := by
          have := cubeIntegral_const_mul (0 : ℂ) (f := fun _ : Fin d → ℝ => (0 : ℂ)) continuous_const
          simpa using this
        simp only [F, cubeFourierCoeff, hz, mul_zero, h0]
      have hT : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
      have hF_per : F (-1) = F ((-1 : ℝ) + 2) := by
        rw [hF_zero (-1) (by norm_num), hF_zero ((-1 : ℝ) + 2) (by norm_num)]
      let F_circ : C(AddCircle (2 : ℝ), ℂ) :=
        ⟨AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) F, AddCircle.liftIoc_continuous hF_per hF_cont.continuousOn⟩
      have hcoeff_eq : ∀ m0 : ℤ, fourierCoeff F_circ m0 = cubeFourierCoeff (d + 1) f (e (m0, m')) := by
        intro m0
        have hsucc := cubeFourierCoeff_succ hf.continuous (e (m0, m'))
        have he0 : (e (m0, m')) 0 = m0 := rfl
        have hes : (fun j : Fin d => (e (m0, m')) j.succ) = m' := by ext j; rfl
        rw [he0, hes] at hsucc
        rw [hsucc, fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ (-1)]
        have h12 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
        have hadd : (-1 : ℝ) + 2 = 1 := by norm_num
        simp only [smul_eq_mul, fourier_coe_apply, h12, hadd, F_circ, ContinuousMap.coe_mk]
        congr 1
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht' : t ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := by simpa [hadd] using ht
        rw [AddCircle.liftIoc_coe_apply ht']
      have hsum_1d : Summable (fourierCoeff F_circ) := by
        have h2 : Summable (fun m0 : ℤ => ‖cubeFourierCoeff (d + 1) f (e (m0, m'))‖) := by
          have hn := (e.summable_iff.mpr hsum_norm).comp_injective
            (show Function.Injective (fun m0 : ℤ => (m0, m')) from fun _ _ h => (Prod.mk.inj h).1)
          refine hn.congr fun m0 => ?_
          change ‖cubeFourierCoeff (d + 1) f (e (m0, m')) *
              Complex.exp (((Real.pi * ∑ i : Fin (d + 1), ((e (m0, m')) i : ℝ) * x i : ℝ) : ℂ) * Complex.I)‖ = _
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (h2.congr fun m0 => by rw [hcoeff_eq m0]).of_norm
      have hpt := has_pointwise_sum_fourier_series_of_summable (f := F_circ) hsum_1d (x 0 : AddCircle (2 : ℝ))
      have hFx0 : F_circ (x 0 : AddCircle (2 : ℝ)) = F (x 0) := by
        simp only [F_circ, ContinuousMap.coe_mk]
        have hx0_mem : x 0 ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := by
          have := abs_lt.mp (hx 0)
          constructor <;> linarith
        exact AddCircle.liftIoc_coe_apply hx0_mem
      rw [hFx0] at hpt
      have hmul := hpt.mul_right (Complex.exp (((Real.pi * ∑ j : Fin d, (m' j : ℝ) * x j.succ : ℝ) : ℂ) * Complex.I))
      refine hmul.congr_fun fun m0 => ?_
      rw [hcoeff_eq m0, smul_eq_mul, fourier_pos_period_two, mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      push_cast; ring
    -- Apply IH on d for y ↦ f (Fin.cons (x 0) y) at (x ∘ Fin.succ)
    have hfx0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => f (Fin.cons (x 0) y)) :=
      hf.comp (contDiff_fin_cons d (x 0))
    have hfx0_supp : ∀ y : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |y j|) → f (Fin.cons (x 0) y) = 0 :=
      fun y ⟨j, hj⟩ => hsupp (Fin.cons (x 0) y) ⟨j.succ, by simpa using hj⟩
    have hih := hasSum_cubeFourier hfx0_cd hfx0_supp (fun j => x j.succ) (fun j => hx j.succ)
    have hcons_x : Fin.cons (x 0) (fun j => x j.succ) = x := Fin.cons_self_tail x
    rw [hcons_x] at hih
    -- Combine inner and outer sums via Equiv.prodComm + tsum_prod'
    dsimp only [Function.comp_def]
    rw [hsum_prod.hasSum_iff]
    let gprod : ℤ × (Fin d → ℤ) → ℂ := fun p =>
      cubeFourierCoeff (d + 1) f (e p) *
        Complex.exp (((Real.pi * ∑ i : Fin (d + 1), ((e p) i : ℝ) * x i : ℝ) : ℂ) * Complex.I)
    change ∑' p, gprod p = f x
    let gswap : (Fin d → ℤ) × ℤ → ℂ := fun q => gprod (q.2, q.1)
    have hsum_swap : Summable gswap :=
      (Equiv.prodComm (Fin d → ℤ) ℤ).summable_iff.mpr hsum_prod
    have htsum_eq : (∑' p : ℤ × (Fin d → ℤ), gprod p) = ∑' q, gswap q :=
      ((Equiv.prodComm (Fin d → ℤ) ℤ).tsum_eq gprod).symm
    rw [htsum_eq, hsum_swap.tsum_prod'
      (fun m' => hsum_swap.comp_injective
        (show Function.Injective (fun m0 : ℤ => (m', m0)) from fun _ _ h => (Prod.mk.inj h).2))]
    simp_rw [show ∀ m' : Fin d → ℤ, (∑' m0 : ℤ, gswap (m', m0)) =
        cubeFourierCoeff d (fun y => f (Fin.cons (x 0) y)) m' *
          Complex.exp (((Real.pi * ∑ j : Fin d, (m' j : ℝ) * x j.succ : ℝ) : ℂ) * Complex.I)
      from fun m' => (h1d m').tsum_eq]
    exact hih.tsum_eq

/-- Real-valued multivariate Fourier inversion on (-1, 1)^d. -/
lemma hasSum_cubeFourier_real {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |x j|) → g x = 0)
    (x : Fin d → ℝ) (hx : ∀ j, |x j| < 1) :
    HasSum (fun m : Fin d → ℤ =>
      (cubeFourierCoeff d (fun y => (g y : ℂ)) m).re *
        Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * x i) +
      (-(cubeFourierCoeff d (fun y => (g y : ℂ)) m).im) *
        Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * x i)) (g x) := by
  have hgC : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => (g y : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hg
  have hsuppC : ∀ y : Fin d → ℝ, (∃ j, (7 / 8 : ℝ) < |y j|) → (g y : ℂ) = 0 :=
    fun y hy => by simp [hsupp y hy]
  have hC := hasSum_cubeFourier hgC hsuppC x hx
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun m => ?_
  rw [Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Stage 3B: Trig derivative bounds, smooth periodic partition of unity, and Schwartz retraction -/

lemma norm_compContinuousLinearMap_const_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) F) (L : G →L[ℝ] E) :
    ‖M.compContinuousLinearMap (fun _ => L)‖ ≤ ‖M‖ * ‖L‖ ^ r := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  calc ‖M (fun i => L (v i))‖
      ≤ ‖M‖ * ∏ i : Fin r, ‖L (v i)‖ := M.le_opNorm _
    _ ≤ ‖M‖ * ∏ i : Fin r, (‖L‖ * ‖v i‖) := by
        gcongr; exact L.le_opNorm _
    _ = ‖M‖ * ‖L‖ ^ r * ∏ i : Fin r, ‖v i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

lemma norm_iteratedFDeriv_comp_clm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : G →L[ℝ] E) (r : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ r (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ r f (L x)‖ * ‖L‖ ^ r := by
  rw [L.iteratedFDeriv_comp_right hf x (WithTop.coe_le_coe.mpr le_top)]
  exact norm_compContinuousLinearMap_const_le _ L

lemma norm_iteratedFDeriv_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ r (fun y => (g y : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ r g x‖ := by
  change ‖iteratedFDeriv ℝ r (Complex.ofRealCLM ∘ g) x‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  calc ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r g x)‖
      ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ r g x‖ :=
        Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ r g x‖ := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by simp
    _ = ‖iteratedFDeriv ℝ r g x‖ := one_mul _

lemma norm_iteratedDeriv_cos_sin_le (r : ℕ) :
    (∀ t : ℝ, ‖iteratedDeriv r Real.cos t‖ ≤ 1) ∧
    (∀ t : ℝ, ‖iteratedDeriv r Real.sin t‖ ≤ 1) := by
  induction r with
  | zero =>
    constructor <;> intro t
    · simpa [iteratedDeriv_zero] using Real.abs_cos_le_one t
    · simpa [iteratedDeriv_zero] using Real.abs_sin_le_one t
  | succ r ih =>
    constructor <;> intro t
    · rw [iteratedDeriv_succ']
      have hderiv : deriv Real.cos = -Real.sin := by ext x; exact Real.deriv_cos
      rw [hderiv, iteratedDeriv_neg, norm_neg]
      exact ih.2 t
    · rw [iteratedDeriv_succ']
      rw [Real.deriv_sin]
      exact ih.1 t

/-- Real trigonometric basis function cos/sin(pi * <m, x>) on Fin d -> R. -/
def trigBasis (d : ℕ) (m : Fin d → ℤ) (b : Bool) (x : Fin d → ℝ) : ℝ :=
  if b then Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * x i)
  else Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * x i)

def trigLinearMap (d : ℕ) (m : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Real.pi * ∑ i : Fin d, (m i : ℝ) * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

lemma opNorm_trigLinearMap_le (d : ℕ) (m : Fin d → ℤ) :
    ‖trigLinearMap d m‖ ≤ Real.pi * ∑ i : Fin d, ((m i).natAbs : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change |Real.pi * ∑ i : Fin d, (m i : ℝ) * x i| ≤ _
  rw [abs_mul, abs_of_pos Real.pi_pos]
  calc Real.pi * |∑ i : Fin d, (m i : ℝ) * x i|
      ≤ Real.pi * ∑ i : Fin d, |(m i : ℝ) * x i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.pi * ∑ i : Fin d, ((m i).natAbs : ℝ) * ‖x‖ := by
        gcongr with i
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        gcongr
        exact norm_le_pi_norm x i
    _ = Real.pi * (∑ i : Fin d, ((m i).natAbs : ℝ)) * ‖x‖ := by
        rw [← Finset.sum_mul, mul_assoc]

lemma contDiff_trigBasis (d : ℕ) (m : Fin d → ℤ) (b : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (trigBasis d m b) := by
  cases b
  · exact (Real.contDiff_cos.of_le le_top).comp (trigLinearMap d m).contDiff
  · exact (Real.contDiff_sin.of_le le_top).comp (trigLinearMap d m).contDiff

lemma norm_iteratedFDeriv_trigBasis_le (d : ℕ) (m : Fin d → ℤ) (b : Bool) (r : ℕ)
    (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (trigBasis d m b) x‖ ≤
      (Real.pi * ∑ i : Fin d, ((m i).natAbs : ℝ)) ^ r := by
  cases b
  · have heq : trigBasis d m false = Real.cos ∘ (trigLinearMap d m) := rfl
    rw [heq]
    calc ‖iteratedFDeriv ℝ r (Real.cos ∘ trigLinearMap d m) x‖
        ≤ ‖iteratedFDeriv ℝ r Real.cos (trigLinearMap d m x)‖ * ‖trigLinearMap d m‖ ^ r :=
          norm_iteratedFDeriv_comp_clm_le (Real.contDiff_cos.of_le le_top) (trigLinearMap d m) r x
      _ ≤ 1 * (Real.pi * ∑ i : Fin d, ((m i).natAbs : ℝ)) ^ r := by
          gcongr
          · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact (norm_iteratedDeriv_cos_sin_le r).1 _
          · exact opNorm_trigLinearMap_le d m
      _ = _ := one_mul _
  · have heq : trigBasis d m true = Real.sin ∘ (trigLinearMap d m) := rfl
    rw [heq]
    calc ‖iteratedFDeriv ℝ r (Real.sin ∘ trigLinearMap d m) x‖
        ≤ ‖iteratedFDeriv ℝ r Real.sin (trigLinearMap d m x)‖ * ‖trigLinearMap d m‖ ^ r :=
          norm_iteratedFDeriv_comp_clm_le (Real.contDiff_sin.of_le le_top) (trigLinearMap d m) r x
      _ ≤ 1 * (Real.pi * ∑ i : Fin d, ((m i).natAbs : ℝ)) ^ r := by
          gcongr
          · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact (norm_iteratedDeriv_cos_sin_le r).2 _
          · exact opNorm_trigLinearMap_le d m
      _ = _ := one_mul _

/-- 1D smooth bump supported in (-3/4, 3/4) and equal to 1 on [-1/2, 1/2]. -/
def bumpBase1 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- 1D smooth cutoff supported in (-7/8, 7/8) and equal to 1 on [-3/4, 3/4]. -/
def chi1 : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Periodic sum of translates of bumpBase1. -/
def sumBump1 (x : ℝ) : ℝ := ∑' n : ℤ, bumpBase1 (x - (n : ℝ))

lemma bumpBase1_zero_of_ge (t : ℝ) (ht : (3 / 4 : ℝ) ≤ |t|) : bumpBase1 t = 0 := by
  refine bumpBase1.zero_of_le_dist ?_
  simpa [Real.dist_eq, bumpBase1] using ht

lemma sumBump1_eq_finset (x₀ : ℝ) :
    let k : ℤ := ⌊x₀⌋
    let S : Finset ℤ := {k - 1, k, k + 1, k + 2}
    ∀ y ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 5 / 4),
      sumBump1 y = ∑ n ∈ S, bumpBase1 (y - (n : ℝ)) := by
  intro k S y hy
  refine tsum_eq_sum fun n hn => ?_
  apply bumpBase1_zero_of_ge
  have hnot : n ≠ k - 1 ∧ n ≠ k ∧ n ≠ k + 1 ∧ n ≠ k + 2 := by
    simpa [S] using hn
  have hcase : n ≤ k - 2 ∨ k + 3 ≤ n := by omega
  rcases hcase with hle | hge
  · have hleR : (n : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.1]
  · have hgeR : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hge
    rw [abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.2]

lemma contDiff_sumBump1 : ContDiff ℝ (⊤ : ℕ∞) sumBump1 := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let k : ℤ := ⌊x₀⌋
  let S : Finset ℤ := {k - 1, k, k + 1, k + 2}
  have hx₀ : x₀ ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 5 / 4) := by
    have h1 : (k : ℝ) ≤ x₀ := Int.floor_le x₀
    have h2 : x₀ < (k : ℝ) + 1 := Int.lt_floor_add_one x₀
    constructor <;> linarith
  have hev : sumBump1 =ᶠ[𝓝 x₀] fun y => ∑ n ∈ S, bumpBase1 (y - (n : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with y hy
    exact sumBump1_eq_finset x₀ y hy
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∑ n ∈ S, bumpBase1 (y - (n : ℝ))) x₀ := by
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ n ∈ S, bumpBase1 (y - (n : ℝ))) :=
      ContDiff.sum fun n _ => (bumpBase1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
    exact hsum.contDiffAt
  exact hcd.congr_of_eventuallyEq hev

lemma sumBump1_ge_one (x : ℝ) : 1 ≤ sumBump1 x := by
  let k : ℤ := ⌊x⌋
  let S : Finset ℤ := {k - 1, k, k + 1, k + 2}
  have hx : x ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 5 / 4) := by
    have h1 : (k : ℝ) ≤ x := Int.floor_le x
    have h2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    constructor <;> linarith
  rw [sumBump1_eq_finset x x hx]
  by_cases hmid : x ≤ (k : ℝ) + 1 / 2
  · have hmem : k ∈ S := by simp [S]
    have h1 : bumpBase1 (x - (k : ℝ)) = 1 := by
      refine bumpBase1.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have : (k : ℝ) ≤ x := Int.floor_le x
      rw [abs_of_nonneg (by linarith)]
      change x - (k : ℝ) ≤ 1 / 2
      linarith
    calc (1 : ℝ) = bumpBase1 (x - (k : ℝ)) := h1.symm
      _ ≤ ∑ n ∈ S, bumpBase1 (x - (n : ℝ)) :=
          Finset.single_le_sum (f := fun n : ℤ => bumpBase1 (x - (n : ℝ)))
            (fun _ _ => bumpBase1.nonneg) hmem
  · have hmem : k + 1 ∈ S := by simp [S]
    have h1 : bumpBase1 (x - ((k + 1 : ℤ) : ℝ)) = 1 := by
      refine bumpBase1.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
      push_cast
      rw [abs_of_nonpos (by linarith)]
      change -(x - ((k : ℝ) + 1)) ≤ 1 / 2
      linarith
    calc (1 : ℝ) = bumpBase1 (x - ((k + 1 : ℤ) : ℝ)) := h1.symm
      _ ≤ ∑ n ∈ S, bumpBase1 (x - (n : ℝ)) :=
          Finset.single_le_sum (f := fun n : ℤ => bumpBase1 (x - (n : ℝ)))
            (fun _ _ => bumpBase1.nonneg) hmem

lemma sumBump1_sub_int (x : ℝ) (m : ℤ) : sumBump1 (x - (m : ℝ)) = sumBump1 x := by
  unfold sumBump1
  let e : ℤ ≃ ℤ := Equiv.addRight m
  rw [← e.tsum_eq (fun n : ℤ => bumpBase1 (x - (n : ℝ)))]
  refine tsum_congr fun n => ?_
  change bumpBase1 (x - (m : ℝ) - (n : ℝ)) = bumpBase1 (x - ((n + m : ℤ) : ℝ))
  congr 1
  push_cast
  ring

/-- 1D smooth periodic partition of unity function. -/
def eta1 (x : ℝ) : ℝ := bumpBase1 x / sumBump1 x

lemma contDiff_eta1 : ContDiff ℝ (⊤ : ℕ∞) eta1 :=
  (bumpBase1.contDiff (n := (⊤ : ℕ∞))).div contDiff_sumBump1 fun x => by
    linarith [sumBump1_ge_one x]

lemma eta1_zero_of_ge (x : ℝ) (hx : (3 / 4 : ℝ) ≤ |x|) : eta1 x = 0 := by
  simp [eta1, bumpBase1_zero_of_ge x hx]

lemma eta1_sum_finset (x : ℝ) :
    let k : ℤ := ⌊x⌋
    let S : Finset ℤ := {k - 1, k, k + 1, k + 2}
    (∀ n : ℤ, n ∉ S → eta1 (x - (n : ℝ)) = 0) ∧
    (∑ n ∈ S, eta1 (x - (n : ℝ)) = 1) := by
  intro k S
  have hx : x ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 5 / 4) := by
    have h1 : (k : ℝ) ≤ x := Int.floor_le x
    have h2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    constructor <;> linarith
  constructor
  · intro n hn
    apply eta1_zero_of_ge
    have hnot : n ≠ k - 1 ∧ n ≠ k ∧ n ≠ k + 1 ∧ n ≠ k + 2 := by simpa [S] using hn
    have hcase : n ≤ k - 2 ∨ k + 3 ≤ n := by omega
    rcases hcase with hle | hge
    · have hleR : (n : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    · have hgeR : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  · simp_rw [eta1, sumBump1_sub_int]
    rw [← Finset.sum_div, ← sumBump1_eq_finset x x hx]
    exact div_self (by linarith [sumBump1_ge_one x])

/-- d-dimensional smooth periodic partition of unity and cutoff. -/
def etaCube (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ i : Fin d, eta1 (x i)

def chiCube (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ i : Fin d, chi1 (x i)

lemma contDiff_finset_prod_real {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)))
  | insert a s ha ih =>
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul h2

lemma contDiff_etaCube (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (etaCube d) :=
  contDiff_finset_prod_real fun i _ => contDiff_eta1.comp (contDiff_apply ℝ ℝ i)

lemma contDiff_chiCube (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chiCube d) :=
  contDiff_finset_prod_real fun i _ =>
    (chi1.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_apply ℝ ℝ i)

lemma etaCube_zero_of_ge (d : ℕ) (x : Fin d → ℝ) (h : ∃ i : Fin d, (3 / 4 : ℝ) ≤ |x i|) :
    etaCube d x = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (eta1_zero_of_ge (x i) hi)

lemma chiCube_zero_of_ge (d : ℕ) (x : Fin d → ℝ) (h : ∃ i : Fin d, (7 / 8 : ℝ) ≤ |x i|) :
    chiCube d x = 0 := by
  obtain ⟨i, hi⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine chi1.zero_of_le_dist ?_
  simpa [Real.dist_eq, chi1] using hi

lemma chiCube_one_of_le (d : ℕ) (x : Fin d → ℝ) (h : ∀ i : Fin d, |x i| ≤ 3 / 4) :
    chiCube d x = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  refine chi1.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h i

lemma chiCube_mul_etaCube (d : ℕ) (x : Fin d → ℝ) :
    chiCube d x * etaCube d x = etaCube d x := by
  by_cases h : ∀ i : Fin d, |x i| ≤ 3 / 4
  · rw [chiCube_one_of_le d x h, one_mul]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [etaCube_zero_of_ge d x ⟨i, hi.le⟩, mul_zero]

lemma tsum_etaCube_eq_one (d : ℕ) (x : Fin d → ℝ) :
    ∑' n : Fin d → ℤ, etaCube d (fun i => x i - (n i : ℝ)) = 1 := by
  let S : Fin d → Finset ℤ := fun i => {⌊x i⌋ - 1, ⌊x i⌋, ⌊x i⌋ + 1, ⌊x i⌋ + 2}
  let T : Finset (Fin d → ℤ) := Fintype.piFinset S
  rw [tsum_eq_sum (s := T)]
  · simp only [etaCube, T]
    rw [← Finset.prod_univ_sum S (fun i n => eta1 (x i - (n : ℝ)))]
    refine Finset.prod_eq_one fun i _ => (eta1_sum_finset (x i)).2
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((eta1_sum_finset (x i)).1 (n i) hi)

/-- Case d = 0 for Schwartz space: evaluations determine weak convergence on S'(Point 0). -/
lemma evaluationsDetermineConvergence_schwartz_zero :
    OMA.S_mo_202581.evaluationsDetermineConvergence
      (𝓢(OMA.S_mo_202581.Point 0, ℝ)) (OMA.S_mo_202581.RealTemperedDistribution 0)
      (fun φ u => u φ) := by
  let Jlm0 : 𝓢(OMA.S_mo_202581.Point 0, ℝ) →ₗ[ℝ] RapidSeq :=
    { toFun := fun φ => (φ 0) • RapidSeq.basisVec 0
      map_add' := fun φ ψ => by simp [add_smul]
      map_smul' := fun c φ => by simp [mul_smul] }
  have hJ0_cont : Continuous Jlm0 := by
    refine WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℝ (OMA.S_mo_202581.Point 0) ℝ)
      RapidSeq.withSeminorms_rapid Jlm0 fun k => ?_
    refine ⟨{(0, 0)}, 1, fun φ => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.smul_apply, one_smul,
      SchwartzMap.schwartzSeminormFamily_apply, RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply]
    refine RapidSeq.snVal_le_of_forall fun j => ?_
    change ((j : ℝ) + 1) ^ k * |(φ 0) * (RapidSeq.basisVec 0).val j| ≤
      SchwartzMap.seminorm ℝ 0 0 φ
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow, one_mul, RapidSeq.basisVec, ↓reduceIte, mul_one]
      simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ φ 0
    | succ j =>
      simp only [RapidSeq.basisVec, Nat.succ_ne_zero, ↓reduceIte, mul_zero, abs_zero, mul_zero]
      exact apply_nonneg _ _
  let J : 𝓢(OMA.S_mo_202581.Point 0, ℝ) →L[ℝ] RapidSeq := ⟨Jlm0, hJ0_cont⟩
  let mk0 : ℝ → 𝓢(OMA.S_mo_202581.Point 0, ℝ) := fun c =>
    ⟨fun _ => c, contDiff_const, fun k n => by
      refine ⟨|c|, fun x => ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        cases k with
        | zero => simp
        | succ k => simp
      | succ n =>
        simp [iteratedFDeriv_succ_const, abs_nonneg]⟩
  let Rlm0 : RapidSeq →ₗ[ℝ] 𝓢(OMA.S_mo_202581.Point 0, ℝ) :=
    { toFun := fun a => mk0 (a.val 0)
      map_add' := fun a b => by ext x; change a.val 0 + b.val 0 = a.val 0 + b.val 0; rfl
      map_smul' := fun c a => by ext x; change c * a.val 0 = c * a.val 0; rfl }
  have hR0_cont : Continuous Rlm0 := by
    refine WithSeminorms.continuous_of_isBounded
      RapidSeq.withSeminorms_rapid
      (schwartz_withSeminorms ℝ (OMA.S_mo_202581.Point 0) ℝ) Rlm0 fun ⟨k, n⟩ => ?_
    refine ⟨{0}, 1, fun a => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.smul_apply, one_smul,
      SchwartzMap.schwartzSeminormFamily_apply, RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply]
    refine SchwartzMap.seminorm_le_bound ℝ k n (Rlm0 a) (RapidSeq.snVal_nonneg 0 a) fun x => ?_
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖(0 : OMA.S_mo_202581.Point 0)‖ ^ k * ‖a.val 0‖ ≤ RapidSeq.snVal 0 a
      rw [Real.norm_eq_abs]
      have h0 := RapidSeq.term_le_snVal 0 a 0
      simp only [pow_zero, one_mul] at h0
      cases k with
      | zero => simpa using h0
      | succ k => simp [RapidSeq.snVal_nonneg]
    | succ n =>
      change ‖(0 : OMA.S_mo_202581.Point 0)‖ ^ k *
        ‖iteratedFDeriv ℝ (n + 1) (fun _ : OMA.S_mo_202581.Point 0 => a.val 0) 0‖ ≤ _
      simp [iteratedFDeriv_succ_const, RapidSeq.snVal_nonneg]
  let R : RapidSeq →L[ℝ] 𝓢(OMA.S_mo_202581.Point 0, ℝ) := ⟨Rlm0, hR0_cont⟩
  have hretract : ∀ φ : 𝓢(OMA.S_mo_202581.Point 0, ℝ), R (J φ) = φ := by
    intro φ
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    change (φ 0 * (RapidSeq.basisVec 0).val 0) = φ 0
    simp [RapidSeq.basisVec]
  let Rstar : OMA.S_mo_202581.RealTemperedDistribution 0 → RapidDual :=
    fun u => (R.precomp ℝ) u
  let Jstar : RapidDual → OMA.S_mo_202581.RealTemperedDistribution 0 :=
    fun v => (J.precomp ℝ) v
  refine evaluationsDetermineConvergence_of_retract
    (Test₁ := 𝓢(OMA.S_mo_202581.Point 0, ℝ))
    (Dual₁ := OMA.S_mo_202581.RealTemperedDistribution 0)
    (Test₂ := RapidSeq) (Dual₂ := RapidDual)
    (eval₁ := fun φ u => u φ) (eval₂ := fun a v => v a)
    evaluationsDetermineConvergence_rapidDual
    (fun φ => continuous_eval_const φ) (fun a => continuous_eval_const a)
    Rstar Jstar (R.precomp ℝ).continuous (J.precomp ℝ).continuous
    (fun u => by ext φ; exact congrArg u (hretract φ))
    (fun a => ⟨R a, fun _ => rfl⟩)

/-- Helper: uniform bound on iterated derivatives of etaCube and chiCube. -/
lemma exists_bound_iteratedFDeriv_etaCube (d r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ r (etaCube d) x‖ ≤ C := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_etaCube d).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1
  · exact (hM x (fun i _ => hx i)).trans (le_max_left _ _)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hgt : (3 / 4 : ℝ) < |x i| := by
      rw [Set.mem_Icc] at hi; push Not at hi
      by_cases h1 : -1 ≤ x i
      · have h2 := hi h1; rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hopen : IsOpen { y : Fin d → ℝ | (3 / 4 : ℝ) < |y i| } :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
    have hev : etaCube d =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact etaCube_zero_of_ge d y ⟨i, hy.le⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds, iteratedFDeriv_zero_fun,
      Pi.zero_apply, norm_zero]
    exact le_max_right _ _

lemma exists_bound_iteratedFDeriv_chiCube (d r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖iteratedFDeriv ℝ r (chiCube d) x‖ ≤ C := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_chiCube d).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1
  · exact (hM x (fun i _ => hx i)).trans (le_max_left _ _)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hgt : (7 / 8 : ℝ) < |x i| := by
      rw [Set.mem_Icc] at hi; push Not at hi
      by_cases h1 : -1 ≤ x i
      · have h2 := hi h1; rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hopen : IsOpen { y : Fin d → ℝ | (7 / 8 : ℝ) < |y i| } :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
    have hev : chiCube d =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact chiCube_zero_of_ge d y ⟨i, hy.le⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds, iteratedFDeriv_zero_fun,
      Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- Coordinate norm comparisons for Point (d' + 1). -/
lemma point_coord_le_norm (d' : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)) (i : Fin (d' + 1)) :
    |EuclideanSpace.equiv (Fin (d' + 1)) ℝ x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma point_symm_norm_le (d' : ℕ) (y : Fin (d' + 1) → ℝ) :
    ‖(EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm y‖ ≤ ((d' + 1 : ℕ) : ℝ) * ‖y‖ := by
  have hsq : ‖(EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm y‖ ^ 2 ≤
      (((d' + 1 : ℕ) : ℝ) * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin (d' + 1), ‖((EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm y).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin (d' + 1), ‖y‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = ((d' + 1 : ℕ) : ℝ) * ‖y‖ ^ 2 := by simp [Fintype.card_fin]
      _ ≤ (((d' + 1 : ℕ) : ℝ) * ‖y‖) ^ 2 := by
          rw [mul_pow]
          have hd1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d'
          have hdsq : ((d' + 1 : ℕ) : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hdsq (sq_nonneg ‖y‖)
  exact le_of_sq_le_sq hsq (by positivity)

/-- Shifted localized piece of a Schwartz function on [-1, 1]^(d'+1). -/
def schwartzGShift (d' : ℕ) (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ))
    (n : Fin (d' + 1) → ℤ) (x : Fin (d' + 1) → ℝ) : ℝ :=
  etaCube (d' + 1) x * φ ((EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm (fun i => x i + (n i : ℝ)))

def schwartzJFun (d' : ℕ) (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ)) (j : ℕ) : ℝ :=
  let p := (shiftModeEquiv d').symm j
  let c := cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' φ p.1 x : ℂ)) p.2.1
  if p.2.2 then -c.im else c.re

lemma schwartzJFun_bound (d' k : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ)) (j : ℕ),
        ((j + 1 : ℝ) ^ k) * |schwartzJFun d' φ j| ≤
          C * (s.sup (schwartzSeminormFamily ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ)) φ := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let P : ℕ := 2 * (2 ^ d') * k
  let s : Finset (ℕ × ℕ) :=
    (Finset.range (P + 1)).image (fun r => (0, r)) ∪
    (Finset.range (P + 1)).image (fun r => (P, r))
  choose Ceta hCeta_nn hCeta using fun r => exists_bound_iteratedFDeriv_etaCube d r
  let CetaMax : ℝ := ∑ r ∈ Finset.range (P + 1),
    (P.choose r : ℝ) * Ceta r * max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r))
  have hCetaMax_nn : 0 ≤ CetaMax := Finset.sum_nonneg fun r _ => by
    have h1 := hCeta_nn r; positivity
  let Cshift : ℝ := (2 * (d : ℝ) + 2) ^ P * (2 : ℝ) ^ P
  let Cpair : ℝ := (2 * (2 : ℝ) ^ (2 ^ d')) ^ (2 * k)
  let Cfour : ℝ := (2 * (d : ℝ) + 2) ^ P
  have hCmax_nn : 0 ≤ max (Ceta 0) CetaMax := le_trans hCetaMax_nn (le_max_right _ _)
  let Ctot : ℝ := Cpair * Cfour * Cshift * (max (Ceta 0) CetaMax) * 2
  refine ⟨s, Ctot, by positivity, fun φ j => ?_⟩
  set p := (shiftModeEquiv d').symm j
  set n := p.1
  set m := p.2.1
  set b := p.2.2
  have hjeq : shiftModeEquiv d' p = j := (shiftModeEquiv d').apply_symm_apply j
  let Nn : ℝ := ∑ i : Fin d, ((n i).natAbs : ℝ)
  let Nm : ℝ := ∑ i : Fin d, ((m i).natAbs : ℝ)
  have hNn_nn : 0 ≤ Nn := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNm_nn : 0 ≤ Nm := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hj_le : ((j : ℝ) + 1) ^ k ≤ Cpair * (1 + Nn) ^ P * (1 + Nm) ^ P := by
    have hnat := shiftModeEquiv_add_one_le d' p
    rw [hjeq] at hnat
    have hreal : ((j : ℝ) + 1) ≤ (2 * (2 * (1 + (Nn + Nm))) ^ (2 ^ d')) ^ 2 := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤
          ((2 * (2 * ((∑ i : Fin d, (p.1 i).natAbs) + (∑ i : Fin d, (p.2.1 i).natAbs)) + 2) ^ (2 ^ d')) ^ 2 : ℕ) :=
        Nat.cast_le.mpr hnat
      push_cast at h1
      have h2 : 2 * (Nn + Nm) + 2 = 2 * (1 + (Nn + Nm)) := by ring
      simpa only [Nn, Nm, n, m, h2] using h1
    have h12 : 1 + (Nn + Nm) ≤ (1 + Nn) * (1 + Nm) := by nlinarith
    have hbase : 2 * (2 * (1 + (Nn + Nm))) ^ (2 ^ d') ≤
        (2 * (2 : ℝ) ^ (2 ^ d')) * ((1 + Nn) * (1 + Nm)) ^ (2 ^ d') := by
      rw [mul_pow, mul_assoc]
      gcongr
    have hstep2 : ((2 * (2 * (1 + (Nn + Nm))) ^ (2 ^ d')) ^ 2) ^ k ≤
        (((2 * (2 : ℝ) ^ (2 ^ d')) * ((1 + Nn) * (1 + Nm)) ^ (2 ^ d')) ^ 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2) k
    have hexp : (((2 * (2 : ℝ) ^ (2 ^ d')) * ((1 + Nn) * (1 + Nm)) ^ (2 ^ d')) ^ 2) ^ k =
        Cpair * (1 + Nn) ^ P * (1 + Nm) ^ P := by
      have h2k : 2 ^ d' * (2 * k) = P := by simp only [P]; ring
      calc (((2 * (2 : ℝ) ^ (2 ^ d')) * ((1 + Nn) * (1 + Nm)) ^ (2 ^ d')) ^ 2) ^ k
          = ((2 * (2 : ℝ) ^ (2 ^ d')) * ((1 + Nn) * (1 + Nm)) ^ (2 ^ d')) ^ (2 * k) := by
            rw [← pow_mul]
        _ = (2 * (2 : ℝ) ^ (2 ^ d')) ^ (2 * k) * (((1 + Nn) * (1 + Nm)) ^ (2 ^ d')) ^ (2 * k) :=
            mul_pow _ _ _
        _ = Cpair * ((1 + Nn) * (1 + Nm)) ^ P := by rw [← pow_mul, h2k]
        _ = Cpair * (1 + Nn) ^ P * (1 + Nm) ^ P := by rw [mul_pow, mul_assoc]
    exact (pow_le_pow_left₀ (by positivity) hreal k).trans (hstep2.trans_eq hexp)
  have hJ_le_norm : |schwartzJFun d' φ j| ≤
      ‖cubeFourierCoeff d (fun x => (schwartzGShift d' φ n x : ℂ)) m‖ := by
    change |if b then -(cubeFourierCoeff d (fun x => (schwartzGShift d' φ n x : ℂ)) m).im
      else (cubeFourierCoeff d (fun x => (schwartzGShift d' φ n x : ℂ)) m).re| ≤ _
    cases b
    · simpa using Complex.abs_re_le_norm _
    · simpa using Complex.abs_im_le_norm _
  let Q := (s.sup (schwartzSeminormFamily ℝ (OMA.S_mo_202581.Point d) ℝ)) φ
  have hQ_nn : 0 ≤ Q := apply_nonneg _ _
  have hQ_le : ∀ (q r : ℕ), (q = 0 ∨ q = P) → r ≤ P →
      SchwartzMap.seminorm ℝ q r φ ≤ Q := by
    intro q r hq hr
    have hmem : (q, r) ∈ s := by
      simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases hq with rfl | rfl
      · left; exact ⟨r, Nat.lt_succ_of_le hr, rfl⟩
      · right; exact ⟨r, Nat.lt_succ_of_le hr, rfl⟩
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℝ (OMA.S_mo_202581.Point d) ℝ) hmem) φ
  have hNn_bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      (1 + Nn) ^ P ≤ Cshift * (1 + ‖eE.symm (fun i => x i + (n i : ℝ))‖ ^ P) := by
    intro x hx
    let y : OMA.S_mo_202581.Point d := eE.symm (fun i => x i + (n i : ℝ))
    have hle1 : 1 + Nn ≤ (2 * (d : ℝ) + 2) * (1 + ‖y‖) := by
      have hsum : Nn ≤ (d : ℝ) * (1 + ‖y‖) := by
        calc Nn = ∑ i : Fin d, ((n i).natAbs : ℝ) := rfl
          _ ≤ ∑ _i : Fin d, (1 + ‖y‖) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hxi : |x i| ≤ 1 := abs_le.mpr (hx i)
              have hyi : |x i + (n i : ℝ)| ≤ ‖y‖ := by
                have := point_coord_le_norm d' y i
                simpa [y, eE] using this
              have hni : ((n i).natAbs : ℝ) = |(n i : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hni]
              have htri : |(n i : ℝ)| ≤ |x i + (n i : ℝ)| + |x i| := by
                calc |(n i : ℝ)| = |(x i + (n i : ℝ)) - x i| := by ring_nf
                  _ ≤ |x i + (n i : ℝ)| + |x i| := abs_sub _ _
              linarith
          _ = (d : ℝ) * (1 + ‖y‖) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [norm_nonneg y]
    have hpow2 : (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by
      by_cases hy1 : ‖y‖ ≤ 1
      · calc (1 + ‖y‖) ^ P ≤ (1 + 1 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
          _ = (2 : ℝ) ^ P * 1 := by ring
          _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by gcongr; linarith [pow_nonneg (norm_nonneg y) P]
      · push Not at hy1
        calc (1 + ‖y‖) ^ P ≤ (‖y‖ + ‖y‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
          _ = (2 : ℝ) ^ P * ‖y‖ ^ P := by rw [← two_mul, mul_pow]
          _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by gcongr; linarith
    calc (1 + Nn) ^ P ≤ ((2 * (d : ℝ) + 2) * (1 + ‖y‖)) ^ P :=
          pow_le_pow_left₀ (by positivity) hle1 P
      _ = (2 * (d : ℝ) + 2) ^ P * (1 + ‖y‖) ^ P := mul_pow _ _ _
      _ ≤ (2 * (d : ℝ) + 2) ^ P * ((2 : ℝ) ^ P * (1 + ‖y‖ ^ P)) := by gcongr
      _ = Cshift * (1 + ‖y‖ ^ P) := by simp only [Cshift]; ring
  have hφ_shift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => φ (eE.symm (fun i => x i + (n i : ℝ)))) :=
    (φ.smooth ⊤).comp (eE.symm.contDiff.comp (contDiff_id.add contDiff_const))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (schwartzGShift d' φ n) := (contDiff_etaCube d).mul hφ_shift_cd
  have hgC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => (schwartzGShift d' φ n x : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hg_cd
  have hgC_supp : ∀ x : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |x i|) → (schwartzGShift d' φ n x : ℂ) = 0 := by
    intro x ⟨i, hi⟩
    have he0 : etaCube (d' + 1) x = 0 := etaCube_zero_of_ge (d' + 1) x ⟨i, by linarith⟩
    simp [schwartzGShift, he0]
  have hM_bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      (1 + Nn) ^ P * ‖(schwartzGShift d' φ n x : ℂ)‖ ≤ Cshift * max (Ceta 0) CetaMax * 2 * Q ∧
      (1 + Nn) ^ P * ‖iteratedFDeriv ℝ P (fun z => (schwartzGShift d' φ n z : ℂ)) x‖ ≤
        Cshift * max (Ceta 0) CetaMax * 2 * Q := by
    intro x hx
    let y : OMA.S_mo_202581.Point d := eE.symm (fun i => x i + (n i : ℝ))
    have hNn_x := hNn_bound x hx
    have hφ_est : ∀ r ≤ P, (1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ r φ y‖ ≤ 2 * Q := by
      intro r hr
      have h0 := SchwartzMap.le_seminorm ℝ 0 r φ y
      have hP := SchwartzMap.le_seminorm ℝ P r φ y
      simp only [pow_zero, one_mul] at h0
      have h0' := h0.trans (hQ_le 0 r (Or.inl rfl) hr)
      have hP' := hP.trans (hQ_le P r (Or.inr rfl) hr)
      linarith
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have heta0 : |etaCube d x| ≤ Ceta 0 := by
        have := hCeta 0 x; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have hφ0 : |φ y| = ‖iteratedFDeriv ℝ 0 φ y‖ := by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      calc (1 + Nn) ^ P * |etaCube d x * φ y|
          = (1 + Nn) ^ P * |etaCube d x| * |φ y| := by rw [abs_mul, mul_assoc]
        _ ≤ (Cshift * (1 + ‖y‖ ^ P)) * Ceta 0 * ‖iteratedFDeriv ℝ 0 φ y‖ := by
            rw [hφ0]; gcongr
        _ = Cshift * Ceta 0 * ((1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ 0 φ y‖) := by ring
        _ ≤ Cshift * max (Ceta 0) CetaMax * (2 * Q) := by
            have h1 := hφ_est 0 (Nat.zero_le P)
            have h2 : Ceta 0 ≤ max (Ceta 0) CetaMax := le_max_left _ _
            have h3 := hCeta_nn 0
            gcongr
        _ = Cshift * max (Ceta 0) CetaMax * 2 * Q := by ring
    · have hle_real := norm_iteratedFDeriv_ofReal_comp hg_cd P x
      have hleib := norm_iteratedFDeriv_mul_le (n := P) (contDiff_etaCube d) hφ_shift_cd x
        (WithTop.coe_le_coe.mpr le_top)
      have hshift_deriv : ∀ s : ℕ,
          ‖iteratedFDeriv ℝ s (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖ ≤
          ‖iteratedFDeriv ℝ s φ y‖ * ‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ s := by
        intro s
        have hfn : (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) =
            (fun w => (φ ∘ eE.symm) (w + fun i => (n i : ℝ))) := rfl
        rw [hfn, iteratedFDeriv_comp_add_right s (fun i => (n i : ℝ)) x]
        exact norm_iteratedFDeriv_comp_clm_le (φ.smooth ⊤)
          (eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d) s _
      have hDP : (1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ P (schwartzGShift d' φ n) x‖ ≤ CetaMax * (2 * Q) := by
        calc (1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ P (schwartzGShift d' φ n) x‖
            ≤ (1 + ‖y‖ ^ P) * ∑ r ∈ Finset.range (P + 1),
                (P.choose r : ℝ) * ‖iteratedFDeriv ℝ r (etaCube d) x‖ *
                  ‖iteratedFDeriv ℝ (P - r) (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖ :=
              mul_le_mul_of_nonneg_left hleib (by positivity)
          _ = ∑ r ∈ Finset.range (P + 1),
                (P.choose r : ℝ) * ‖iteratedFDeriv ℝ r (etaCube d) x‖ *
                  ((1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ (P - r)
                    (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ ∑ r ∈ Finset.range (P + 1),
                (P.choose r : ℝ) * Ceta r *
                  max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) * (2 * Q) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hprle : P - r ≤ P := Nat.sub_le P r
              have hs1 := hshift_deriv (P - r)
              have hs2 := hφ_est (P - r) hprle
              have hs3 : (1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ (P - r)
                  (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖ ≤
                  max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) * (2 * Q) := by
                calc (1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ (P - r)
                        (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖
                    ≤ (1 + ‖y‖ ^ P) * (‖iteratedFDeriv ℝ (P - r) φ y‖ *
                        ‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) := by
                      gcongr
                  _ = ‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r) *
                        ((1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ (P - r) φ y‖) := by ring
                  _ ≤ max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) * (2 * Q) :=
                      mul_le_mul (le_max_right _ _) hs2 (by positivity) (le_trans zero_le_one (le_max_left _ _))
              have hc1 := hCeta r x
              have hcr_nn := hCeta_nn r
              calc (P.choose r : ℝ) * ‖iteratedFDeriv ℝ r (etaCube d) x‖ *
                      ((1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ (P - r)
                        (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) x‖)
                  ≤ (P.choose r : ℝ) * Ceta r *
                      (max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) * (2 * Q)) := by
                    gcongr
                _ = (P.choose r : ℝ) * Ceta r *
                      max 1 (‖(eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d)‖ ^ (P - r)) * (2 * Q) := by
                    ring
          _ = CetaMax * (2 * Q) := by rw [← Finset.sum_mul]
      calc (1 + Nn) ^ P * ‖iteratedFDeriv ℝ P (fun z => (schwartzGShift d' φ n z : ℂ)) x‖
          ≤ (1 + Nn) ^ P * ‖iteratedFDeriv ℝ P (schwartzGShift d' φ n) x‖ := by gcongr
        _ ≤ (Cshift * (1 + ‖y‖ ^ P)) * ‖iteratedFDeriv ℝ P (schwartzGShift d' φ n) x‖ := by gcongr
        _ = Cshift * ((1 + ‖y‖ ^ P) * ‖iteratedFDeriv ℝ P (schwartzGShift d' φ n) x‖) := by ring
        _ ≤ Cshift * (CetaMax * (2 * Q)) := by gcongr
        _ ≤ Cshift * (max (Ceta 0) CetaMax * (2 * Q)) := by gcongr; exact le_max_right _ _
        _ = Cshift * max (Ceta 0) CetaMax * 2 * Q := by ring
  have hNn_pos : (0 : ℝ) < (1 + Nn) ^ P := by positivity
  let M : ℝ := (Cshift * max (Ceta 0) CetaMax * 2 * Q) / (1 + Nn) ^ P
  have hM_nn : 0 ≤ M := by positivity
  have h0_M : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ‖(schwartzGShift d' φ n x : ℂ)‖ ≤ M := by
    intro x hx; rw [le_div_iff₀' hNn_pos]; exact (hM_bound x hx).1
  have hP_M : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      ‖iteratedFDeriv ℝ P (fun z => (schwartzGShift d' φ n z : ℂ)) x‖ ≤ M := by
    intro x hx; rw [le_div_iff₀' hNn_pos]; exact (hM_bound x hx).2
  have hrap := norm_cubeFourierCoeff_rapid hgC_cd hgC_supp m P hM_nn h0_M hP_M
  calc ((j : ℝ) + 1) ^ k * |schwartzJFun d' φ j|
      ≤ (Cpair * (1 + Nn) ^ P * (1 + Nm) ^ P) *
          ‖cubeFourierCoeff d (fun x => (schwartzGShift d' φ n x : ℂ)) m‖ := by gcongr
    _ = Cpair * (1 + Nn) ^ P * ((1 + Nm) ^ P *
          ‖cubeFourierCoeff d (fun x => (schwartzGShift d' φ n x : ℂ)) m‖) := by ring
    _ ≤ Cpair * (1 + Nn) ^ P * (Cfour * M) := by gcongr
    _ = Ctot * Q := by
        simp only [M, Ctot]
        field_simp [hNn_pos.ne']

def schwartzJlm (d' : ℕ) : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ) →ₗ[ℝ] RapidSeq where
  toFun := fun φ => ⟨schwartzJFun d' φ, fun k => by
    obtain ⟨s, C, _, hC⟩ := schwartzJFun_bound d' k
    exact ⟨C * (s.sup (schwartzSeminormFamily ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ)) φ, hC φ⟩⟩
  map_add' := fun φ ψ => by
    let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
    refine RapidSeq.ext fun j => ?_
    change schwartzJFun d' (φ + ψ) j = schwartzJFun d' φ j + schwartzJFun d' ψ j
    set p := (shiftModeEquiv d').symm j
    have hφ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (schwartzGShift d' φ p.1 x : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_etaCube (d' + 1)).continuous.mul
        ((φ.continuous).comp (eE.symm.continuous.comp (continuous_id.add continuous_const))))
    have hψ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (schwartzGShift d' ψ p.1 x : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_etaCube (d' + 1)).continuous.mul
        ((ψ.continuous).comp (eE.symm.continuous.comp (continuous_id.add continuous_const))))
    have hsum_fn : (fun x : Fin (d' + 1) → ℝ => (schwartzGShift d' (φ + ψ) p.1 x : ℂ)) =
        fun x => (schwartzGShift d' φ p.1 x : ℂ) + (schwartzGShift d' ψ p.1 x : ℂ) := by
      ext x; simp [schwartzGShift, mul_add]
    dsimp only [schwartzJFun]
    change (if p.2.2 then -(cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' (φ + ψ) p.1 x : ℂ)) p.2.1).im
      else (cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' (φ + ψ) p.1 x : ℂ)) p.2.1).re) =
      (if p.2.2 then -(cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' φ p.1 x : ℂ)) p.2.1).im
      else (cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' φ p.1 x : ℂ)) p.2.1).re) +
      (if p.2.2 then -(cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' ψ p.1 x : ℂ)) p.2.1).im
      else (cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' ψ p.1 x : ℂ)) p.2.1).re)
    rw [hsum_fn, cubeFourierCoeff_add p.2.1 hφ_c hψ_c]
    cases p.2.2
    · simp [Complex.add_re]
    · simp [Complex.add_im]; ring
  map_smul' := fun c φ => by
    let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
    refine RapidSeq.ext fun j => ?_
    change schwartzJFun d' (c • φ) j = c * schwartzJFun d' φ j
    set p := (shiftModeEquiv d').symm j
    have hφ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (schwartzGShift d' φ p.1 x : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_etaCube (d' + 1)).continuous.mul
        ((φ.continuous).comp (eE.symm.continuous.comp (continuous_id.add continuous_const))))
    have hsmul_fn : (fun x : Fin (d' + 1) → ℝ => (schwartzGShift d' (c • φ) p.1 x : ℂ)) =
        fun x => (c : ℂ) * (schwartzGShift d' φ p.1 x : ℂ) := by
      ext x; simp [schwartzGShift]; ring
    dsimp only [schwartzJFun]
    change (if p.2.2 then -(cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' (c • φ) p.1 x : ℂ)) p.2.1).im
      else (cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' (c • φ) p.1 x : ℂ)) p.2.1).re) =
      c * (if p.2.2 then -(cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' φ p.1 x : ℂ)) p.2.1).im
      else (cubeFourierCoeff (d' + 1) (fun x => (schwartzGShift d' φ p.1 x : ℂ)) p.2.1).re)
    rw [hsmul_fn, cubeFourierCoeff_const_mul (c : ℂ) p.2.1 hφ_c]
    cases p.2.2 <;> simp [Complex.mul_re, Complex.mul_im]

lemma schwartzJ_cont (d' : ℕ) : Continuous (schwartzJlm d') := by
  refine WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ)
    RapidSeq.withSeminorms_rapid (schwartzJlm d') fun k => ?_
  obtain ⟨s, C, hC_nn, hC⟩ := schwartzJFun_bound d' k
  refine ⟨s, ⟨C, hC_nn⟩, fun φ => ?_⟩
  simp only [RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply, Seminorm.smul_apply,
    NNReal.smul_def, smul_eq_mul]
  exact RapidSeq.snVal_le_of_forall fun j => hC φ j

/-- Continuous linear analysis map J : S(Point (d' + 1), R) ->L[R] RapidSeq. -/
def schwartzJ (d' : ℕ) : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ) →L[ℝ] RapidSeq :=
  ⟨schwartzJlm d', schwartzJ_cont d'⟩

lemma schwartzJ_val (d' : ℕ) (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ)) (j : ℕ) :
    (schwartzJ d' φ).val j = schwartzJFun d' φ j := rfl

/-- Localized trigonometric basis functions for synthesis R : RapidSeq ->L[R] S(Point (d'+1), R). -/
def schwartzPsiBasis (d' : ℕ) (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)) : ℝ :=
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  let p := (shiftModeEquiv d').symm j
  chiCube (d' + 1) (fun i => eE x i - (p.1 i : ℝ)) *
    trigBasis (d' + 1) p.2.1 p.2.2 (fun i => eE x i - (p.1 i : ℝ))

lemma contDiff_schwartzPsiBasis (d' j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (schwartzPsiBasis d' j) := by
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  have haff : ContDiff ℝ (⊤ : ℕ∞) (fun x : OMA.S_mo_202581.Point (d' + 1) =>
      fun i : Fin (d' + 1) => eE x i - (((shiftModeEquiv d').symm j).1 i : ℝ)) :=
    eE.contDiff.sub contDiff_const
  exact ((contDiff_chiCube (d' + 1)).comp haff).mul ((contDiff_trigBasis (d' + 1) _ _).comp haff)

lemma schwartzPsiBasis_deriv_bound (d' r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)),
        ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖ ≤ C * ((j : ℝ) + 1) ^ r := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  choose Cchi hCchi_nn hCchi using fun s => exists_bound_iteratedFDeriv_chiCube d s
  let Csum : ℝ := ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * Cchi s * Real.pi ^ (r - s)
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun s _ => by have := hCchi_nn s; positivity
  let C : ℝ := Csum * (max 1 ‖(eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))‖) ^ r
  refine ⟨C, by positivity, fun j x => ?_⟩
  set p := (shiftModeEquiv d').symm j
  let f_raw : (Fin d → ℝ) → ℝ := fun y =>
    chiCube d (y - fun i => (p.1 i : ℝ)) * trigBasis d p.2.1 p.2.2 (y - fun i => (p.1 i : ℝ))
  have hf_eq : schwartzPsiBasis d' j = f_raw ∘ eE := rfl
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_raw :=
    ((contDiff_chiCube d).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_trigBasis d p.2.1 p.2.2).comp (contDiff_id.sub contDiff_const))
  have hNm_le : ∑ i : Fin d, ((p.2.1 i).natAbs : ℝ) ≤ (j : ℝ) + 1 := by
    have h1 := sum_natAbs_le_shiftModeEquiv d' p
    rw [(shiftModeEquiv d').apply_symm_apply j] at h1
    have h2 : ∑ i : Fin d, (p.2.1 i).natAbs ≤ j := Nat.le_trans (Nat.le_add_left _ _) h1
    have h3 : (∑ i : Fin d, ((p.2.1 i).natAbs : ℝ)) ≤ (j : ℝ) := by exact_mod_cast h2
    linarith
  have hraw_le : ‖iteratedFDeriv ℝ r f_raw (eE x)‖ ≤ Csum * ((j : ℝ) + 1) ^ r := by
    have hchi_sh : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => chiCube d (y - fun i => (p.1 i : ℝ))) :=
      (contDiff_chiCube d).comp (contDiff_id.sub contDiff_const)
    have htrig_sh : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => trigBasis d p.2.1 p.2.2 (y - fun i => (p.1 i : ℝ))) :=
      (contDiff_trigBasis d p.2.1 p.2.2).comp (contDiff_id.sub contDiff_const)
    have hleib := norm_iteratedFDeriv_mul_le (n := r) hchi_sh htrig_sh (eE x)
      (WithTop.coe_le_coe.mpr le_top)
    refine hleib.trans ?_
    simp only [Csum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : ‖iteratedFDeriv ℝ s (fun y => chiCube d (y - fun i => (p.1 i : ℝ))) (eE x)‖ ≤ Cchi s := by
      rw [show (fun y : Fin d → ℝ => chiCube d (y - fun i => (p.1 i : ℝ))) =
        fun y => chiCube d (y + -(fun i => (p.1 i : ℝ))) by ext y; simp [sub_eq_add_neg]]
      rw [iteratedFDeriv_comp_add_right]
      exact hCchi s _
    have h2 : ‖iteratedFDeriv ℝ (r - s) (fun y => trigBasis d p.2.1 p.2.2 (y - fun i => (p.1 i : ℝ))) (eE x)‖ ≤
        Real.pi ^ (r - s) * ((j : ℝ) + 1) ^ r := by
      rw [show (fun y : Fin d → ℝ => trigBasis d p.2.1 p.2.2 (y - fun i => (p.1 i : ℝ))) =
        fun y => trigBasis d p.2.1 p.2.2 (y + -(fun i => (p.1 i : ℝ))) by ext y; simp [sub_eq_add_neg]]
      rw [iteratedFDeriv_comp_add_right]
      calc ‖iteratedFDeriv ℝ (r - s) (trigBasis d p.2.1 p.2.2) _‖
          ≤ (Real.pi * ∑ i : Fin d, ((p.2.1 i).natAbs : ℝ)) ^ (r - s) :=
            norm_iteratedFDeriv_trigBasis_le d p.2.1 p.2.2 (r - s) _
        _ = Real.pi ^ (r - s) * (∑ i : Fin d, ((p.2.1 i).natAbs : ℝ)) ^ (r - s) := mul_pow _ _ _
        _ ≤ Real.pi ^ (r - s) * ((j : ℝ) + 1) ^ (r - s) := by gcongr
        _ ≤ Real.pi ^ (r - s) * ((j : ℝ) + 1) ^ r :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (Nat.sub_le r s))
              (by positivity)
    have hcs_nn := hCchi_nn s
    calc (r.choose s : ℝ) * ‖iteratedFDeriv ℝ s _ (eE x)‖ * ‖iteratedFDeriv ℝ (r - s) _ (eE x)‖
        ≤ (r.choose s : ℝ) * Cchi s * (Real.pi ^ (r - s) * ((j : ℝ) + 1) ^ r) := by gcongr
      _ = (r.choose s : ℝ) * Cchi s * Real.pi ^ (r - s) * ((j : ℝ) + 1) ^ r := by ring
  rw [hf_eq]
  have hmax_ge : ‖(eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))‖ ≤
      max 1 ‖(eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))‖ := le_max_right _ _
  calc ‖iteratedFDeriv ℝ r (f_raw ∘ eE) x‖
      ≤ ‖iteratedFDeriv ℝ r f_raw (eE x)‖ *
          ‖(eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))‖ ^ r :=
        norm_iteratedFDeriv_comp_clm_le hf_cd (eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ)) r x
    _ ≤ (Csum * ((j : ℝ) + 1) ^ r) *
          (max 1 ‖(eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))‖) ^ r := by gcongr
    _ = C * ((j : ℝ) + 1) ^ r := by simp only [C]; ring

lemma schwartzPsiBasis_weighted_bound (d' p r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)),
        ‖x‖ ^ p * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖ ≤ C * ((j : ℝ) + 1) ^ (p + r) := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨Cr, hCr_nn, hCr⟩ := schwartzPsiBasis_deriv_bound d' r
  refine ⟨(d : ℝ) ^ p * Cr, by positivity, fun j x => ?_⟩
  set q := (shiftModeEquiv d').symm j
  by_cases hmem : ∀ i : Fin d, |eE x i - (q.1 i : ℝ)| ≤ 7 / 8
  · have hnorm_x : ‖x‖ ≤ (d : ℝ) * ((j : ℝ) + 1) := by
      have h1 : ‖eE x‖ ≤ (j : ℝ) + 1 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have hqi : ((q.1 i).natAbs : ℝ) ≤ (j : ℝ) := by
          have hle1 : (q.1 i).natAbs ≤ ∑ l : Fin d, (q.1 l).natAbs :=
            Finset.single_le_sum (f := fun l => (q.1 l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hle2 := sum_natAbs_le_shiftModeEquiv d' q
          rw [(shiftModeEquiv d').apply_symm_apply j] at hle2
          exact_mod_cast (hle1.trans (Nat.le_trans (Nat.le_add_right _ _) hle2))
        have htri : |eE x i| ≤ |eE x i - (q.1 i : ℝ)| + |(q.1 i : ℝ)| := by
          calc |eE x i| = |(eE x i - (q.1 i : ℝ)) + (q.1 i : ℝ)| := by ring_nf
            _ ≤ |eE x i - (q.1 i : ℝ)| + |(q.1 i : ℝ)| := abs_add_le _ _
        have hni : |(q.1 i : ℝ)| = ((q.1 i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hhi := hmem i
        rw [Real.norm_eq_abs]
        linarith
      have hx2 := point_symm_norm_le d' (eE x)
      rw [eE.symm_apply_apply] at hx2
      exact hx2.trans (by gcongr)
    calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖
        ≤ ((d : ℝ) * ((j : ℝ) + 1)) ^ p * (Cr * ((j : ℝ) + 1) ^ r) := by
          gcongr; exact hCr j x
      _ = (d : ℝ) ^ p * Cr * ((j : ℝ) + 1) ^ (p + r) := by
          rw [mul_pow, pow_add]; ring
  · push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    have hopen : IsOpen { z : OMA.S_mo_202581.Point d | (7 / 8 : ℝ) < |eE z i - (q.1 i : ℝ)| } :=
      isOpen_lt continuous_const (continuous_abs.comp (((continuous_apply i).comp eE.continuous).sub continuous_const))
    have hev : schwartzPsiBasis d' j =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hi] with z hz
      change chiCube d (fun l => eE z l - (q.1 l : ℝ)) * _ = 0
      rw [chiCube_zero_of_ge d _ ⟨i, hz.le⟩, zero_mul]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds, iteratedFDeriv_zero_fun,
      Pi.zero_apply, norm_zero, mul_zero]
    positivity

def schwartzRFun (d' : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) : ℝ :=
  ∑' j : ℕ, a.val j * schwartzPsiBasis d' j x

lemma schwartzRFun_contDiff_and_deriv (d' : ℕ) (a : RapidSeq) :
    ContDiff ℝ (⊤ : ℕ∞) (schwartzRFun d' a) ∧
    ∀ (r : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)),
      iteratedFDeriv ℝ r (schwartzRFun d' a) x =
        ∑' j : ℕ, a.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x := by
  choose Cr hCr_nn hCr using fun r => schwartzPsiBasis_deriv_bound d' r
  let v : ℕ → ℕ → ℝ := fun r j => Cr r * RapidSeq.snVal (r + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹
  have hv_sum : ∀ r : ℕ, (r : ℕ∞) ≤ ⊤ → Summable (v r) := fun r _ =>
    summable_inv_sq_succ.mul_left _
  have hterm_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun x => a.val j * schwartzPsiBasis d' j x) :=
    fun j => contDiff_const.mul (contDiff_schwartzPsiBasis d' j)
  have hterm_bd : ∀ (r : ℕ) (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)), (r : ℕ∞) ≤ ⊤ →
      ‖iteratedFDeriv ℝ r (fun y => a.val j * schwartzPsiBasis d' j y) x‖ ≤ v r j := by
    intro r j x _
    have hsmul : (fun y => a.val j * schwartzPsiBasis d' j y) = a.val j • schwartzPsiBasis d' j := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply
      ((contDiff_schwartzPsiBasis d' j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_smul, Real.norm_eq_abs]
    have hsn := RapidSeq.term_le_snVal (r + 2) a j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have habs : |a.val j| * ((j : ℝ) + 1) ^ r ≤
        RapidSeq.snVal (r + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm (RapidSeq.snVal (r + 2) a), ← div_eq_inv_mul, le_div_iff₀ hpos]
      have h1 : |a.val j| * ((j : ℝ) + 1) ^ r * ((j : ℝ) + 1) ^ 2 =
          ((j : ℝ) + 1) ^ (r + 2) * |a.val j| := by rw [pow_add]; ring
      linarith
    have hcr_nn := hCr_nn r
    calc |a.val j| * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖
        ≤ |a.val j| * (Cr r * ((j : ℝ) + 1) ^ r) := by gcongr; exact hCr r j x
      _ = Cr r * (|a.val j| * ((j : ℝ) + 1) ^ r) := by ring
      _ ≤ Cr r * (RapidSeq.snVal (r + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹) := by gcongr
      _ = v r j := by simp only [v]; ring
  refine ⟨contDiff_tsum hterm_cd hv_sum hterm_bd, fun r x => ?_⟩
  unfold schwartzRFun
  rw [iteratedFDeriv_tsum_apply hterm_cd hv_sum hterm_bd le_top x]
  refine tsum_congr fun j => ?_
  change iteratedFDeriv ℝ r (a.val j • schwartzPsiBasis d' j) x = _
  exact iteratedFDeriv_const_smul_apply (f := schwartzPsiBasis d' j)
    ((contDiff_schwartzPsiBasis d' j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))

lemma schwartzRFun_seminorm_bound (d' p r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)),
        ‖x‖ ^ p * ‖iteratedFDeriv ℝ r (schwartzRFun d' b) x‖ ≤ C * RapidSeq.snVal (p + r + 2) b := by
  obtain ⟨Cpr, hCpr_nn, hCpr⟩ := schwartzPsiBasis_weighted_bound d' p r
  obtain ⟨Cr, hCr_nn, hCr⟩ := schwartzPsiBasis_deriv_bound d' r
  refine ⟨2 * Cpr, by positivity, fun b x => ?_⟩
  rw [(schwartzRFun_contDiff_and_deriv d' b).2 r x]
  have hterm_norm : ∀ j : ℕ,
      ‖x‖ ^ p * ‖b.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖ ≤
        (Cpr * RapidSeq.snVal (p + r + 2) b) * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    rw [norm_smul, Real.norm_eq_abs]
    have hsn := RapidSeq.term_le_snVal (p + r + 2) b j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have habs : |b.val j| * ((j : ℝ) + 1) ^ (p + r) ≤
        RapidSeq.snVal (p + r + 2) b * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm (RapidSeq.snVal (p + r + 2) b), ← div_eq_inv_mul, le_div_iff₀ hpos]
      have h1 : |b.val j| * ((j : ℝ) + 1) ^ (p + r) * ((j : ℝ) + 1) ^ 2 =
          ((j : ℝ) + 1) ^ (p + r + 2) * |b.val j| := by rw [pow_add]; ring
      linarith
    calc ‖x‖ ^ p * (|b.val j| * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖)
        = |b.val j| * (‖x‖ ^ p * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖) := by ring
      _ ≤ |b.val j| * (Cpr * ((j : ℝ) + 1) ^ (p + r)) :=
          mul_le_mul_of_nonneg_left (hCpr j x) (abs_nonneg _)
      _ = Cpr * (|b.val j| * ((j : ℝ) + 1) ^ (p + r)) := by ring
      _ ≤ Cpr * (RapidSeq.snVal (p + r + 2) b * (((j : ℝ) + 1) ^ 2)⁻¹) := by gcongr
      _ = (Cpr * RapidSeq.snVal (p + r + 2) b) * (((j : ℝ) + 1) ^ 2)⁻¹ := by ring
  have hsum_norm : Summable (fun j : ℕ => ‖b.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖) := by
    refine (summable_inv_sq_succ.mul_left (Cr * RapidSeq.snVal (r + 2) b)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hsn := RapidSeq.term_le_snVal (r + 2) b j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have habs : |b.val j| * ((j : ℝ) + 1) ^ r ≤
        RapidSeq.snVal (r + 2) b * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm (RapidSeq.snVal (r + 2) b), ← div_eq_inv_mul, le_div_iff₀ hpos]
      have h1 : |b.val j| * ((j : ℝ) + 1) ^ r * ((j : ℝ) + 1) ^ 2 =
          ((j : ℝ) + 1) ^ (r + 2) * |b.val j| := by rw [pow_add]; ring
      linarith
    calc |b.val j| * ‖iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖
        ≤ |b.val j| * (Cr * ((j : ℝ) + 1) ^ r) := by gcongr; exact hCr j x
      _ = Cr * (|b.val j| * ((j : ℝ) + 1) ^ r) := by ring
      _ ≤ Cr * (RapidSeq.snVal (r + 2) b * (((j : ℝ) + 1) ^ 2)⁻¹) := by gcongr
      _ = (Cr * RapidSeq.snVal (r + 2) b) * (((j : ℝ) + 1) ^ 2)⁻¹ := by ring
  have hsum_bd : Summable (fun j : ℕ => (Cpr * RapidSeq.snVal (p + r + 2) b) * (((j : ℝ) + 1) ^ 2)⁻¹) :=
    summable_inv_sq_succ.mul_left _
  have htsum_inv : (∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹) ≤ 2 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) sum_range_inv_sq_succ_le
  calc ‖x‖ ^ p * ‖∑' j : ℕ, b.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖
      ≤ ‖x‖ ^ p * ∑' j : ℕ, ‖b.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' j : ℕ, ‖x‖ ^ p * ‖b.val j • iteratedFDeriv ℝ r (schwartzPsiBasis d' j) x‖ := by
        rw [← tsum_mul_left]
    _ ≤ ∑' j : ℕ, (Cpr * RapidSeq.snVal (p + r + 2) b) * (((j : ℝ) + 1) ^ 2)⁻¹ :=
        (hsum_norm.mul_left _).tsum_le_tsum hterm_norm hsum_bd
    _ = (Cpr * RapidSeq.snVal (p + r + 2) b) * ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹ :=
        tsum_mul_left
    _ ≤ (Cpr * RapidSeq.snVal (p + r + 2) b) * 2 := by
        gcongr; exact mul_nonneg hCpr_nn (RapidSeq.snVal_nonneg _ _)
    _ = (2 * Cpr) * RapidSeq.snVal (p + r + 2) b := by ring

lemma summable_schwartzRFun_terms (d' : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) :
    Summable (fun j : ℕ => a.val j * schwartzPsiBasis d' j x) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := schwartzPsiBasis_deriv_bound d' 0
  have hnorm : Summable (fun j : ℕ => ‖a.val j * schwartzPsiBasis d' j x‖) := by
    refine (summable_inv_sq_succ.mul_left (C0 * RapidSeq.snVal 2 a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : |schwartzPsiBasis d' j x| ≤ C0 := by
      have h := hC0 j x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h
      exact h
    have hsn := RapidSeq.term_le_snVal 2 a j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have ha : |a.val j| ≤ RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos]
      simpa [mul_comm] using hsn
    calc |a.val j| * |schwartzPsiBasis d' j x|
        ≤ (RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹) * C0 :=
          mul_le_mul ha h0 (abs_nonneg _) (mul_nonneg (RapidSeq.snVal_nonneg 2 a) (by positivity))
      _ = C0 * RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹ := by ring
  exact hnorm.of_norm

def schwartzRlm (d' : ℕ) : RapidSeq →ₗ[ℝ] 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ) where
  toFun := fun a =>
    ⟨schwartzRFun d' a, (schwartzRFun_contDiff_and_deriv d' a).1, fun p r => by
      obtain ⟨C, _, hC⟩ := schwartzRFun_seminorm_bound d' p r
      exact ⟨C * RapidSeq.snVal (p + r + 2) a, hC a⟩⟩
  map_add' := fun a b => by
    refine SchwartzMap.ext fun x => ?_
    change ∑' j : ℕ, (a.val j + b.val j) * schwartzPsiBasis d' j x =
      (∑' j : ℕ, a.val j * schwartzPsiBasis d' j x) +
      ∑' j : ℕ, b.val j * schwartzPsiBasis d' j x
    simp_rw [add_mul]
    exact (summable_schwartzRFun_terms d' a x).tsum_add (summable_schwartzRFun_terms d' b x)
  map_smul' := fun c a => by
    refine SchwartzMap.ext fun x => ?_
    change ∑' j : ℕ, (c * a.val j) * schwartzPsiBasis d' j x =
      c * ∑' j : ℕ, a.val j * schwartzPsiBasis d' j x
    simp_rw [mul_assoc, tsum_mul_left]

lemma schwartzR_cont (d' : ℕ) : Continuous (schwartzRlm d') := by
  refine WithSeminorms.continuous_of_isBounded
    RapidSeq.withSeminorms_rapid
    (schwartz_withSeminorms ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ) (schwartzRlm d') fun ⟨p, r⟩ => ?_
  obtain ⟨C, hC_nn, hC⟩ := schwartzRFun_seminorm_bound d' p r
  refine ⟨{p + r + 2}, ⟨C, hC_nn⟩, fun a => ?_⟩
  simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply, RapidSeq.rapidFamily]
  exact SchwartzMap.seminorm_le_bound ℝ p r (schwartzRlm d' a) (by positivity) fun x => hC a x

/-- Continuous linear synthesis map R : RapidSeq ->L[R] S(Point (d' + 1), R). -/
def schwartzR (d' : ℕ) : RapidSeq →L[ℝ] 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ) :=
  ⟨schwartzRlm d', schwartzR_cont d'⟩

lemma schwartzR_apply (d' : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) :
    schwartzR d' a x = schwartzRFun d' a x := rfl

lemma tsum_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) :
    (∑' s : α ⊕ β, Sum.elim f g s) = (∑' a, f a) + (∑' b, g b) :=
  (hf.hasSum.sum (f := Sum.elim f g) hg.hasSum).tsum_eq

/-- Inner Fourier inversion step for a single integer shift n. -/
lemma schwartzR_schwartzJ_inner (d' : ℕ) (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ))
    (x : OMA.S_mo_202581.Point (d' + 1)) (n : Fin (d' + 1) → ℤ) :
    (∑' q : (Fin (d' + 1) → ℤ) × Bool,
      schwartzJFun d' φ (shiftModeEquiv d' (n, q)) *
        schwartzPsiBasis d' (shiftModeEquiv d' (n, q)) x) =
    etaCube (d' + 1) (fun i => EuclideanSpace.equiv (Fin (d' + 1)) ℝ x i - (n i : ℝ)) * φ x := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hterm_simp : ∀ q : (Fin d → ℤ) × Bool,
      schwartzJFun d' φ (shiftModeEquiv d' (n, q)) * schwartzPsiBasis d' (shiftModeEquiv d' (n, q)) x =
      chiCube d (fun i => eE x i - (n i : ℝ)) *
        ((if q.2 then -(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) q.1).im
          else (cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) q.1).re) *
          trigBasis d q.1 q.2 (fun i => eE x i - (n i : ℝ))) := by
    intro q
    dsimp only [schwartzJFun, schwartzPsiBasis]
    rw [(shiftModeEquiv d').symm_apply_apply (n, q)]
    ring
  simp_rw [hterm_simp, tsum_mul_left]
  by_cases hmem : ∀ i : Fin d, |eE x i - (n i : ℝ)| ≤ 7 / 8
  · have hφ_shift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ => φ (eE.symm (fun i => z i + (n i : ℝ)))) :=
      (φ.smooth ⊤).comp (eE.symm.contDiff.comp (contDiff_id.add contDiff_const))
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (schwartzGShift d' φ n) := (contDiff_etaCube d).mul hφ_shift_cd
    have hgC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ => (schwartzGShift d' φ n z : ℂ)) :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hg_cd
    have hg_supp : ∀ z : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |z i|) → schwartzGShift d' φ n z = 0 := by
      intro z ⟨i, hi⟩
      have he0 : etaCube (d' + 1) z = 0 := etaCube_zero_of_ge (d' + 1) z ⟨i, by linarith⟩
      simp [schwartzGShift, he0]
    have hgC_supp : ∀ z : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |z i|) → (schwartzGShift d' φ n z : ℂ) = 0 := by
      intro z hz; simp [hg_supp z hz]
    have hsm := summable_cubeFourierCoeff hgC_cd hgC_supp
    have hsum_cos : Summable (fun m : Fin d → ℤ =>
        (cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).re *
          Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ)))) := by
      have hle : ∀ m : Fin d → ℤ,
          ‖(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).re *
            Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ)))‖ ≤
          ‖cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m‖ := fun m => by
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ ‖cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m‖ * 1 :=
              mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_one _
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsm).of_norm
    have hsum_sin : Summable (fun m : Fin d → ℤ =>
        (-(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).im) *
          Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ)))) := by
      have hle : ∀ m : Fin d → ℤ,
          ‖(-(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).im) *
            Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ)))‖ ≤
          ‖cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m‖ := fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        calc _ ≤ ‖cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m‖ * 1 :=
              mul_le_mul (Complex.abs_im_le_norm _) (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_one _
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsm).of_norm
    let eBool : (Fin d → ℤ) ⊕ (Fin d → ℤ) ≃ (Fin d → ℤ) × Bool :=
      { toFun := Sum.elim (fun m => (m, false)) (fun m => (m, true))
        invFun := fun q => if q.2 then Sum.inr q.1 else Sum.inl q.1
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun q => by rcases q with ⟨m, b⟩; cases b <;> rfl }
    rw [← eBool.tsum_eq]
    have hfn_sum : (fun s : (Fin d → ℤ) ⊕ (Fin d → ℤ) =>
        (if (eBool s).2 then -(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) (eBool s).1).im
          else (cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) (eBool s).1).re) *
          trigBasis d (eBool s).1 (eBool s).2 (fun i => eE x i - (n i : ℝ))) =
        Sum.elim
          (fun m : Fin d → ℤ => (cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).re *
            Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ))))
          (fun m : Fin d → ℤ => (-(cubeFourierCoeff d (fun z => (schwartzGShift d' φ n z : ℂ)) m).im) *
            Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * (eE x i - (n i : ℝ)))) := by
      ext s; cases s <;> rfl
    rw [hfn_sum, tsum_sum_elim hsum_cos hsum_sin, ← hsum_cos.tsum_add hsum_sin]
    have hfour := hasSum_cubeFourier_real hg_cd hg_supp (fun i => eE x i - (n i : ℝ))
      (fun i => lt_of_le_of_lt (hmem i) (by norm_num))
    rw [hfour.tsum_eq]
    have harg : eE.symm (fun i => (eE x i - (n i : ℝ)) + (n i : ℝ)) = x := by
      simp_rw [sub_add_cancel]
      exact eE.symm_apply_apply x
    change chiCube d (fun i => eE x i - (n i : ℝ)) *
        (etaCube d (fun i => eE x i - (n i : ℝ)) * φ (eE.symm (fun i => (eE x i - (n i : ℝ)) + (n i : ℝ)))) = _
    rw [harg, ← mul_assoc, chiCube_mul_etaCube]
  · push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [chiCube_zero_of_ge d _ ⟨i, hi.le⟩, zero_mul,
      etaCube_zero_of_ge d _ ⟨i, by linarith⟩, zero_mul]

/-- Retraction identity R (J φ) = φ on S(Point (d' + 1), R). -/
lemma schwartzR_schwartzJ (d' : ℕ) (φ : 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ)) :
    schwartzR d' (schwartzJ d' φ) = φ := by
  refine SchwartzMap.ext fun x => ?_
  rw [schwartzR_apply]
  unfold schwartzRFun
  simp_rw [schwartzJ_val]
  have hsum_j : Summable (fun j : ℕ => schwartzJFun d' φ j * schwartzPsiBasis d' j x) := by
    have h := summable_schwartzRFun_terms d' (schwartzJ d' φ) x
    simpa only [schwartzJ_val] using h
  rw [← (shiftModeEquiv d').tsum_eq (fun j => schwartzJFun d' φ j * schwartzPsiBasis d' j x)]
  have hsum_prod : Summable (fun p : (Fin (d' + 1) → ℤ) × ((Fin (d' + 1) → ℤ) × Bool) =>
      schwartzJFun d' φ (shiftModeEquiv d' p) * schwartzPsiBasis d' (shiftModeEquiv d' p) x) :=
    ((shiftModeEquiv d').summable_iff (f := fun j => schwartzJFun d' φ j * schwartzPsiBasis d' j x)).mpr hsum_j
  rw [hsum_prod.tsum_prod' (fun n => hsum_prod.comp_injective
    (show Function.Injective (fun q : (Fin (d' + 1) → ℤ) × Bool => (n, q)) from fun _ _ h => (Prod.mk.inj h).2))]
  simp_rw [schwartzR_schwartzJ_inner d' φ x]
  rw [tsum_mul_right, tsum_etaCube_eq_one, one_mul]

/-- Case d = d' + 1 for Schwartz space: retraction onto RapidSeq. -/
lemma evaluationsDetermineConvergence_schwartz_succ (d' : ℕ) :
    OMA.S_mo_202581.evaluationsDetermineConvergence
      (𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ))
      (OMA.S_mo_202581.RealTemperedDistribution (d' + 1))
      (fun φ u => u φ) := by
  let R := schwartzR d'
  let J := schwartzJ d'
  let Rstar : OMA.S_mo_202581.RealTemperedDistribution (d' + 1) → RapidDual :=
    fun u => (R.precomp ℝ) u
  let Jstar : RapidDual → OMA.S_mo_202581.RealTemperedDistribution (d' + 1) :=
    fun v => (J.precomp ℝ) v
  refine evaluationsDetermineConvergence_of_retract
    (Test₁ := 𝓢(OMA.S_mo_202581.Point (d' + 1), ℝ))
    (Dual₁ := OMA.S_mo_202581.RealTemperedDistribution (d' + 1))
    (Test₂ := RapidSeq) (Dual₂ := RapidDual)
    (eval₁ := fun φ u => u φ) (eval₂ := fun a v => v a)
    evaluationsDetermineConvergence_rapidDual
    (fun φ => continuous_eval_const φ) (fun a => continuous_eval_const a)
    Rstar Jstar (R.precomp ℝ).continuous (J.precomp ℝ).continuous
    (fun u => by ext φ; exact congrArg u (schwartzR_schwartzJ d' φ))
    (fun a => ⟨R a, fun _ => rfl⟩)

/-- Part 1 of main theorem: evaluations determine weak convergence on S'(Point d) for all d. -/
lemma evaluationsDetermineConvergence_schwartz (d : ℕ) :
    OMA.S_mo_202581.evaluationsDetermineConvergence
      (𝓢(OMA.S_mo_202581.Point d, ℝ)) (OMA.S_mo_202581.RealTemperedDistribution d)
      (fun φ u => u φ) := by
  cases d with
  | zero => exact evaluationsDetermineConvergence_schwartz_zero
  | succ d' => exact evaluationsDetermineConvergence_schwartz_succ d'

/-! ### Stage 4A: Edge cases, compact exhaustion, smooth partition of unity, and uniform compact support -/

/-- Edge case U = ∅: D'(∅, R) is a subsingleton, so weak convergence is trivial. -/
lemma evaluationsDetermineConvergence_dist_empty (d : ℕ) (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    (hU : (U : Set (OMA.S_mo_202581.Point d)) = ∅) :
    OMA.S_mo_202581.evaluationsDetermineConvergence (𝓓(U, ℝ)) (𝓓'(U, ℝ)) (fun φ u => u φ) := by
  have hsub_test : ∀ φ : 𝓓(U, ℝ), φ = 0 := by
    intro φ
    refine TestFunction.ext fun x => ?_
    by_contra hne
    have hmem : x ∈ (U : Set (OMA.S_mo_202581.Point d)) :=
      φ.tsupport_subset (subset_closure hne)
    rw [hU] at hmem
    exact hmem
  have hsub_dual : ∀ u : 𝓓'(U, ℝ), u = 0 := by
    intro u
    ext φ
    rw [hsub_test φ, map_zero, ContinuousLinearMap.zero_apply]
  intro laws law
  letI : MeasurableSpace (𝓓'(U, ℝ)) := borel (𝓓'(U, ℝ))
  haveI : BorelSpace (𝓓'(U, ℝ)) := ⟨rfl⟩
  constructor
  · intro _ h
    have hconst : ∀ (μ : ProbabilityMeasure (𝓓'(U, ℝ))),
        ∫ u, h u ∂(μ : Measure (𝓓'(U, ℝ))) = h 0 := by
      intro μ
      have heq : (fun u : 𝓓'(U, ℝ) => h u) = fun _ => h 0 := by
        ext u; rw [hsub_dual u]
      rw [heq, integral_const, smul_eq_mul]
      simp [Measure.real, measure_univ]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · intro hweak φ h
    exact hweak (h.compContinuous ⟨fun u => u φ, continuous_eval_const φ⟩)

/-- Helper: any compact subset of RapidSeq is von Neumann bounded. -/
lemma RapidSeq.isVonNBounded_of_isCompact {K : Set RapidSeq} (hK : IsCompact K) :
    Bornology.IsVonNBounded ℝ K := by
  rw [RapidSeq.withSeminorms_rapid.isVonNBounded_iff_seminorm_bounded]
  intro k
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (RapidSeq.continuous_snVal k).continuousOn
  refine ⟨max M 0 + 1, by positivity, fun a ha => ?_⟩
  simp only [RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply]
  have h1 := hM a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (RapidSeq.snVal_nonneg k a)] at h1
  have h2 := h1.trans (le_max_left M 0)
  linarith

/-- Helper: closure of a von Neumann bounded set in RapidSeq is compact (Montel property). -/
lemma RapidSeq.isCompact_closure_of_isVonNBounded {S : Set RapidSeq} (hS : Bornology.IsVonNBounded ℝ S) :
    IsCompact (closure S) := by
  refine RapidSeq.isCompact_of_isClosed_isVonNBounded isClosed_closure ?_
  rw [RapidSeq.withSeminorms_rapid.isVonNBounded_iff_seminorm_bounded] at hS ⊢
  intro k
  obtain ⟨M, hMpos, hM⟩ := hS k
  refine ⟨M + 1, by linarith, fun a ha => ?_⟩
  have hclosed : IsClosed { b : RapidSeq | RapidSeq.snVal k b ≤ M } :=
    isClosed_le (RapidSeq.continuous_snVal k) continuous_const
  have hle : RapidSeq.snVal k a ≤ M := closure_minimal (fun b hb => (hM b hb).le) hclosed ha
  change RapidSeq.snVal k a < M + 1
  linarith

/-- Helper: precomposition by R : RapidSeq ->L[R] D(U, R) is continuous from D'(U, R) to RapidDual. -/
lemma continuous_precomp_rapidDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} (R : RapidSeq →L[ℝ] 𝓓(U, ℝ)) :
    Continuous (fun u : 𝓓'(U, ℝ) => (u : 𝓓(U, ℝ) →L[ℝ] ℝ).comp R) := by
  let f : 𝓓'(U, ℝ) →+ RapidDual :=
    { toFun := fun u => (u : 𝓓(U, ℝ) →L[ℝ] ℝ).comp R
      map_zero' := by ext a; rfl
      map_add' := fun u v => by ext a; rfl }
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro W hW
  rw [(ContinuousLinearMap.hasBasis_nhds_zero (σ := RingHom.id ℝ) (F := ℝ) (E := RapidSeq)).mem_iff] at hW
  obtain ⟨⟨S, V⟩, ⟨hS_bdd, hV_nhds⟩, hSV_sub⟩ := hW
  have hK : IsCompact (R '' closure S) := (RapidSeq.isCompact_closure_of_isVonNBounded hS_bdd).image R.continuous
  have hmem : { u : 𝓓'(U, ℝ) | ∀ φ ∈ R '' closure S, u φ ∈ V } ∈ 𝓝 (0 : 𝓓'(U, ℝ)) :=
    (CompactConvergenceCLM.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := 𝓓(U, ℝ)) (F := ℝ)).mem_of_mem
      (i := (R '' closure S, V)) ⟨hK, hV_nhds⟩
  refine Filter.mem_of_superset hmem fun u hu => hSV_sub ?_
  intro a ha
  exact hu (R a) ⟨a, subset_closure ha, rfl⟩

/-- Edge case d = 0 with nonempty U: U = univ and D'(U, R) retracts to RapidDual. -/
lemma evaluationsDetermineConvergence_dist_zero_nonempty
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point 0))
    (hU : (U : Set (OMA.S_mo_202581.Point 0)).Nonempty) :
    OMA.S_mo_202581.evaluationsDetermineConvergence (𝓓(U, ℝ)) (𝓓'(U, ℝ)) (fun φ u => u φ) := by
  have h0U : (0 : OMA.S_mo_202581.Point 0) ∈ (U : Set (OMA.S_mo_202581.Point 0)) := by
    obtain ⟨x, hx⟩ := hU
    rwa [Subsingleton.elim x 0] at hx
  have hU_univ : (U : Set (OMA.S_mo_202581.Point 0)) = Set.univ := by
    ext x; simp [Subsingleton.elim x 0, h0U]
  let K0 : TopologicalSpace.Compacts (OMA.S_mo_202581.Point 0) := ⟨Set.univ, isCompact_univ⟩
  have hK0_sub : (K0 : Set (OMA.S_mo_202581.Point 0)) ⊆ U := by
    rw [hU_univ]
    exact Set.subset_univ _
  let J : 𝓓(U, ℝ) →L[ℝ] RapidSeq :=
    TestFunction.mkCLM ℝ (fun φ => (φ 0) • RapidSeq.basisVec 0)
      (fun φ ψ => by
        refine RapidSeq.ext fun j => ?_
        change (φ 0 + ψ 0) * (RapidSeq.basisVec 0).val j =
          φ 0 * (RapidSeq.basisVec 0).val j + ψ 0 * (RapidSeq.basisVec 0).val j
        ring)
      (fun c φ => by
        refine RapidSeq.ext fun j => ?_
        change (c * φ 0) * (RapidSeq.basisVec 0).val j = c * (φ 0 * (RapidSeq.basisVec 0).val j)
        ring)
      (fun K hKU => by
        have hev : Continuous (fun f : 𝓓_{K}(OMA.S_mo_202581.Point 0, ℝ) =>
            (TestFunction.ofSupportedIn hKU f) 0) :=
          (continuous_eval_const (0 : OMA.S_mo_202581.Point 0)).comp
            (TestFunction.continuous_ofSupportedIn hKU)
        exact hev.smul continuous_const)
  let mk0 : ℝ → 𝓓_{K0}(OMA.S_mo_202581.Point 0, ℝ) := fun c =>
    ContDiffMapSupportedIn.of_support_subset (contDiff_const (c := c)) (Set.subset_univ _)
  let RlmK : RapidSeq →ₗ[ℝ] 𝓓_{K0}(OMA.S_mo_202581.Point 0, ℝ) :=
    { toFun := fun a => mk0 (a.val 0)
      map_add' := fun a b => by ext x; rfl
      map_smul' := fun c a => by ext x; rfl }
  have hRlmK_cont : Continuous RlmK := by
    refine WithSeminorms.continuous_of_isBounded RapidSeq.withSeminorms_rapid
      (ContDiffMapSupportedIn.withSeminorms ℝ (OMA.S_mo_202581.Point 0) ℝ ⊤ K0) RlmK fun i => ?_
    refine ⟨{0}, 1, fun a => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.smul_apply, one_smul, Seminorm.comp_apply,
      RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply]
    rw [ContDiffMapSupportedIn.seminorm_le_iff (𝕜 := ℝ) (RapidSeq.snVal_nonneg 0 a)]
    intro _ x _
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖a.val 0‖ ≤ RapidSeq.snVal 0 a
      rw [Real.norm_eq_abs]
      have h0 := RapidSeq.term_le_snVal 0 a 0
      simpa using h0
    | succ i =>
      change ‖iteratedFDeriv ℝ (i + 1) (fun _ : OMA.S_mo_202581.Point 0 => a.val 0) x‖ ≤ _
      simp [iteratedFDeriv_succ_const, RapidSeq.snVal_nonneg]
  let R : RapidSeq →L[ℝ] 𝓓(U, ℝ) :=
    (TestFunction.ofSupportedInCLM ℝ hK0_sub).comp ⟨RlmK, hRlmK_cont⟩
  have hretract : ∀ φ : 𝓓(U, ℝ), R (J φ) = φ := by
    intro φ
    refine TestFunction.ext fun x => ?_
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    change φ 0 * (RapidSeq.basisVec 0).val 0 = φ 0
    simp [RapidSeq.basisVec]
  let Rstar : 𝓓'(U, ℝ) → RapidDual := fun u => (u : 𝓓(U, ℝ) →L[ℝ] ℝ).comp R
  let Jstar : RapidDual → 𝓓'(U, ℝ) := fun v => v.comp J
  have hJstar_cont : Continuous Jstar := by
    let f : RapidDual →+ 𝓓'(U, ℝ) :=
      { toFun := Jstar
        map_zero' := by ext φ; rfl
        map_add' := fun u v => by ext φ; rfl }
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro W hW
    rw [(CompactConvergenceCLM.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := 𝓓(U, ℝ)) (F := ℝ)).mem_iff] at hW
    obtain ⟨⟨C, V⟩, ⟨hC_comp, hV_nhds⟩, hCV_sub⟩ := hW
    have hJC_bdd : Bornology.IsVonNBounded ℝ (J '' C) :=
      RapidSeq.isVonNBounded_of_isCompact (hC_comp.image J.continuous)
    have hmem : { v : RapidDual | ∀ a ∈ J '' C, v a ∈ V } ∈ 𝓝 (0 : RapidDual) :=
      (ContinuousLinearMap.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := RapidSeq) (F := ℝ)).mem_of_mem
        (i := (J '' C, V)) ⟨hJC_bdd, hV_nhds⟩
    refine Filter.mem_of_superset hmem fun v hv => hCV_sub ?_
    intro φ hφ
    exact hv (J φ) ⟨φ, hφ, rfl⟩
  refine evaluationsDetermineConvergence_of_retract
    (Test₁ := 𝓓(U, ℝ)) (Dual₁ := 𝓓'(U, ℝ)) (Test₂ := RapidSeq) (Dual₂ := RapidDual)
    (eval₁ := fun φ u => u φ) (eval₂ := fun a v => v a)
    evaluationsDetermineConvergence_rapidDual
    (fun φ => continuous_eval_const φ) (fun a => continuous_eval_const a)
    Rstar Jstar (continuous_precomp_rapidDual R) hJstar_cont
    (fun u => by ext φ; exact congrArg u (hretract φ))
    (fun a => ⟨R a, fun _ => rfl⟩)

/-- Compact exhaustion of a nonempty open set U in Point d. -/
def exhaustSet {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    Set (OMA.S_mo_202581.Point d) :=
  open Classical in
  if (U : Set (OMA.S_mo_202581.Point d))ᶜ.Nonempty then
    Metric.closedBall 0 ((r : ℝ) + 1) ∩
      { x | (1 : ℝ) / ((r : ℝ) + 1) ≤ Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ }
  else
    Metric.closedBall 0 ((r : ℝ) + 1)

lemma isCompact_exhaustSet {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    IsCompact (exhaustSet U r) := by
  unfold exhaustSet
  split_ifs
  · exact (isCompact_closedBall (0 : OMA.S_mo_202581.Point d) ((r : ℝ) + 1)).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  · exact isCompact_closedBall 0 ((r : ℝ) + 1)

def exhaustK {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    TopologicalSpace.Compacts (OMA.S_mo_202581.Point d) :=
  ⟨exhaustSet U r, isCompact_exhaustSet U r⟩

lemma exhaustK_subset_U {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    (exhaustK U r : Set (OMA.S_mo_202581.Point d)) ⊆ U := by
  intro x hx
  change x ∈ exhaustSet U r at hx
  unfold exhaustSet at hx
  split_ifs at hx with hne
  · by_contra hxU
    have h0 : Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ = 0 :=
      Metric.infDist_zero_of_mem hxU
    have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have hx2 : (1 : ℝ) / ((r : ℝ) + 1) ≤ Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ := hx.2
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    rw [hne]; trivial

lemma exhaustK_subset_closedBall {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    (exhaustK U r : Set (OMA.S_mo_202581.Point d)) ⊆ Metric.closedBall 0 ((r : ℝ) + 1) := by
  intro x hx
  change x ∈ exhaustSet U r at hx
  unfold exhaustSet at hx
  split_ifs at hx
  · exact hx.1
  · exact hx

lemma exhaustK_subset_interior_succ {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    (exhaustK U r : Set (OMA.S_mo_202581.Point d)) ⊆ interior (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point d)) := by
  classical
  let V : Set (OMA.S_mo_202581.Point d) :=
    if (U : Set (OMA.S_mo_202581.Point d))ᶜ.Nonempty then
      Metric.ball 0 ((r : ℝ) + 2) ∩
        { x | (1 : ℝ) / ((r : ℝ) + 2) < Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ }
    else
      Metric.ball 0 ((r : ℝ) + 2)
  have hV_open : IsOpen V := by
    dsimp only [V]
    split_ifs
    · exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))
    · exact Metric.isOpen_ball
  have hKV : (exhaustK U r : Set (OMA.S_mo_202581.Point d)) ⊆ V := by
    intro x hx
    change x ∈ exhaustSet U r at hx
    dsimp only [V]; unfold exhaustSet at hx
    split_ifs at hx ⊢
    · rcases hx with ⟨hx1, hx2⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx1; linarith
      · change (1 : ℝ) / ((r : ℝ) + 2) < Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ
        change (1 : ℝ) / ((r : ℝ) + 1) ≤ Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ at hx2
        have hlt : (1 : ℝ) / ((r : ℝ) + 2) < 1 / ((r : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact lt_of_lt_of_le hlt hx2
    · rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; linarith
  have hVK1 : V ⊆ (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point d)) := by
    intro x hx
    change x ∈ exhaustSet U (r + 1)
    dsimp only [V] at hx; unfold exhaustSet
    split_ifs at hx ⊢
    · rcases hx with ⟨hx1, hx2⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx1; push_cast; linarith
      · change (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) ≤ Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ
        change (1 : ℝ) / ((r : ℝ) + 2) < Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ at hx2
        push_cast
        have h2 : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
        rw [h2]
        exact hx2.le
    · rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx; push_cast; linarith
  exact hKV.trans (interior_maximal hVK1 hV_open)

lemma exhaustK_mono {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) {r s : ℕ} (hrs : r ≤ s) :
    (exhaustK U r : Set (OMA.S_mo_202581.Point d)) ⊆ (exhaustK U s : Set (OMA.S_mo_202581.Point d)) := by
  induction hrs with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans ((exhaustK_subset_interior_succ U _).trans interior_subset)

lemma iUnion_interior_exhaustK {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) :
    (⋃ r : ℕ, interior (exhaustK U r : Set (OMA.S_mo_202581.Point d))) = (U : Set (OMA.S_mo_202581.Point d)) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨r, hr⟩
    exact exhaustK_subset_U U r (interior_subset hr)
  · intro hx
    by_cases hne : (U : Set (OMA.S_mo_202581.Point d))ᶜ.Nonempty
    · have hdpos : 0 < Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ :=
        (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
      obtain ⟨r, hr⟩ := exists_nat_gt (max ‖x‖ (1 / Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ))
      have hr1 : ‖x‖ < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
      have hr2 : 1 / Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ < (r : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hr
      have hxK : x ∈ (exhaustK U r : Set (OMA.S_mo_202581.Point d)) := by
        change x ∈ exhaustSet U r
        unfold exhaustSet
        rw [if_pos hne]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]; linarith
        · change (1 : ℝ) / ((r : ℝ) + 1) ≤ Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ
          have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          rw [div_le_iff₀ hpos]
          have h1 : 1 < Metric.infDist x (U : Set (OMA.S_mo_202581.Point d))ᶜ * (r : ℝ) := by
            rwa [div_lt_iff₀ hdpos, mul_comm] at hr2
          nlinarith
      exact ⟨r + 1, exhaustK_subset_interior_succ U r hxK⟩
    · obtain ⟨r, hr⟩ := exists_nat_gt ‖x‖
      have hxK : x ∈ (exhaustK U r : Set (OMA.S_mo_202581.Point d)) := by
        change x ∈ exhaustSet U r
        unfold exhaustSet
        rw [if_neg hne, Metric.mem_closedBall, dist_zero_right]
        linarith
      exact ⟨r + 1, exhaustK_subset_interior_succ U r hxK⟩

lemma exists_subset_exhaustK_of_isCompact {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    {K : Set (OMA.S_mo_202581.Point d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ N : ℕ, K ⊆ (exhaustK U N : Set (OMA.S_mo_202581.Point d)) := by
  have hcov : K ⊆ ⋃ r : ℕ, interior (exhaustK U r : Set (OMA.S_mo_202581.Point d)) := by
    rw [iUnion_interior_exhaustK]; exact hKU
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun r : ℕ => interior (exhaustK U r : Set (OMA.S_mo_202581.Point d)))
    (fun _ => isOpen_interior) hcov
  let N : ℕ := F.sup id
  refine ⟨N, fun x hx => ?_⟩
  have hmem := hF hx
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨r, hrF, hxr⟩ := hmem
  have hrN : r ≤ N := Finset.le_sup (f := id) hrF
  exact exhaustK_mono U hrN (interior_subset hxr)

/-- Smooth cutoff chi = 1 on K and tsupport chi ⊆ interior K'. -/
lemma exists_smooth_cutoff_between {d : ℕ} {K K' : Set (OMA.S_mo_202581.Point d)}
    (hK : IsCompact K) (hKK' : K ⊆ interior K') :
    ∃ χ : OMA.S_mo_202581.Point d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x ∈ K, χ x = 1) ∧
      tsupport χ ⊆ interior K' := by
  have hrad : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x (2 * δ) ⊆ interior K' := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (hKK' hx)
    refine ⟨ε / 3, by linarith, fun y hy => hball ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  choose δ hδ using fun x : K => hrad x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (δ x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩).1⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (δ x))
    (fun _ => Metric.isOpen_ball) hcov
  let bump : K → ContDiffBump (0 : OMA.S_mo_202581.Point d) := fun x =>
    ⟨δ x, 2 * δ x, (hδ x).1, by linarith [(hδ x).1]⟩
  let χ : OMA.S_mo_202581.Point d → ℝ := fun y =>
    1 - ∏ x ∈ F, (1 - (bump x) (y - x.1))
  refine ⟨χ, ?_, ?_, ?_⟩
  · refine contDiff_const.sub (contDiff_finset_prod_real fun x _ => ?_)
    exact contDiff_const.sub (((bump x).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))
  · intro y hy
    have hmem := hF hy
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x, hxF, hyx⟩ := hmem
    have hb1 : (bump x) (y - x.1) = 1 := by
      refine (bump x).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hyx
      exact hyx.le
    have hprod0 : ∏ z ∈ F, (1 - (bump z) (y - z.1)) = 0 :=
      Finset.prod_eq_zero hxF (by rw [hb1, sub_self])
    simp [χ, hprod0]
  · let C : Set (OMA.S_mo_202581.Point d) := ⋃ x ∈ F, Metric.closedBall x.1 (2 * δ x)
    have hC_closed : IsClosed C :=
      isClosed_biUnion_finset fun x _ => Metric.isClosed_closedBall
    have hC_sub : C ⊆ interior K' := by
      intro y hy
      simp only [C, Set.mem_iUnion] at hy
      obtain ⟨x, _, hyx⟩ := hy
      exact (hδ x).2 hyx
    have hsupp_sub : Function.support χ ⊆ C := by
      intro y hy
      by_contra hyC
      have hprod1 : ∏ x ∈ F, (1 - (bump x) (y - x.1)) = 1 := by
        refine Finset.prod_eq_one fun x hxF => ?_
        have hnot : y ∉ Metric.closedBall x.1 (2 * δ x) := fun h =>
          hyC (Set.mem_biUnion hxF h)
        rw [Metric.mem_closedBall, not_le] at hnot
        have hb0 : (bump x) (y - x.1) = 0 := by
          refine (bump x).zero_of_le_dist ?_
          rw [dist_zero_right, ← dist_eq_norm]
          exact hnot.le
        rw [hb0, sub_zero]
      exact hy (by simp [χ, hprod1])
    exact (closure_minimal hsupp_sub hC_closed).trans hC_sub

/-- Smooth partition of unity subordinate to the compact exhaustion of U. -/
def exhaustChi {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    OMA.S_mo_202581.Point d → ℝ :=
  Classical.choose (exists_smooth_cutoff_between (isCompact_exhaustSet U r) (exhaustK_subset_interior_succ U r))

lemma exhaustChi_contDiff {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (exhaustChi U r) :=
  (Classical.choose_spec (exists_smooth_cutoff_between (isCompact_exhaustSet U r)
    (exhaustK_subset_interior_succ U r))).1

lemma exhaustChi_eq_one {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ)
    {x : OMA.S_mo_202581.Point d} (hx : x ∈ (exhaustK U r : Set (OMA.S_mo_202581.Point d))) :
    exhaustChi U r x = 1 :=
  (Classical.choose_spec (exists_smooth_cutoff_between (isCompact_exhaustSet U r)
    (exhaustK_subset_interior_succ U r))).2.1 x hx

lemma exhaustChi_tsupport_subset {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    tsupport (exhaustChi U r) ⊆ (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point d)) :=
  (Classical.choose_spec (exists_smooth_cutoff_between (isCompact_exhaustSet U r)
    (exhaustK_subset_interior_succ U r))).2.2.trans interior_subset

def exhaustRho {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) :
    ℕ → OMA.S_mo_202581.Point d → ℝ
  | 0 => exhaustChi U 0
  | r + 1 => fun x => exhaustChi U (r + 1) x - exhaustChi U r x

lemma exhaustRho_contDiff {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (exhaustRho U r) := by
  cases r with
  | zero => exact exhaustChi_contDiff U 0
  | succ r => exact (exhaustChi_contDiff U (r + 1)).sub (exhaustChi_contDiff U r)

lemma exhaustRho_tsupport_subset {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) (r : ℕ) :
    tsupport (exhaustRho U r) ⊆ (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point d)) := by
  cases r with
  | zero => exact exhaustChi_tsupport_subset U 0
  | succ r =>
    have hsub : Function.support (exhaustRho U (r + 1)) ⊆
        (exhaustK U (r + 2) : Set (OMA.S_mo_202581.Point d)) := by
      intro x hx
      by_contra hxnot
      have h1 : x ∉ tsupport (exhaustChi U (r + 1)) := fun h =>
        hxnot (exhaustChi_tsupport_subset U (r + 1) h)
      have h2 : x ∉ tsupport (exhaustChi U r) := fun h =>
        hxnot (exhaustK_mono U (Nat.le_succ (r + 1)) (exhaustChi_tsupport_subset U r h))
      have hz1 : exhaustChi U (r + 1) x = 0 := image_eq_zero_of_notMem_tsupport h1
      have hz2 : exhaustChi U r x = 0 := image_eq_zero_of_notMem_tsupport h2
      exact hx (by simp [exhaustRho, hz1, hz2])
    exact closure_minimal hsub (isCompact_exhaustSet U (r + 2)).isClosed

lemma exhaustRho_eq_zero_of_gt {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    {N r : ℕ} (hr : N < r) {x : OMA.S_mo_202581.Point d}
    (hx : x ∈ (exhaustK U N : Set (OMA.S_mo_202581.Point d))) :
    exhaustRho U r x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hNk : N ≤ k := by omega
  have h1 : exhaustChi U (k + 1) x = 1 :=
    exhaustChi_eq_one U (k + 1) (exhaustK_mono U (hNk.trans (Nat.le_succ k)) hx)
  have h2 : exhaustChi U k x = 1 :=
    exhaustChi_eq_one U k (exhaustK_mono U hNk hx)
  simp [exhaustRho, h1, h2]

lemma sum_exhaustRho {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    (N : ℕ) (x : OMA.S_mo_202581.Point d) :
    ∑ r ∈ Finset.range (N + 1), exhaustRho U r x = exhaustChi U N x := by
  induction N with
  | zero => simp [exhaustRho]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp [exhaustRho]

lemma exhaustChi_succ_mul_exhaustRho {d : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    (r : ℕ) (x : OMA.S_mo_202581.Point d) :
    exhaustChi U (r + 1) x * exhaustRho U r x = exhaustRho U r x := by
  by_cases hx : x ∈ (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point d))
  · rw [exhaustChi_eq_one U (r + 1) hx, one_mul]
  · have hz : exhaustRho U r x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (exhaustRho_tsupport_subset U r h))
    rw [hz, mul_zero]

/-- Uniform compact support lemma: every compact subset C of D(U, R) is supported in some K_N. -/
lemma exists_tsupport_subset_of_isCompact {d : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    {C : Set 𝓓(U, ℝ)} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ φ ∈ C, tsupport (φ : OMA.S_mo_202581.Point d → ℝ) ⊆
      (exhaustK U N : Set (OMA.S_mo_202581.Point d)) := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ N : ℕ, ∃ φ ∈ C, ∃ x : OMA.S_mo_202581.Point d,
      x ∉ (exhaustK U N : Set (OMA.S_mo_202581.Point d)) ∧ φ x ≠ 0 := by
    intro N
    obtain ⟨φ, hφC, hφnot⟩ := hnot N
    refine ⟨φ, hφC, ?_⟩
    by_contra hall
    push Not at hall
    have hsupp : Function.support (φ : OMA.S_mo_202581.Point d → ℝ) ⊆
        (exhaustK U N : Set (OMA.S_mo_202581.Point d)) := by
      intro x hx
      by_contra hxnot
      exact hx (hall x hxnot)
    exact hφnot (closure_minimal hsupp (isCompact_exhaustSet U N).isClosed)
  -- Inductively build triples (m_k, φ_k, x_k) with m_k strictly increasing
  -- and tsupport φ_k ⊆ K_{m_{k+1}} and x_k ∉ K_{m_k} and φ_k(x_k) ≠ 0
  have hnext : ∀ (m : ℕ), ∃ (φ : 𝓓(U, ℝ)) (x : OMA.S_mo_202581.Point d) (m' : ℕ),
      φ ∈ C ∧ x ∉ (exhaustK U m : Set (OMA.S_mo_202581.Point d)) ∧ φ x ≠ 0 ∧
      m < m' ∧ tsupport (φ : OMA.S_mo_202581.Point d → ℝ) ⊆ (exhaustK U m' : Set (OMA.S_mo_202581.Point d)) := by
    intro m
    obtain ⟨φ, hφC, x, hxnot, hφx⟩ := hstep m
    obtain ⟨r, hr⟩ := exists_subset_exhaustK_of_isCompact U φ.hasCompactSupport φ.tsupport_subset
    refine ⟨φ, x, max (m + 1) r, hφC, hxnot, hφx, by omega,
      hr.trans (exhaustK_mono U (le_max_right _ _))⟩
  let nextM : ℕ → ℕ := fun m => (Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext m))))
  -- Build the sequence recursively on Nat
  let seq : ℕ → Σ' (_ : ℕ), 𝓓(U, ℝ) × OMA.S_mo_202581.Point d :=
    Nat.rec
      ⟨0, Classical.choose (hnext 0), Classical.choose (Classical.choose_spec (hnext 0))⟩
      (fun _ prev =>
        let m' := Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext prev.1)))
        ⟨m', Classical.choose (hnext m'), Classical.choose (Classical.choose_spec (hnext m'))⟩)
  let mSeq : ℕ → ℕ := fun k => (seq k).1
  let φSeq : ℕ → 𝓓(U, ℝ) := fun k => (seq k).2.1
  let xSeq : ℕ → OMA.S_mo_202581.Point d := fun k => (seq k).2.2
  have hspec_k : ∀ k : ℕ,
      φSeq k ∈ C ∧
      xSeq k ∉ (exhaustK U (mSeq k) : Set (OMA.S_mo_202581.Point d)) ∧
      φSeq k (xSeq k) ≠ 0 ∧
      mSeq k < mSeq (k + 1) ∧
      tsupport (φSeq k : OMA.S_mo_202581.Point d → ℝ) ⊆
        (exhaustK U (mSeq (k + 1)) : Set (OMA.S_mo_202581.Point d)) := by
    intro k
    have hφ_eq : φSeq k = Classical.choose (hnext (mSeq k)) := by cases k <;> rfl
    have hx_eq : xSeq k = Classical.choose (Classical.choose_spec (hnext (mSeq k))) := by
      cases k <;> rfl
    have hm_succ : mSeq (k + 1) =
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext (mSeq k)))) := rfl
    rw [hφ_eq, hx_eq, hm_succ]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnext (mSeq k))))
  have hm_strictMono : StrictMono mSeq := strictMono_nat_of_lt_succ fun k => (hspec_k k).2.2.2.1
  have hm_ge : ∀ k : ℕ, k ≤ mSeq k := hm_strictMono.id_le
  have hφ_zero_after : ∀ {k j : ℕ}, k < j → φSeq k (xSeq j) = 0 := by
    intro k j hkj
    have h1 : tsupport (φSeq k : OMA.S_mo_202581.Point d → ℝ) ⊆
        (exhaustK U (mSeq j) : Set (OMA.S_mo_202581.Point d)) :=
      (hspec_k k).2.2.2.2.trans (exhaustK_mono U (hm_strictMono.monotone (Nat.succ_le_of_lt hkj)))
    exact image_eq_zero_of_notMem_tsupport fun h => (hspec_k j).2.1 (h1 h)
  -- Strong recursion for coefficients c_k so ∑_{j <= k} c_j φ_k(x_j) = k + 1
  let c : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
    ((k : ℝ) + 1 - ∑ j : Fin k, rec j.1 j.2 * φSeq k (xSeq j.1)) / φSeq k (xSeq k)
  have hc_eq : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), c j * φSeq k (xSeq j)) = (k : ℝ) + 1 := by
    intro k
    rw [Finset.sum_range_succ]
    have hck : c k = ((k : ℝ) + 1 - ∑ j : Fin k, c j.1 * φSeq k (xSeq j.1)) / φSeq k (xSeq k) := by
      simpa [c] using WellFounded.fix_eq Nat.lt_wfRel.wf
        (fun k rec => ((k : ℝ) + 1 - ∑ j : Fin k, rec j.1 j.2 * φSeq k (xSeq j.1)) / φSeq k (xSeq k)) k
    have hsum_fin : ∑ j ∈ Finset.range k, c j * φSeq k (xSeq j) =
        ∑ j : Fin k, c j.1 * φSeq k (xSeq j.1) :=
      (Fin.sum_univ_eq_sum_range (fun j => c j * φSeq k (xSeq j)) k).symm
    rw [hck, hsum_fin, div_mul_cancel₀ _ (hspec_k k).2.2.1]
    ring
  -- For any compact L ⊆ U, xSeq j ∉ L for all large j
  have hfin_supp : ∀ (L : Set (OMA.S_mo_202581.Point d)), IsCompact L → L ⊆ U →
      ∃ M : ℕ, ∀ j ≥ M, xSeq j ∉ L := by
    intro L hL hLU
    obtain ⟨N, hLN⟩ := exists_subset_exhaustK_of_isCompact U hL hLU
    refine ⟨N, fun j hj hxL => (hspec_k j).2.1 ?_⟩
    exact exhaustK_mono U (hj.trans (hm_ge j)) (hLN hxL)
  -- Construct continuous linear functional T : D(U, R) ->L[R] R
  let Tfun : 𝓓(U, ℝ) → ℝ := fun φ => ∑' j : ℕ, c j * φ (xSeq j)
  have hTfun_eq_sum : ∀ (φ : 𝓓(U, ℝ)) (M : ℕ),
      (∀ j ≥ M, xSeq j ∉ tsupport (φ : OMA.S_mo_202581.Point d → ℝ)) →
      Tfun φ = ∑ j ∈ Finset.range M, c j * φ (xSeq j) := by
    intro φ M hM
    refine tsum_eq_sum fun j hj => ?_
    have hjM : M ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj)
    rw [image_eq_zero_of_notMem_tsupport (hM j hjM), mul_zero]
  let T : 𝓓(U, ℝ) →L[ℝ] ℝ :=
    TestFunction.mkCLM ℝ Tfun
      (fun φ ψ => by
        obtain ⟨M, hM⟩ := hfin_supp (tsupport (φ : OMA.S_mo_202581.Point d → ℝ) ∪
            tsupport (ψ : OMA.S_mo_202581.Point d → ℝ))
          (φ.hasCompactSupport.union ψ.hasCompactSupport)
          (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)
        have hMφ : ∀ j ≥ M, xSeq j ∉ tsupport (φ : OMA.S_mo_202581.Point d → ℝ) :=
          fun j hj h => hM j hj (Or.inl h)
        have hMψ : ∀ j ≥ M, xSeq j ∉ tsupport (ψ : OMA.S_mo_202581.Point d → ℝ) :=
          fun j hj h => hM j hj (Or.inr h)
        have hMsum : ∀ j ≥ M, xSeq j ∉ tsupport ((φ + ψ : 𝓓(U, ℝ)) : OMA.S_mo_202581.Point d → ℝ) :=
          fun j hj h => hM j hj (tsupport_add _ _ h)
        rw [hTfun_eq_sum (φ + ψ) M hMsum, hTfun_eq_sum φ M hMφ, hTfun_eq_sum ψ M hMψ,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_add])
      (fun a φ => by
        obtain ⟨M, hM⟩ := hfin_supp (tsupport (φ : OMA.S_mo_202581.Point d → ℝ))
          φ.hasCompactSupport φ.tsupport_subset
        have hMa : ∀ j ≥ M, xSeq j ∉ tsupport ((a • φ : 𝓓(U, ℝ)) : OMA.S_mo_202581.Point d → ℝ) :=
          fun j hj h => hM j hj (tsupport_smul_subset_right
            (fun _ : OMA.S_mo_202581.Point d => a) (φ : OMA.S_mo_202581.Point d → ℝ) h)
        rw [hTfun_eq_sum (a • φ) M hMa, hTfun_eq_sum φ M hM, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]; ring)
      (fun L hLU => by
        obtain ⟨M, hM⟩ := hfin_supp L L.isCompact hLU
        have heq : (Tfun ∘ TestFunction.ofSupportedIn hLU) =
            fun f : 𝓓_{L}(OMA.S_mo_202581.Point d, ℝ) =>
              ∑ j ∈ Finset.range M, c j * (TestFunction.ofSupportedIn hLU f) (xSeq j) := by
          ext f
          refine hTfun_eq_sum (TestFunction.ofSupportedIn hLU f) M fun j hj hmem => ?_
          exact hM j hj (f.tsupport_subset hmem)
        rw [heq]
        refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
        exact (continuous_eval_const (xSeq j)).comp (TestFunction.continuous_ofSupportedIn hLU))
  -- Contradiction: T '' C is compact hence bounded above, while T (φSeq k) = k + 1
  obtain ⟨B, hB⟩ := (hC.image T.continuous).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hTk : T (φSeq k) = (k : ℝ) + 1 := by
    change ∑' j : ℕ, c j * φSeq k (xSeq j) = (k : ℝ) + 1
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · exact hc_eq k
    · intro j hj
      have hkj : k < j := by
        have : ¬ j < k + 1 := by simpa [Finset.mem_range] using hj
        omega
      rw [hφ_zero_after hkj, mul_zero]
  have hle : T (φSeq k) ≤ B := hB ⟨φSeq k, (hspec_k k).1, rfl⟩
  linarith

/-! ### Stage 4B: Piecewise cube Fourier retraction for D'(U, R) and final assembly -/

def distScaleL (r : ℕ) : ℝ := 2 * ((r : ℝ) + 4)

lemma distScaleL_pos (r : ℕ) : 0 < distScaleL r := by
  unfold distScaleL; positivity

lemma distScaleL_inv_lt {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) {x : OMA.S_mo_202581.Point (d' + 1)}
    (hx : x ∈ (exhaustK U (r + 2) : Set (OMA.S_mo_202581.Point (d' + 1))))
    (i : Fin (d' + 1)) :
    |(distScaleL r)⁻¹ * EuclideanSpace.equiv (Fin (d' + 1)) ℝ x i| < 1 := by
  have hL : 0 < distScaleL r := distScaleL_pos r
  have hxball : x ∈ Metric.closedBall (0 : OMA.S_mo_202581.Point (d' + 1)) (((r + 2 : ℕ) : ℝ) + 1) :=
    exhaustK_subset_closedBall U (r + 2) hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxball
  have hcoord : |EuclideanSpace.equiv (Fin (d' + 1)) ℝ x i| ≤ ((r : ℝ) + 3) := by
    have h1 := point_coord_le_norm d' x i
    push_cast at hxball
    linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL, mul_one]
  unfold distScaleL
  linarith

lemma exists_bound_iteratedFDeriv_exhaust {d : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d))
    {f : OMA.S_mo_202581.Point d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set (OMA.S_mo_202581.Point d)} (hK : IsCompact K) (hsupp : tsupport f ⊆ K) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : OMA.S_mo_202581.Point d, ‖iteratedFDeriv ℝ s f x‖ ≤ C := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hM x hx).trans (le_max_left _ _)
  · have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev s).eq_of_nhds, iteratedFDeriv_zero_fun,
      Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- Localized rescaled piece of a test function φ on [-1, 1]^(d' + 1). -/
def distPiece {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) (x : Fin (d' + 1) → ℝ) : ℝ :=
  let y := (EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm (distScaleL r • x)
  exhaustRho U r y * φ y

lemma distPiece_zero_of_out {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) (x : Fin (d' + 1) → ℝ)
    (hx : ∃ i : Fin (d' + 1), (7 / 8 : ℝ) < |x i|) :
    distPiece U r φ x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let y := (EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm (distScaleL r • x)
  have hnotK : y ∉ (exhaustK U (r + 1) : Set (OMA.S_mo_202581.Point (d' + 1))) := by
    intro hyK
    have hball := exhaustK_subset_closedBall U (r + 1) hyK
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord := point_coord_le_norm d' y i
    have hyi : EuclideanSpace.equiv (Fin (d' + 1)) ℝ y i = distScaleL r * x i := by
      simp [y]
    rw [hyi, abs_mul, abs_of_pos (distScaleL_pos r)] at hcoord
    have hL : distScaleL r = 2 * ((r : ℝ) + 4) := rfl
    push_cast at hball
    nlinarith
  have hrho0 : exhaustRho U r y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hnotK (exhaustRho_tsupport_subset U r h)
  change exhaustRho U r y * φ y = 0
  rw [hrho0, zero_mul]

def distJFun {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) (j : ℕ) : ℝ :=
  let p := (modeEquiv d').symm j
  let c := cubeFourierCoeff (d' + 1) (fun x => (distPiece U r φ x : ℂ)) p.1
  if p.2 then -c.im else c.re

lemma distJFun_bound_on_compact {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (K : TopologicalSpace.Compacts (OMA.S_mo_202581.Point (d' + 1)))
    (hKU : (K : Set (OMA.S_mo_202581.Point (d' + 1))) ⊆ U) (k : ℕ) :
    ∃ (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓓_{K}(OMA.S_mo_202581.Point (d' + 1), ℝ)) (j : ℕ),
        ((j : ℝ) + 1) ^ k * |distJFun U r (TestFunction.ofSupportedIn hKU f) j| ≤
          C * ((Finset.range ((2 ^ d') * k + 1)).sup
            (ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ ⊤ K)) f := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let Scl : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d :=
    (eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d).comp
      (distScaleL r • ContinuousLinearMap.id ℝ (Fin d → ℝ))
  let P : ℕ := (2 ^ d') * k
  choose Crho hCrho_nn hCrho using fun s =>
    exists_bound_iteratedFDeriv_exhaust U (exhaustRho_contDiff U r)
      (isCompact_exhaustSet U (r + 1)) (exhaustRho_tsupport_subset U r) s
  let Csum : ℝ := ∑ s ∈ Finset.range (P + 1), (P.choose s : ℝ) * Crho s
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun s _ => by have := hCrho_nn s; positivity
  let Cscale : ℝ := max 1 (‖Scl‖ ^ P)
  have hCscale_nn : 0 ≤ Cscale := le_trans zero_le_one (le_max_left _ _)
  let Cpair : ℝ := (2 * (2 : ℝ) ^ (2 ^ d')) ^ k
  let Cfour : ℝ := (2 * (d : ℝ) + 2) ^ P
  have hCmax_nn : 0 ≤ max (Crho 0) (Csum * Cscale) :=
    le_trans (mul_nonneg hCsum_nn hCscale_nn) (le_max_right _ _)
  let Ctot : ℝ := Cpair * Cfour * max (Crho 0) (Csum * Cscale)
  refine ⟨Ctot, by positivity, fun f j => ?_⟩
  let φ : 𝓓(U, ℝ) := TestFunction.ofSupportedIn hKU f
  set p := (modeEquiv d').symm j
  let m := p.1
  let b := p.2
  have hjeq : modeEquiv d' p = j := (modeEquiv d').apply_symm_apply j
  let Nm : ℝ := ∑ i : Fin d, ((m i).natAbs : ℝ)
  have hNm_nn : 0 ≤ Nm := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hj_le : ((j : ℝ) + 1) ^ k ≤ Cpair * (1 + Nm) ^ P := by
    have hnat := modeEquiv_add_one_le d' p
    rw [hjeq] at hnat
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ (2 * (2 * (∑ i : Fin d, (p.1 i).natAbs) + 2) ^ (2 ^ d') : ℕ) :=
      Nat.cast_le.mpr hnat
    push_cast at h1
    have h2 : 2 * Nm + 2 = 2 * (1 + Nm) := by ring
    have hreal : (j : ℝ) + 1 ≤ (2 * (2 : ℝ) ^ (2 ^ d')) * (1 + Nm) ^ (2 ^ d') := by
      have h1' : (j : ℝ) + 1 ≤ 2 * (2 * (1 + Nm)) ^ (2 ^ d') := by
        simpa only [Nm, m, h2] using h1
      rwa [mul_pow, ← mul_assoc] at h1'
    calc ((j : ℝ) + 1) ^ k
        ≤ ((2 * (2 : ℝ) ^ (2 ^ d')) * (1 + Nm) ^ (2 ^ d')) ^ k :=
          pow_le_pow_left₀ (by positivity) hreal k
      _ = Cpair * (1 + Nm) ^ P := by rw [mul_pow, ← pow_mul]
  have hJ_le_norm : |distJFun U r φ j| ≤ ‖cubeFourierCoeff d (fun x => (distPiece U r φ x : ℂ)) m‖ := by
    change |if b then -(cubeFourierCoeff d (fun x => (distPiece U r φ x : ℂ)) m).im
      else (cubeFourierCoeff d (fun x => (distPiece U r φ x : ℂ)) m).re| ≤ _
    cases b
    · simpa using Complex.abs_re_le_norm _
    · simpa using Complex.abs_im_le_norm _
  let Q := ((Finset.range (P + 1)).sup
    (ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point d) ℝ ⊤ K)) f
  have hQ_nn : 0 ≤ Q := apply_nonneg _ _
  have hQ_le : ∀ s ≤ P, ∀ y : OMA.S_mo_202581.Point d, ‖iteratedFDeriv ℝ s f y‖ ≤ Q := by
    intro s hs y
    have hmem : s ∈ Finset.range (P + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
    have hle : ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point d) ℝ ⊤ K s f ≤ Q :=
      Seminorm.le_def.mp (Finset.le_sup
        (f := ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point d) ℝ ⊤ K) hmem) f
    by_cases hy : y ∈ (K : Set (OMA.S_mo_202581.Point d))
    · exact ((ContDiffMapSupportedIn.seminorm_le_iff (𝕜 := ℝ) hQ_nn s f).mp hle) le_top y hy
    · simp [f.iteratedFDeriv_zero_on_compl hy, hQ_nn]
  have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : OMA.S_mo_202581.Point d => exhaustRho U r y * φ y) :=
    (exhaustRho_contDiff U r).mul φ.contDiff
  have hpiece_eq : distPiece U r φ = (fun y => exhaustRho U r y * φ y) ∘ Scl := rfl
  have hpiece_cd : ContDiff ℝ (⊤ : ℕ∞) (distPiece U r φ) := by
    rw [hpiece_eq]; exact hprod_cd.comp Scl.contDiff
  have hpieceC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ => (distPiece U r φ x : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hpiece_cd
  have hpieceC_supp : ∀ x : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |x i|) → (distPiece U r φ x : ℂ) = 0 :=
    fun x hx => by simp [distPiece_zero_of_out U r φ x hx]
  let M : ℝ := max (Crho 0) (Csum * Cscale) * Q
  have hM_nn : 0 ≤ M := mul_nonneg hCmax_nn hQ_nn
  have h0_M : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ‖(distPiece U r φ x : ℂ)‖ ≤ M := by
    intro x _
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |exhaustRho U r (Scl x) * f (Scl x)| ≤ M
    rw [abs_mul]
    have h1 : |exhaustRho U r (Scl x)| ≤ Crho 0 := by
      have := hCrho 0 (Scl x); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have h2 : |f (Scl x)| ≤ Q := by
      have := hQ_le 0 (Nat.zero_le P) (Scl x); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    calc |exhaustRho U r (Scl x)| * |f (Scl x)|
        ≤ Crho 0 * Q := mul_le_mul h1 h2 (abs_nonneg _) (hCrho_nn 0)
      _ ≤ max (Crho 0) (Csum * Cscale) * Q := by gcongr; exact le_max_left _ _
  have hP_M : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      ‖iteratedFDeriv ℝ P (fun z => (distPiece U r φ z : ℂ)) x‖ ≤ M := by
    intro x _
    have hle1 := norm_iteratedFDeriv_ofReal_comp hpiece_cd P x
    have hle2 : ‖iteratedFDeriv ℝ P (distPiece U r φ) x‖ ≤
        ‖iteratedFDeriv ℝ P (fun y => exhaustRho U r y * φ y) (Scl x)‖ * ‖Scl‖ ^ P := by
      rw [hpiece_eq]
      exact norm_iteratedFDeriv_comp_clm_le hprod_cd Scl P x
    have hleib := norm_iteratedFDeriv_mul_le (n := P) (exhaustRho_contDiff U r) φ.contDiff (Scl x)
      (WithTop.coe_le_coe.mpr le_top)
    have hprod_bd : ‖iteratedFDeriv ℝ P (fun y => exhaustRho U r y * φ y) (Scl x)‖ ≤ Csum * Q := by
      refine hleib.trans ?_
      simp only [Csum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := hCrho s (Scl x)
      have h2 : ‖iteratedFDeriv ℝ (P - s) φ (Scl x)‖ ≤ Q := hQ_le (P - s) (Nat.sub_le P s) (Scl x)
      have hcs_nn := hCrho_nn s
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hcs_nn)
    have h3 : ‖iteratedFDeriv ℝ P (distPiece U r φ) x‖ ≤ (Csum * Cscale) * Q := by
      have hle_sc : ‖Scl‖ ^ P ≤ Cscale := le_max_right _ _
      have hstep1 : ‖iteratedFDeriv ℝ P (distPiece U r φ) x‖ ≤ (Csum * Q) * ‖Scl‖ ^ P :=
        hle2.trans (mul_le_mul_of_nonneg_right hprod_bd (by positivity))
      have hstep2 : Csum * ‖Scl‖ ^ P * Q ≤ Csum * Cscale * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sc hCsum_nn) hQ_nn
      linarith
    exact hle1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_nn))
  have hrap := norm_cubeFourierCoeff_rapid hpieceC_cd hpieceC_supp m P hM_nn h0_M hP_M
  calc ((j : ℝ) + 1) ^ k * |distJFun U r φ j|
      ≤ (Cpair * (1 + Nm) ^ P) * ‖cubeFourierCoeff d (fun x => (distPiece U r φ x : ℂ)) m‖ := by gcongr
    _ = Cpair * ((1 + Nm) ^ P * ‖cubeFourierCoeff d (fun x => (distPiece U r φ x : ℂ)) m‖) := by ring
    _ ≤ Cpair * (Cfour * M) := by gcongr
    _ = Ctot * Q := by simp only [Ctot, M]; ring

def distJToRapidSeq {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) : RapidSeq :=
  ⟨distJFun U r φ, fun k => by
    let K : TopologicalSpace.Compacts (OMA.S_mo_202581.Point (d' + 1)) :=
      ⟨tsupport (φ : OMA.S_mo_202581.Point (d' + 1) → ℝ), φ.hasCompactSupport⟩
    have hKU : (K : Set (OMA.S_mo_202581.Point (d' + 1))) ⊆ U := φ.tsupport_subset
    let f : 𝓓_{K}(OMA.S_mo_202581.Point (d' + 1), ℝ) :=
      ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure
    have hf_eq : TestFunction.ofSupportedIn hKU f = φ := TestFunction.ext fun _ => rfl
    obtain ⟨C, _, hC⟩ := distJFun_bound_on_compact U r K hKU k
    refine ⟨C * ((Finset.range ((2 ^ d') * k + 1)).sup
      (ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ ⊤ K)) f, fun j => ?_⟩
    simpa only [hf_eq] using hC f j⟩

lemma distJ_add {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ ψ : 𝓓(U, ℝ)) :
    distJToRapidSeq U r (φ + ψ) = distJToRapidSeq U r φ + distJToRapidSeq U r ψ := by
  refine RapidSeq.ext fun j => ?_
  change distJFun U r (φ + ψ) j = distJFun U r φ j + distJFun U r ψ j
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  set p := (modeEquiv d').symm j
  have hScl : Continuous (fun x : Fin (d' + 1) → ℝ => eE.symm (distScaleL r • x)) :=
    eE.symm.continuous.comp (continuous_const_smul (distScaleL r))
  have hφ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (distPiece U r φ x : ℂ)) :=
    Complex.continuous_ofReal.comp (((exhaustRho_contDiff U r).continuous.comp hScl).mul
      (φ.contDiff.continuous.comp hScl))
  have hψ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (distPiece U r ψ x : ℂ)) :=
    Complex.continuous_ofReal.comp (((exhaustRho_contDiff U r).continuous.comp hScl).mul
      (ψ.contDiff.continuous.comp hScl))
  have hsum : (fun x : Fin (d' + 1) → ℝ => (distPiece U r (φ + ψ) x : ℂ)) =
      fun x => (distPiece U r φ x : ℂ) + (distPiece U r ψ x : ℂ) := by
    ext x; simp [distPiece, mul_add]
  dsimp only [distJFun]
  change (if p.2 then -(cubeFourierCoeff (d' + 1) (fun x => (distPiece U r (φ + ψ) x : ℂ)) p.1).im
    else (cubeFourierCoeff (d' + 1) (fun x => (distPiece U r (φ + ψ) x : ℂ)) p.1).re) =
    (if p.2 then -(cubeFourierCoeff (d' + 1) (fun x => (distPiece U r φ x : ℂ)) p.1).im
    else (cubeFourierCoeff (d' + 1) (fun x => (distPiece U r φ x : ℂ)) p.1).re) +
    (if p.2 then -(cubeFourierCoeff (d' + 1) (fun x => (distPiece U r ψ x : ℂ)) p.1).im
    else (cubeFourierCoeff (d' + 1) (fun x => (distPiece U r ψ x : ℂ)) p.1).re)
  rw [hsum, cubeFourierCoeff_add p.1 hφ_c hψ_c]
  cases p.2
  · simp [Complex.add_re]
  · simp [Complex.add_im]; ring

lemma distJ_smul {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (c : ℝ) (φ : 𝓓(U, ℝ)) :
    distJToRapidSeq U r (c • φ) = c • distJToRapidSeq U r φ := by
  refine RapidSeq.ext fun j => ?_
  change distJFun U r (c • φ) j = c * distJFun U r φ j
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  set p := (modeEquiv d').symm j
  have hScl : Continuous (fun x : Fin (d' + 1) → ℝ => eE.symm (distScaleL r • x)) :=
    eE.symm.continuous.comp (continuous_const_smul (distScaleL r))
  have hφ_c : Continuous (fun x : Fin (d' + 1) → ℝ => (distPiece U r φ x : ℂ)) :=
    Complex.continuous_ofReal.comp (((exhaustRho_contDiff U r).continuous.comp hScl).mul
      (φ.contDiff.continuous.comp hScl))
  have hsmul : (fun x : Fin (d' + 1) → ℝ => (distPiece U r (c • φ) x : ℂ)) =
      fun x => (c : ℂ) * (distPiece U r φ x : ℂ) := by
    ext x; simp [distPiece]; ring
  dsimp only [distJFun]
  change (if p.2 then -(cubeFourierCoeff (d' + 1) (fun x => (distPiece U r (c • φ) x : ℂ)) p.1).im
    else (cubeFourierCoeff (d' + 1) (fun x => (distPiece U r (c • φ) x : ℂ)) p.1).re) =
    c * (if p.2 then -(cubeFourierCoeff (d' + 1) (fun x => (distPiece U r φ x : ℂ)) p.1).im
    else (cubeFourierCoeff (d' + 1) (fun x => (distPiece U r φ x : ℂ)) p.1).re)
  rw [hsmul, cubeFourierCoeff_const_mul (c : ℂ) p.1 hφ_c]
  cases p.2 <;> simp [Complex.mul_re, Complex.mul_im]

lemma distJ_cont_on_compact {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (K : TopologicalSpace.Compacts (OMA.S_mo_202581.Point (d' + 1)))
    (hKU : (K : Set (OMA.S_mo_202581.Point (d' + 1))) ⊆ U) :
    Continuous (distJToRapidSeq U r ∘ TestFunction.ofSupportedIn hKU) := by
  let L : 𝓓_{K}(OMA.S_mo_202581.Point (d' + 1), ℝ) →ₗ[ℝ] RapidSeq :=
    { toFun := distJToRapidSeq U r ∘ TestFunction.ofSupportedIn hKU
      map_add' := fun f g => by
        change distJToRapidSeq U r (TestFunction.ofSupportedInCLM ℝ hKU (f + g)) = _
        rw [map_add]
        exact distJ_add U r _ _
      map_smul' := fun c f => by
        change distJToRapidSeq U r (TestFunction.ofSupportedInCLM ℝ hKU (c • f)) = _
        rw [map_smul]
        exact distJ_smul U r c _ }
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ ⊤ K)
    RapidSeq.withSeminorms_rapid L fun k => ?_
  obtain ⟨C, hC_nn, hC⟩ := distJFun_bound_on_compact U r K hKU k
  refine ⟨Finset.range ((2 ^ d') * k + 1), ⟨C, hC_nn⟩, fun f => ?_⟩
  simp only [RapidSeq.rapidFamily, RapidSeq.rapidSeminorm_apply, Seminorm.smul_apply,
    NNReal.smul_def, smul_eq_mul, Seminorm.comp_apply]
  exact RapidSeq.snVal_le_of_forall fun j => hC f j

/-- Continuous linear piece analysis map distJ U r : D(U, R) ->L[R] RapidSeq. -/
def distJ {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) :
    𝓓(U, ℝ) →L[ℝ] RapidSeq :=
  TestFunction.mkCLM ℝ (distJToRapidSeq U r) (distJ_add U r) (distJ_smul U r)
    (distJ_cont_on_compact U r)

lemma distJ_val {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) (j : ℕ) :
    (distJ U r φ).val j = distJFun U r φ j := rfl

lemma distJ_eq_zero_of_gt {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    {N r : ℕ} (hr : N < r) {φ : 𝓓(U, ℝ)}
    (hφ : tsupport (φ : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
      (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1)))) :
    distJ U r φ = 0 := by
  refine RapidSeq.ext fun j => ?_
  rw [distJ_val, RapidSeq.zero_val]
  have hpiece0 : ∀ x : Fin (d' + 1) → ℝ, distPiece U r φ x = 0 := by
    intro x
    let y := (EuclideanSpace.equiv (Fin (d' + 1)) ℝ).symm (distScaleL r • x)
    change exhaustRho U r y * φ y = 0
    by_cases hy : y ∈ (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1)))
    · rw [exhaustRho_eq_zero_of_gt U hr hy, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ h)), mul_zero]
  have h0 : cubeIntegral (d' + 1) (fun _ => (0 : ℂ)) = 0 := by
    have := cubeIntegral_const_mul (0 : ℂ) (f := fun _ : Fin (d' + 1) → ℝ => (0 : ℂ)) continuous_const
    simpa using this
  dsimp only [distJFun, cubeFourierCoeff]
  simp only [hpiece0, Complex.ofReal_zero, mul_zero, h0]
  cases ((modeEquiv d').symm j).2 <;> simp

/-- Localized trigonometric basis functions for synthesis distR U r : RapidSeq ->L[R] D(U, R). -/
def distPsiBasis {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)) : ℝ :=
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  let p := (modeEquiv d').symm j
  exhaustChi U (r + 1) x * trigBasis (d' + 1) p.1 p.2 ((distScaleL r)⁻¹ • eE x)

lemma contDiff_distPsiBasis {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (distPsiBasis U r j) := by
  let eE := EuclideanSpace.equiv (Fin (d' + 1)) ℝ
  let Lmap : OMA.S_mo_202581.Point (d' + 1) →L[ℝ] (Fin (d' + 1) → ℝ) :=
    (distScaleL r)⁻¹ • (eE : OMA.S_mo_202581.Point (d' + 1) →L[ℝ] (Fin (d' + 1) → ℝ))
  exact (exhaustChi_contDiff U (r + 1)).mul
    ((contDiff_trigBasis (d' + 1) _ _).comp Lmap.contDiff)

lemma distPsiBasis_deriv_bound {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)),
        ‖iteratedFDeriv ℝ s (distPsiBasis U r j) x‖ ≤ C * ((j : ℝ) + 1) ^ s := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let Lmap : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ) :=
    (distScaleL r)⁻¹ • (eE : OMA.S_mo_202581.Point d →L[ℝ] (Fin d → ℝ))
  choose Cchi hCchi_nn hCchi using fun l =>
    exists_bound_iteratedFDeriv_exhaust U (exhaustChi_contDiff U (r + 1))
      (isCompact_exhaustSet U (r + 2)) (exhaustChi_tsupport_subset U (r + 1)) l
  let C : ℝ := ∑ l ∈ Finset.range (s + 1),
    (s.choose l : ℝ) * Cchi l * (Real.pi * max 1 ‖Lmap‖) ^ (s - l)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun l _ => by
    have := hCchi_nn l
    have hmax : (0 : ℝ) ≤ max 1 ‖Lmap‖ := le_trans zero_le_one (le_max_left _ _)
    positivity
  refine ⟨C, hC_nn, fun j x => ?_⟩
  set p := (modeEquiv d').symm j
  have htrig_cd : ContDiff ℝ (⊤ : ℕ∞) (trigBasis d p.1 p.2 ∘ Lmap) :=
    (contDiff_trigBasis d p.1 p.2).comp Lmap.contDiff
  have hleib := norm_iteratedFDeriv_mul_le (n := s) (exhaustChi_contDiff U (r + 1)) htrig_cd x
    (WithTop.coe_le_coe.mpr le_top)
  have hNm_le : ∑ i : Fin d, ((p.1 i).natAbs : ℝ) ≤ (j : ℝ) + 1 := by
    have h1 := sum_natAbs_le_modeEquiv d' p
    rw [(modeEquiv d').apply_symm_apply j] at h1
    have h2 : (∑ i : Fin d, ((p.1 i).natAbs : ℝ)) ≤ (j : ℝ) := by exact_mod_cast h1
    linarith
  refine hleib.trans ?_
  simp only [C]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := hCchi l x
  have h2 : ‖iteratedFDeriv ℝ (s - l) (trigBasis d p.1 p.2 ∘ Lmap) x‖ ≤
      (Real.pi * max 1 ‖Lmap‖) ^ (s - l) * ((j : ℝ) + 1) ^ s := by
    have hmax_le : ‖Lmap‖ ≤ max 1 ‖Lmap‖ := le_max_right _ _
    have hmax_nn : 0 ≤ max 1 ‖Lmap‖ := le_trans zero_le_one (le_max_left _ _)
    calc ‖iteratedFDeriv ℝ (s - l) (trigBasis d p.1 p.2 ∘ Lmap) x‖
        ≤ ‖iteratedFDeriv ℝ (s - l) (trigBasis d p.1 p.2) (Lmap x)‖ * ‖Lmap‖ ^ (s - l) :=
          norm_iteratedFDeriv_comp_clm_le (contDiff_trigBasis d p.1 p.2) Lmap (s - l) x
      _ ≤ (Real.pi * ∑ i : Fin d, ((p.1 i).natAbs : ℝ)) ^ (s - l) * (max 1 ‖Lmap‖) ^ (s - l) :=
          mul_le_mul (norm_iteratedFDeriv_trigBasis_le d p.1 p.2 (s - l) _)
            (pow_le_pow_left₀ (norm_nonneg _) hmax_le _) (by positivity) (by positivity)
      _ = (Real.pi * max 1 ‖Lmap‖) ^ (s - l) * (∑ i : Fin d, ((p.1 i).natAbs : ℝ)) ^ (s - l) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (Real.pi * max 1 ‖Lmap‖) ^ (s - l) * ((j : ℝ) + 1) ^ (s - l) := by gcongr
      _ ≤ (Real.pi * max 1 ‖Lmap‖) ^ (s - l) * ((j : ℝ) + 1) ^ s :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (Nat.sub_le s l))
            (by positivity)
  have hcl_nn := hCchi_nn l
  calc (s.choose l : ℝ) * ‖iteratedFDeriv ℝ l (exhaustChi U (r + 1)) x‖ *
          ‖iteratedFDeriv ℝ (s - l) (trigBasis d p.1 p.2 ∘ Lmap) x‖
      ≤ (s.choose l : ℝ) * Cchi l * ((Real.pi * max 1 ‖Lmap‖) ^ (s - l) * ((j : ℝ) + 1) ^ s) := by gcongr
    _ = (s.choose l : ℝ) * Cchi l * (Real.pi * max 1 ‖Lmap‖) ^ (s - l) * ((j : ℝ) + 1) ^ s := by ring

def distRFun {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) : ℝ :=
  ∑' j : ℕ, a.val j * distPsiBasis U r j x

lemma summable_distRFun_terms {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) :
    Summable (fun j : ℕ => a.val j * distPsiBasis U r j x) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := distPsiBasis_deriv_bound U r 0
  have hnorm : Summable (fun j : ℕ => ‖a.val j * distPsiBasis U r j x‖) := by
    refine (summable_inv_sq_succ.mul_left (C0 * RapidSeq.snVal 2 a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : |distPsiBasis U r j x| ≤ C0 := by
      have h := hC0 j x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h
      exact h
    have hsn := RapidSeq.term_le_snVal 2 a j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have ha : |a.val j| ≤ RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos]
      simpa [mul_comm] using hsn
    calc |a.val j| * |distPsiBasis U r j x|
        ≤ (RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹) * C0 :=
          mul_le_mul ha h0 (abs_nonneg _) (mul_nonneg (RapidSeq.snVal_nonneg 2 a) (by positivity))
      _ = C0 * RapidSeq.snVal 2 a * (((j : ℝ) + 1) ^ 2)⁻¹ := by ring
  exact hnorm.of_norm

lemma distRFun_contDiff_and_deriv {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) (a : RapidSeq) :
    ContDiff ℝ (⊤ : ℕ∞) (distRFun U r a) ∧
    ∀ (s : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)),
      iteratedFDeriv ℝ s (distRFun U r a) x =
        ∑' j : ℕ, a.val j • iteratedFDeriv ℝ s (distPsiBasis U r j) x := by
  choose Cs hCs_nn hCs using fun s => distPsiBasis_deriv_bound U r s
  let v : ℕ → ℕ → ℝ := fun s j => Cs s * RapidSeq.snVal (s + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹
  have hv_sum : ∀ s : ℕ, (s : ℕ∞) ≤ ⊤ → Summable (v s) := fun s _ =>
    summable_inv_sq_succ.mul_left _
  have hterm_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun x => a.val j * distPsiBasis U r j x) :=
    fun j => contDiff_const.mul (contDiff_distPsiBasis U r j)
  have hterm_bd : ∀ (s : ℕ) (j : ℕ) (x : OMA.S_mo_202581.Point (d' + 1)), (s : ℕ∞) ≤ ⊤ →
      ‖iteratedFDeriv ℝ s (fun y => a.val j * distPsiBasis U r j y) x‖ ≤ v s j := by
    intro s j x _
    have hsmul : (fun y => a.val j * distPsiBasis U r j y) = a.val j • distPsiBasis U r j := rfl
    rw [hsmul, iteratedFDeriv_const_smul_apply
      ((contDiff_distPsiBasis U r j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_smul, Real.norm_eq_abs]
    have hsn := RapidSeq.term_le_snVal (s + 2) a j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have habs : |a.val j| * ((j : ℝ) + 1) ^ s ≤
        RapidSeq.snVal (s + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm (RapidSeq.snVal (s + 2) a), ← div_eq_inv_mul, le_div_iff₀ hpos]
      have h1 : |a.val j| * ((j : ℝ) + 1) ^ s * ((j : ℝ) + 1) ^ 2 =
          ((j : ℝ) + 1) ^ (s + 2) * |a.val j| := by rw [pow_add]; ring
      linarith
    have hcs_nn := hCs_nn s
    calc |a.val j| * ‖iteratedFDeriv ℝ s (distPsiBasis U r j) x‖
        ≤ |a.val j| * (Cs s * ((j : ℝ) + 1) ^ s) := by gcongr; exact hCs s j x
      _ = Cs s * (|a.val j| * ((j : ℝ) + 1) ^ s) := by ring
      _ ≤ Cs s * (RapidSeq.snVal (s + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹) := by gcongr
      _ = v s j := by simp only [v]; ring
  refine ⟨contDiff_tsum hterm_cd hv_sum hterm_bd, fun s x => ?_⟩
  unfold distRFun
  rw [iteratedFDeriv_tsum_apply hterm_cd hv_sum hterm_bd le_top x]
  refine tsum_congr fun j => ?_
  change iteratedFDeriv ℝ s (a.val j • distPsiBasis U r j) x = _
  exact iteratedFDeriv_const_smul_apply (f := distPsiBasis U r j)
    ((contDiff_distPsiBasis U r j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))

lemma distRFun_support_subset {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) (a : RapidSeq) :
    Function.support (distRFun U r a) ⊆ (exhaustK U (r + 2) : Set (OMA.S_mo_202581.Point (d' + 1))) := by
  intro x hx
  by_contra hxnot
  have hchi0 : exhaustChi U (r + 1) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hxnot (exhaustChi_tsupport_subset U (r + 1) h)
  have hzero : distRFun U r a x = 0 := by
    unfold distRFun distPsiBasis
    simp [hchi0]
  exact hx hzero

lemma distRFun_seminorm_bound {d' : ℕ}
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)),
        ‖iteratedFDeriv ℝ s (distRFun U r a) x‖ ≤ C * RapidSeq.snVal (s + 2) a := by
  obtain ⟨Cs, hCs_nn, hCs⟩ := distPsiBasis_deriv_bound U r s
  refine ⟨2 * Cs, by positivity, fun a x => ?_⟩
  rw [(distRFun_contDiff_and_deriv U r a).2 s x]
  have hterm : ∀ j : ℕ, ‖a.val j • iteratedFDeriv ℝ s (distPsiBasis U r j) x‖ ≤
      (Cs * RapidSeq.snVal (s + 2) a) * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    rw [norm_smul, Real.norm_eq_abs]
    have hsn := RapidSeq.term_le_snVal (s + 2) a j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have habs : |a.val j| * ((j : ℝ) + 1) ^ s ≤
        RapidSeq.snVal (s + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹ := by
      rw [mul_comm (RapidSeq.snVal (s + 2) a), ← div_eq_inv_mul, le_div_iff₀ hpos]
      have h1 : |a.val j| * ((j : ℝ) + 1) ^ s * ((j : ℝ) + 1) ^ 2 =
          ((j : ℝ) + 1) ^ (s + 2) * |a.val j| := by rw [pow_add]; ring
      linarith
    calc |a.val j| * ‖iteratedFDeriv ℝ s (distPsiBasis U r j) x‖
        ≤ |a.val j| * (Cs * ((j : ℝ) + 1) ^ s) := by gcongr; exact hCs j x
      _ = Cs * (|a.val j| * ((j : ℝ) + 1) ^ s) := by ring
      _ ≤ Cs * (RapidSeq.snVal (s + 2) a * (((j : ℝ) + 1) ^ 2)⁻¹) := by gcongr
      _ = (Cs * RapidSeq.snVal (s + 2) a) * (((j : ℝ) + 1) ^ 2)⁻¹ := by ring
  have hsum_bd : Summable (fun j : ℕ => (Cs * RapidSeq.snVal (s + 2) a) * (((j : ℝ) + 1) ^ 2)⁻¹) :=
    summable_inv_sq_succ.mul_left _
  have hsum_norm : Summable (fun j : ℕ => ‖a.val j • iteratedFDeriv ℝ s (distPsiBasis U r j) x‖) :=
    hsum_bd.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have htsum_inv : (∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹) ≤ 2 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) sum_range_inv_sq_succ_le
  calc ‖∑' j : ℕ, a.val j • iteratedFDeriv ℝ s (distPsiBasis U r j) x‖
      ≤ ∑' j : ℕ, ‖a.val j • iteratedFDeriv ℝ s (distPsiBasis U r j) x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, (Cs * RapidSeq.snVal (s + 2) a) * (((j : ℝ) + 1) ^ 2)⁻¹ :=
        hsum_norm.tsum_le_tsum hterm hsum_bd
    _ = (Cs * RapidSeq.snVal (s + 2) a) * ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (Cs * RapidSeq.snVal (s + 2) a) * 2 := by
        gcongr; exact mul_nonneg hCs_nn (RapidSeq.snVal_nonneg _ _)
    _ = (2 * Cs) * RapidSeq.snVal (s + 2) a := by ring

def distRKlm {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) :
    RapidSeq →ₗ[ℝ] 𝓓_{exhaustK U (r + 2)}(OMA.S_mo_202581.Point (d' + 1), ℝ) where
  toFun a := ContDiffMapSupportedIn.of_support_subset (distRFun_contDiff_and_deriv U r a).1
    (distRFun_support_subset U r a)
  map_add' a b := by
    ext x
    change ∑' j : ℕ, (a.val j + b.val j) * distPsiBasis U r j x =
      (∑' j : ℕ, a.val j * distPsiBasis U r j x) + ∑' j : ℕ, b.val j * distPsiBasis U r j x
    simp_rw [add_mul]
    exact (summable_distRFun_terms U r a x).tsum_add (summable_distRFun_terms U r b x)
  map_smul' c a := by
    ext x
    change ∑' j : ℕ, (c * a.val j) * distPsiBasis U r j x =
      c * ∑' j : ℕ, a.val j * distPsiBasis U r j x
    simp_rw [mul_assoc, tsum_mul_left]

lemma distRK_cont {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) :
    Continuous (distRKlm U r) := by
  refine WithSeminorms.continuous_of_isBounded RapidSeq.withSeminorms_rapid
    (ContDiffMapSupportedIn.withSeminorms ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ ⊤ (exhaustK U (r + 2)))
    (distRKlm U r) fun s => ?_
  obtain ⟨C, hC_nn, hC⟩ := distRFun_seminorm_bound U r s
  refine ⟨{s + 2}, (⟨C, hC_nn⟩ : ℝ≥0), fun a => ?_⟩
  simp only [Finset.sup_singleton]
  change ContDiffMapSupportedIn.seminorm ℝ (OMA.S_mo_202581.Point (d' + 1)) ℝ ⊤ (exhaustK U (r + 2)) s
      (distRKlm U r a) ≤ C * RapidSeq.snVal (s + 2) a
  rw [ContDiffMapSupportedIn.seminorm_le_iff (𝕜 := ℝ) (mul_nonneg hC_nn (RapidSeq.snVal_nonneg _ _))]
  intro _ x _
  exact hC a x

/-- Continuous linear piece synthesis map distR U r : RapidSeq ->L[R] D(U, R). -/
def distR {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) (r : ℕ) :
    RapidSeq →L[ℝ] 𝓓(U, ℝ) :=
  (TestFunction.ofSupportedInCLM ℝ (exhaustK_subset_U U (r + 2))).comp
    ⟨distRKlm U r, distRK_cont U r⟩

lemma distR_apply {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (a : RapidSeq) (x : OMA.S_mo_202581.Point (d' + 1)) :
    distR U r a x = distRFun U r a x := rfl

/-- Pointwise Fourier inversion identity: distR U r (distJ U r φ) x = exhaustRho U r x * φ x. -/
lemma distR_distJ_apply {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (r : ℕ) (φ : 𝓓(U, ℝ)) (x : OMA.S_mo_202581.Point (d' + 1)) :
    distR U r (distJ U r φ) x = exhaustRho U r x * φ x := by
  let d : ℕ := d' + 1
  let eE : OMA.S_mo_202581.Point d ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  rw [distR_apply]
  unfold distRFun
  simp_rw [distJ_val]
  rw [← (modeEquiv d').tsum_eq (fun j => distJFun U r φ j * distPsiBasis U r j x)]
  have hterm_simp : ∀ q : (Fin d → ℤ) × Bool,
      distJFun U r φ (modeEquiv d' q) * distPsiBasis U r (modeEquiv d' q) x =
      exhaustChi U (r + 1) x *
        ((if q.2 then -(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) q.1).im
          else (cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) q.1).re) *
          trigBasis d q.1 q.2 ((distScaleL r)⁻¹ • eE x)) := by
    intro q
    dsimp only [distJFun, distPsiBasis]
    rw [(modeEquiv d').symm_apply_apply q]
    ring
  simp_rw [hterm_simp, tsum_mul_left]
  by_cases hxK : x ∈ (exhaustK U (r + 2) : Set (OMA.S_mo_202581.Point d))
  · let Scl : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d :=
      (eE.symm : (Fin d → ℝ) →L[ℝ] OMA.S_mo_202581.Point d).comp
        (distScaleL r • ContinuousLinearMap.id ℝ (Fin d → ℝ))
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (distPiece U r φ) :=
      ((exhaustRho_contDiff U r).mul φ.contDiff).comp Scl.contDiff
    have hgC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ => (distPiece U r φ z : ℂ)) :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hg_cd
    have hg_supp : ∀ z : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |z i|) → distPiece U r φ z = 0 :=
      fun z hz => distPiece_zero_of_out U r φ z hz
    have hgC_supp : ∀ z : Fin d → ℝ, (∃ i, (7 / 8 : ℝ) < |z i|) → (distPiece U r φ z : ℂ) = 0 :=
      fun z hz => by simp [hg_supp z hz]
    have hsm := summable_cubeFourierCoeff hgC_cd hgC_supp
    have hsum_cos : Summable (fun m : Fin d → ℤ =>
        (cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).re *
          Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i)) := by
      have hle : ∀ m : Fin d → ℤ,
          ‖(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).re *
            Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i)‖ ≤
          ‖cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m‖ := fun m => by
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ ‖cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m‖ * 1 :=
              mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_one _
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsm).of_norm
    have hsum_sin : Summable (fun m : Fin d → ℤ =>
        (-(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).im) *
          Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i)) := by
      have hle : ∀ m : Fin d → ℤ,
          ‖(-(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).im) *
            Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i)‖ ≤
          ‖cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m‖ := fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        calc _ ≤ ‖cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m‖ * 1 :=
              mul_le_mul (Complex.abs_im_le_norm _) (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)
          _ = _ := mul_one _
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsm).of_norm
    let eBool : (Fin d → ℤ) ⊕ (Fin d → ℤ) ≃ (Fin d → ℤ) × Bool :=
      { toFun := Sum.elim (fun m => (m, false)) (fun m => (m, true))
        invFun := fun q => if q.2 then Sum.inr q.1 else Sum.inl q.1
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun q => by rcases q with ⟨m, b⟩; cases b <;> rfl }
    rw [← eBool.tsum_eq]
    have hfn_sum : (fun s : (Fin d → ℤ) ⊕ (Fin d → ℤ) =>
        (if (eBool s).2 then -(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) (eBool s).1).im
          else (cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) (eBool s).1).re) *
          trigBasis d (eBool s).1 (eBool s).2 ((distScaleL r)⁻¹ • eE x)) =
        Sum.elim
          (fun m : Fin d → ℤ => (cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).re *
            Real.cos (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i))
          (fun m : Fin d → ℤ => (-(cubeFourierCoeff d (fun z => (distPiece U r φ z : ℂ)) m).im) *
            Real.sin (Real.pi * ∑ i : Fin d, (m i : ℝ) * ((distScaleL r)⁻¹ • eE x) i)) := by
      ext s; cases s <;> rfl
    rw [hfn_sum, tsum_sum_elim hsum_cos hsum_sin, ← hsum_cos.tsum_add hsum_sin]
    have hfour := hasSum_cubeFourier_real hg_cd hg_supp ((distScaleL r)⁻¹ • eE x)
      (fun i => by simpa [Pi.smul_apply, smul_eq_mul, eE] using distScaleL_inv_lt U r hxK i)
    rw [hfour.tsum_eq]
    have harg : eE.symm (distScaleL r • ((distScaleL r)⁻¹ • eE x)) = x := by
      rw [smul_smul, mul_inv_cancel₀ (distScaleL_pos r).ne', one_smul]
      exact eE.symm_apply_apply x
    change exhaustChi U (r + 1) x *
        (exhaustRho U r (eE.symm (distScaleL r • ((distScaleL r)⁻¹ • eE x))) *
          φ (eE.symm (distScaleL r • ((distScaleL r)⁻¹ • eE x)))) = _
    rw [harg, ← mul_assoc, exhaustChi_succ_mul_exhaustRho]
  · have hchi0 : exhaustChi U (r + 1) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxK (exhaustChi_tsupport_subset U (r + 1) h)
    have hrho0 : exhaustRho U r x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hxK (exhaustK_mono U (Nat.le_succ (r + 1)) (exhaustRho_tsupport_subset U r h))
    rw [hchi0, zero_mul, hrho0, zero_mul]

lemma sum_distR_distJ {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    {N : ℕ} {φ : 𝓓(U, ℝ)}
    (hφ : tsupport (φ : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
      (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1)))) :
    ∑ r ∈ Finset.range (N + 1), distR U r (distJ U r φ) = φ := by
  refine TestFunction.ext fun x => ?_
  have hsum_apply : (∑ r ∈ Finset.range (N + 1), distR U r (distJ U r φ)) x =
      ∑ r ∈ Finset.range (N + 1), distR U r (distJ U r φ) x := by
    induction (Finset.range (N + 1)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  simp_rw [distR_distJ_apply U _ φ x, ← Finset.sum_mul, sum_exhaustRho]
  by_cases hx : x ∈ (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1)))
  · rw [exhaustChi_eq_one U N hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), mul_zero]

lemma lt_of_notMem_range_succ {N r : ℕ} (hr : r ∉ Finset.range (N + 1)) : N < r := by
  rw [Finset.mem_range] at hr
  omega

/-- Dual retraction map Jstar : (N -> RapidDual) -> D'(U, R). -/
def distJstar {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1)))
    (v : ℕ → RapidDual) : 𝓓'(U, ℝ) :=
  TestFunction.mkCLM ℝ (fun φ : 𝓓(U, ℝ) => ∑' r : ℕ, v r (distJ U r φ))
    (fun φ ψ => by
      obtain ⟨N, hN⟩ := exists_subset_exhaustK_of_isCompact U
        (φ.hasCompactSupport.union ψ.hasCompactSupport)
        (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)
      have hφN : tsupport (φ : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
          (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1))) :=
        Set.subset_union_left.trans hN
      have hψN : tsupport (ψ : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
          (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1))) :=
        Set.subset_union_right.trans hN
      have hsumN : tsupport ((φ + ψ : 𝓓(U, ℝ)) : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
          (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1))) :=
        (tsupport_add _ _).trans hN
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
            rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hsumN, map_zero],
          tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
            rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hφN, map_zero],
          tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
            rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hψN, map_zero],
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp [map_add])
    (fun c φ => by
      obtain ⟨N, hN⟩ := exists_subset_exhaustK_of_isCompact U φ.hasCompactSupport φ.tsupport_subset
      have hcN : tsupport ((c • φ : 𝓓(U, ℝ)) : OMA.S_mo_202581.Point (d' + 1) → ℝ) ⊆
          (exhaustK U N : Set (OMA.S_mo_202581.Point (d' + 1))) :=
        (tsupport_smul_subset_right (fun _ : OMA.S_mo_202581.Point (d' + 1) => c) _).trans hN
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
            rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hcN, map_zero],
          tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
            rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hN, map_zero],
          smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [map_smul])
    (fun K hKU => by
      obtain ⟨N, hKN⟩ := exists_subset_exhaustK_of_isCompact U K.isCompact hKU
      have heq : ((fun φ : 𝓓(U, ℝ) => ∑' r : ℕ, v r (distJ U r φ)) ∘ TestFunction.ofSupportedIn hKU) =
          fun f : 𝓓_{K}(OMA.S_mo_202581.Point (d' + 1), ℝ) =>
            ∑ r ∈ Finset.range (N + 1), v r (distJ U r (TestFunction.ofSupportedIn hKU f)) := by
        ext f
        refine tsum_eq_sum fun r hr => ?_
        rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) (f.tsupport_subset.trans hKN), map_zero]
      rw [heq]
      refine continuous_finsetSum _ fun r _ =>
        (v r).continuous.comp ((distJ U r).continuous.comp (TestFunction.continuous_ofSupportedIn hKU)))

lemma continuous_distJstar {d' : ℕ} (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) :
    Continuous (distJstar U) := by
  let f : (ℕ → RapidDual) →+ 𝓓'(U, ℝ) :=
    { toFun := distJstar U
      map_zero' := by ext φ; change ∑' r : ℕ, (0 : RapidDual) (distJ U r φ) = 0; simp
      map_add' := fun v w => by
        ext φ
        change (∑' r : ℕ, (v r + w r) (distJ U r φ)) =
          (∑' r : ℕ, v r (distJ U r φ)) + ∑' r : ℕ, w r (distJ U r φ)
        obtain ⟨N, hN⟩ := exists_subset_exhaustK_of_isCompact U φ.hasCompactSupport φ.tsupport_subset
        rw [tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
              rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hN, map_zero],
            tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
              rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hN, map_zero],
            tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
              rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hN, map_zero],
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => rfl }
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro W hW
  rw [(CompactConvergenceCLM.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := 𝓓(U, ℝ)) (F := ℝ)).mem_iff] at hW
  obtain ⟨⟨C, V⟩, ⟨hC_comp, hV_nhds⟩, hCV_sub⟩ := hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  obtain ⟨N, hCN⟩ := exists_tsupport_subset_of_isCompact U hC_comp
  let δ : ℝ := ε / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let S_nbhd : ℕ → Set (ℕ → RapidDual) := fun r =>
    (fun v : ℕ → RapidDual => v r) ⁻¹'
      { w : RapidDual | ∀ a ∈ distJ U r '' C, w a ∈ Metric.ball (0 : ℝ) δ }
  have hS_mem : ∀ r ∈ Finset.range (N + 1), S_nbhd r ∈ 𝓝 (0 : ℕ → RapidDual) := by
    intro r _
    have hJC_bdd : Bornology.IsVonNBounded ℝ (distJ U r '' C) :=
      RapidSeq.isVonNBounded_of_isCompact (hC_comp.image (distJ U r).continuous)
    have hmem_r : { w : RapidDual | ∀ a ∈ distJ U r '' C, w a ∈ Metric.ball (0 : ℝ) δ } ∈ 𝓝 (0 : RapidDual) :=
      (ContinuousLinearMap.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := RapidSeq) (F := ℝ)).mem_of_mem
        (i := (distJ U r '' C, Metric.ball (0 : ℝ) δ)) ⟨hJC_bdd, Metric.ball_mem_nhds 0 hδ⟩
    exact (continuous_apply r).continuousAt.preimage_mem_nhds (by simpa using hmem_r)
  have hInter_mem : (⋂ r ∈ Finset.range (N + 1), S_nbhd r) ∈ 𝓝 (0 : ℕ → RapidDual) :=
    (Filter.biInter_finset_mem (Finset.range (N + 1))).mpr hS_mem
  refine Filter.mem_of_superset hInter_mem fun v hv => hCV_sub ?_
  intro φ hφC
  have htsum : distJstar U v φ = ∑ r ∈ Finset.range (N + 1), v r (distJ U r φ) := by
    change ∑' r : ℕ, v r (distJ U r φ) = _
    refine tsum_eq_sum fun r hr => ?_
    rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) (hCN φ hφC), map_zero]
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  change |(distJstar U v) φ| < ε
  rw [htsum]
  calc |∑ r ∈ Finset.range (N + 1), v r (distJ U r φ)|
      ≤ ∑ r ∈ Finset.range (N + 1), |v r (distJ U r φ)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _r ∈ Finset.range (N + 1), δ := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun r hr => ?_
        have hvr : v ∈ S_nbhd r := (Set.mem_iInter₂.mp hv) r hr
        have hmem := hvr (distJ U r φ) ⟨φ, hφC, rfl⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hmem
    _ = ((N : ℝ) + 1) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ = ε := by simp only [δ]; field_simp

/-- Main case d = d' + 1 for distributions D'(U, R): retraction onto (N -> RapidDual). -/
lemma evaluationsDetermineConvergence_dist_succ (d' : ℕ)
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point (d' + 1))) :
    OMA.S_mo_202581.evaluationsDetermineConvergence (𝓓(U, ℝ)) (𝓓'(U, ℝ)) (fun φ u => u φ) := by
  let Rstar : 𝓓'(U, ℝ) → (ℕ → RapidDual) := fun u r => (u : 𝓓(U, ℝ) →L[ℝ] ℝ).comp (distR U r)
  have hRstar_cont : Continuous Rstar :=
    continuous_pi fun r => continuous_precomp_rapidDual (distR U r)
  have hretract : ∀ u : 𝓓'(U, ℝ), distJstar U (Rstar u) = u := by
    intro u
    ext φ
    change ∑' r : ℕ, u (distR U r (distJ U r φ)) = u φ
    obtain ⟨N, hN⟩ := exists_subset_exhaustK_of_isCompact U φ.hasCompactSupport φ.tsupport_subset
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun r hr => by
          rw [distJ_eq_zero_of_gt U (lt_of_notMem_range_succ hr) hN, map_zero, map_zero],
        ← map_sum, sum_distR_distJ U hN]
  refine evaluationsDetermineConvergence_of_retract
    (Test₁ := 𝓓(U, ℝ)) (Dual₁ := 𝓓'(U, ℝ))
    (Test₂ := ℕ →₀ RapidSeq) (Dual₂ := ℕ → RapidDual)
    (eval₁ := fun φ u => u φ) (eval₂ := fun φ v => φ.sum fun r a => v r a)
    evaluationsDetermineConvergence_pi_rapidDual
    (fun φ => continuous_eval_const φ)
    (fun φ => by
      change Continuous (fun v : ℕ → RapidDual => ∑ r ∈ φ.support, v r (φ r))
      exact continuous_finsetSum _ fun r _ => (continuous_eval_const (φ r)).comp (continuous_apply r))
    Rstar (distJstar U) hRstar_cont (continuous_distJstar U)
    hretract
    (fun φ => ⟨φ.sum fun r a => distR U r a, fun u => by
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun r _ => rfl⟩)

/-- Part 2 of main theorem: evaluations determine weak convergence on D'(U, R) for all d and U. -/
lemma evaluationsDetermineConvergence_dist (d : ℕ)
    (U : TopologicalSpace.Opens (OMA.S_mo_202581.Point d)) :
    OMA.S_mo_202581.evaluationsDetermineConvergence (𝓓(U, ℝ)) (𝓓'(U, ℝ)) (fun φ u => u φ) := by
  cases d with
  | zero =>
    by_cases hU : (U : Set (OMA.S_mo_202581.Point 0)).Nonempty
    · exact evaluationsDetermineConvergence_dist_zero_nonempty U hU
    · exact evaluationsDetermineConvergence_dist_empty 0 U (Set.not_nonempty_iff_eq_empty.mp hU)
  | succ d' => exact evaluationsDetermineConvergence_dist_succ d' U

end

end OMA_mo_202581

theorem OMA.solution : type_of% @OMA.S_mo_202581.main := by
  intro d
  exact ⟨OMA_mo_202581.evaluationsDetermineConvergence_schwartz d,
    fun U => OMA_mo_202581.evaluationsDetermineConvergence_dist d U⟩
