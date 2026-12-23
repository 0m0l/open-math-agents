import OMAStatements.S_mo_511610
import Mathlib.Topology.Sion
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology

namespace OMA.Mo511610Helper

open OMA.S_mo_511610 MeasureTheory Set Filter
open scoped BigOperators Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma finite_feasible {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → H) (hm : ∀ i j, 0 ≤ inner ℝ (a i - a j) (b i - b j)) :
    ∃ x : H, ∀ i, 0 ≤ inner ℝ (a i - x) (x + b i) := by
  classical
  let X := convexHull ℝ (range a)
  let Y := stdSimplex ℝ ι
  let k (i : ι) (x : H) := -inner ℝ (a i - x) (x + b i)
  let g (x : H) (μ : ι → ℝ) := ∑ i, μ i * k i x
  have hX : Convex ℝ X := convex_convexHull ℝ _
  have hXne : X.Nonempty := (range_nonempty a).mono (subset_convexHull ℝ _)
  have hXc : IsCompact X := (finite_range a).isCompact_convexHull ℝ
  have hY : Convex ℝ Y := convex_stdSimplex ℝ ι
  have hg (μ : ι → ℝ) : Continuous (fun x => g x μ) := by
    unfold g k
    fun_prop
  have hg' (x : H) : Continuous (g x) := by
    unfold g
    fun_prop
  have hsq : ConvexOn ℝ X (fun x : H => ‖x‖ ^ 2) := by
    refine ⟨hX, ?_⟩
    intro x hx y hy c d hc hd hcd
    have hn := (convexOn_norm hX).2 hx hy hc hd hcd
    simp only [smul_eq_mul] at hn ⊢
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      ((convexOn_pow 2).2 (norm_nonneg x) (norm_nonneg y) hc hd hcd)
  have hk (i : ι) (x : H) :
      k i x = ‖x‖ ^ 2 + inner ℝ x (b i) - inner ℝ (a i) x - inner ℝ (a i) (b i) := by
    simp only [k, inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hgcv (μ : ι → ℝ) (hμ : μ ∈ Y) : ConvexOn ℝ X (fun x => g x μ) := by
    refine ⟨hX, ?_⟩
    intro x hx y hy c d hc hd hcd
    simp only [g, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hh := hsq.2 hx hy hc hd hcd
    simp only [smul_eq_mul] at hh
    have hki : k i (c • x + d • y) ≤ c * k i x + d * k i y := by
      rw [hk, hk, hk]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      linear_combination hh + (inner ℝ (a i) (b i)) * hcd
    exact (mul_le_mul_of_nonneg_left hki (hμ.1 i)).trans_eq (by ring)
  have hgcc (x : H) : ConcaveOn ℝ Y (g x) := by
    refine ⟨hY, ?_⟩
    intro μ hμ ν hν c d hc hd hcd
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have ht (μ : ι → ℝ) (hμ : μ ∈ Y) : ∃ x ∈ X, g x μ ≤ 0 := by
    let x := ∑ i, μ i • a i
    let y := ∑ i, μ i • b i
    let S := ∑ i, μ i * inner ℝ (a i) (b i)
    have hsum : ∑ i, μ i = 1 := hμ.2
    have hxm : x ∈ X :=
      hX.sum_mem (fun i _ => hμ.1 i) hsum (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    have ha (v : H) : ∑ i, μ i * inner ℝ (a i) v = inner ℝ x v := by
      simp only [x, sum_inner, real_inner_smul_left]
    have hb (v : H) : ∑ i, μ i * inner ℝ v (b i) = inner ℝ v y := by
      simp only [y, inner_sum, real_inner_smul_right]
    have hconst (r : ℝ) : ∑ i, μ i * r = r := by
      rw [← Finset.sum_mul, hsum, one_mul]
    have avg (v w : H) :
        ∑ i, μ i * inner ℝ (a i - v) (b i - w) =
          S - inner ℝ x w - inner ℝ v y + inner ℝ v w := by
      simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib, ha, hb, hconst]
      change S - inner ℝ v y - (inner ℝ x w - inner ℝ v w) = _
      ring
    have hh : 0 ≤ ∑ i, μ i *
        (S - inner ℝ x (b i) - inner ℝ (a i) y + inner ℝ (a i) (b i)) := by
      apply Finset.sum_nonneg
      intro i hi
      rw [← avg]
      exact mul_nonneg (hμ.1 i) (Finset.sum_nonneg fun j _ => mul_nonneg (hμ.1 j) (hm j i))
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hconst, ha, hb] at hh
    change 0 ≤ S - inner ℝ x y - inner ℝ x y + S at hh
    refine ⟨x, hxm, ?_⟩
    have hform := avg x (-x)
    simp only [sub_neg_eq_add] at hform
    simp only [g, k, mul_neg, Finset.sum_neg_distrib]
    rw [show (∑ i, μ i * inner ℝ (a i - x) (x + b i)) =
        ∑ i, μ i * inner ℝ (a i - x) (b i + x) by simp only [add_comm x], hform]
    simp only [inner_neg_right]
    linarith
  by_contra! h
  let vertices : ι → (ι → ℝ) := fun i j => if i = j then 1 else 0
  have hv (i : ι) : vertices i ∈ Y := ite_eq_mem_stdSimplex ℝ i
  have hgv (x : H) (i : ι) : g x (vertices i) = k i x := by
    simp [g, vertices, ite_mul]
  obtain ⟨μ, hμ, hμpos⟩ :=
    Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := g) hXne hXc
      (fun μ _ => (hg μ).lowerSemicontinuous.lowerSemicontinuousOn X)
      (fun μ hm => (hgcv μ hm).quasiconvexOn) hY
      (fun x _ => (hg' x).upperSemicontinuous.upperSemicontinuousOn Y)
      (fun x _ => (hgcc x).quasiconcaveOn) hX (finite_range vertices)
      (range_subset_iff.mpr hv) (t := 0) (by
        intro x hx
        obtain ⟨i, hi⟩ := h x
        exact ⟨vertices i, mem_range_self i, by rw [hgv]; exact neg_pos.mpr hi⟩)
  obtain ⟨x, hx, hx0⟩ := ht μ hμ
  exact (not_lt_of_ge hx0) (hμpos x hx)

variable [CompleteSpace H]

private noncomputable def toWeak (x : H) : WeakDual ℝ H :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)

private noncomputable def fromWeak (w : WeakDual ℝ H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)

private lemma fromWeak_toWeak (x : H) : fromWeak (toWeak x) = x := by
  simp [fromWeak, toWeak]

private lemma weakBall_mem {w : WeakDual ℝ H} {c : H} {R : ℝ} :
    w ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ H c) R
      ↔ ‖fromWeak w - c‖ ≤ R := by
  change dist (WeakDual.toStrongDual w) (InnerProductSpace.toDual ℝ H c) ≤ R ↔ _
  rw [← (InnerProductSpace.toDual ℝ H).symm.dist_map, dist_eq_norm]
  simp [fromWeak]

private lemma feasible {ι : Type*} [Nonempty ι] (a b : ι → H)
    (hm : ∀ i j, 0 ≤ inner ℝ (a i - a j) (b i - b j)) :
    ∃ x : H, ∀ i, 0 ≤ inner ℝ (a i - x) (x + b i) := by
  classical
  let c (i : ι) := (1 / 2 : ℝ) • (a i - b i)
  let R (i : ι) := ‖(1 / 2 : ℝ) • (a i + b i)‖
  let C (i : ι) : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ H (c i)) (R i)
  have he (i : ι) (x : H) :
      0 ≤ inner ℝ (a i - x) (x + b i) ↔ ‖x - c i‖ ≤ R i := by
    have hid : (R i) ^ 2 - ‖x - c i‖ ^ 2 = inner ℝ (a i - x) (x + b i) := by
      simp only [c, R, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (b i) (a i), real_inner_comm x (a i), real_inner_comm (b i) x]
      ring
    rw [← hid, sub_nonneg]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  have hC (i : ι) (w : WeakDual ℝ H) :
      w ∈ C i ↔ 0 ≤ inner ℝ (a i - fromWeak w) (fromWeak w + b i) :=
    weakBall_mem.trans (he i _).symm
  let i₀ : ι := Classical.choice inferInstance
  have hc : IsCompact (C i₀) := WeakDual.isCompact_closedBall _ _
  have hclosed (i : ι) : IsClosed (C i) := WeakDual.isClosed_closedBall _ _
  obtain ⟨w, hw⟩ := hc.inter_iInter_nonempty C hclosed (by
    intro F
    let G := insert i₀ F
    let : Nonempty G := ⟨⟨i₀, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨x, hx⟩ := finite_feasible (a ∘ ((↑) : G → ι)) (b ∘ ((↑) : G → ι))
      (fun i j => hm i j)
    have hmem (i : ι) (hi : i ∈ G) : toWeak x ∈ C i := by
      apply (hC i _).2
      simpa only [fromWeak_toWeak, Function.comp_apply] using hx ⟨i, hi⟩
    refine ⟨toWeak x, hmem _ (Finset.mem_insert_self _ _), ?_⟩
    simp only [mem_iInter]
    exact fun i hi => hmem _ (Finset.mem_insert_of_mem hi))
  exact ⟨fromWeak w, fun i => (hC i w).1 (mem_iInter.mp hw.2 i)⟩

omit [CompleteSpace H] in
private lemma maximal_mem {A : Set (H × H)} (hA : IsMaximalMonotoneGraph A)
    {x y : H} (hm : ∀ q ∈ A, 0 ≤ inner ℝ (x - q.1) (y - q.2)) : (x,y) ∈ A := by
  refine hA.2 (insert (x,y) A) ?_ (subset_insert _ _) (mem_insert _ _)
  intro p hp q hq
  rcases (mem_insert_iff.mp hp) with rfl | hp
  · rcases (mem_insert_iff.mp hq) with rfl | hq
    · simp
    · exact hm q hq
  · rcases (mem_insert_iff.mp hq) with rfl | hq
    · have hh := hm p hp
      rw [← neg_sub p.1 x, ← neg_sub p.2 y, inner_neg_left, inner_neg_right, neg_neg] at hh
      exact hh
    · exact hA.1 p hp q hq

private lemma resolvent_exists {A : Set (H × H)} (hA : IsMaximalMonotoneGraph A)
    (hne : A.Nonempty) {h : ℝ} (hh : 0 < h) (z : H) :
    ∃ x y : H, (x,y) ∈ A ∧ x + h • y = z := by
  let : Nonempty A := hne.to_subtype
  obtain ⟨x, hx⟩ := feasible (fun p : A => p.val.1) (fun p : A => h • p.val.2 - z)
    (fun p q => by
      simp only [sub_sub_sub_cancel_right, ← smul_sub, real_inner_smul_right]
      exact mul_nonneg hh.le (hA.1 p p.property q q.property))
  let y := h⁻¹ • (z - x)
  have hy : h • y = z - x := by
    rw [show y = h⁻¹ • (z - x) from rfl, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  refine ⟨x, y, maximal_mem hA (fun q hq => ?_), by rw [hy]; abel⟩
  have hq' := hx ⟨q, hq⟩
  change 0 ≤ inner ℝ (q.1 - x) (x + (h • q.2 - z)) at hq'
  have he : x + (h • q.2 - z) = -(h • (y - q.2)) := by
    rw [smul_sub, hy]
    abel
  rw [he, ← neg_sub x q.1, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_right] at hq'
  exact nonneg_of_mul_nonneg_right hq' hh

private lemma mem_of_bounded_approximation {A : Set (H × H)}
    (hA : IsMaximalMonotoneGraph A) {z : H} {R : ℝ}
    (h : ∀ ε > 0, ∃ x y : H, (x, y) ∈ A ∧ ‖x - z‖ ≤ ε ∧ ‖y‖ ≤ R) :
    z ∈ graphDomain A := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose x y hxy hdist hy using fun n : ℕ => h (ε n) (by dsimp [ε]; positivity)
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R
  have hm (n : ℕ) : toWeak (y n) ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) R := by
    rw [← map_zero (InnerProductSpace.toDual ℝ H), weakBall_mem, fromWeak_toWeak, sub_zero]
    exact hy n
  obtain ⟨w, _, hw⟩ := hc.exists_mapClusterPt_of_frequently
    ((Eventually.of_forall hm : ∀ᶠ n in atTop, _).frequently)
  obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.mp hw
  refine ⟨fromWeak w, maximal_mem hA (fun q hq => ?_)⟩
  have hlim : Tendsto (fun n => (toWeak (y n)) (z - q.1)) (U : Filter ℕ)
      (𝓝 (w (z - q.1))) :=
    (WeakDual.eval_continuous (z - q.1)).continuousAt.tendsto.comp hUw
  have hε : Tendsto ε (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hlim' := (hlim.sub_const (inner ℝ (z - q.1) q.2)).add
    (hε.mul_const (R + ‖q.2‖))
  have hb (n : ℕ) : 0 ≤ (toWeak (y n)) (z - q.1) - inner ℝ (z - q.1) q.2 +
      ε n * (R + ‖q.2‖) := by
    have hh := hA.1 (x n, y n) (hxy n) q hq
    change 0 ≤ inner ℝ (x n - q.1) (y n - q.2) at hh
    have he := (real_inner_le_norm (x n - z) (y n - q.2)).trans
      (mul_le_mul (hdist n) ((norm_sub_le _ _).trans (add_le_add_left (hy n) _))
        (norm_nonneg _) ((norm_nonneg _).trans (hdist n)))
    rw [show x n - q.1 = (x n - z) + (z - q.1) by abel,
      inner_add_left, inner_sub_right (z - q.1)] at hh
    change 0 ≤ inner ℝ (y n) (z - q.1) - inner ℝ (z - q.1) q.2 +
      ε n * (R + ‖q.2‖)
    rw [real_inner_comm (z - q.1) (y n)]
    linarith
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hlim' (Eventually.of_forall hb)
  change 0 ≤ inner ℝ (z - q.1) (fromWeak w - q.2)
  rw [inner_sub_right, real_inner_comm (fromWeak w) (z - q.1)]
  rw [fromWeak, InnerProductSpace.toDual_symm_apply]
  change 0 ≤ w (z - q.1) - inner ℝ (z - q.1) q.2
  simpa only [zero_mul, add_zero] using hh

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma forcing_variation {f : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) :
    ∃ V : ℝ → ℝ, (∀ t, 0 ≤ V t) ∧ (∀ t ∈ Icc 0 T, V t ≤ V T) ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → V a + ‖f b - f a‖ ≤ V b := by
  let V (t : ℝ) := (eVariationOn f (Icc 0 t)).toReal
  have hfin : eVariationOn f (Icc 0 T) ≠ ⊤ := by
    have hv := hf.boundedVariationOn
    rwa [uIcc_of_le hT, BoundedVariationOn] at hv
  have hfinite {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) : eVariationOn f (Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono _ (Icc_subset_Icc ha hb))
  refine ⟨V, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro t ht
    exact ENNReal.toReal_mono hfin (eVariationOn.mono _ (Icc_subset_Icc_right ht.2))
  · intro a b ha hab hb
    have hsum := eVariationOn.Icc_add_Icc f (s := univ) ha hab (mem_univ a)
    simp only [univ_inter] at hsum
    have hadd := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (hfinite le_rfl (hab.trans hb)) (hfinite ha hb)] at hadd
    have hd := ENNReal.toReal_mono (hfinite ha hb)
      (eVariationOn.edist_le f (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab))
    rw [← dist_edist, dist_eq_norm] at hd
    exact (add_le_add_right hd _).trans_eq hadd

private lemma implicit_step {A : Set (H × H)} (hA : IsMaximalMonotoneGraph A)
    {x y F : H} (hxy : (x,y) ∈ A) {h : ℝ} (hh : 0 < h) :
    ∃ x' y' : H, (x',y') ∈ A ∧ x' - x = h • (F - y') ∧
      ‖F - y'‖ ≤ ‖F - y‖ := by
  obtain ⟨x', y', hm, he⟩ := resolvent_exists hA ⟨(x,y), hxy⟩ hh (x + h • F)
  have hx : x' - x = h • (F - y') := by
    rw [smul_sub]
    rw [show x' = x + h • F - h • y' from eq_sub_of_add_eq he]
    abel
  refine ⟨x', y', hm, hx, ?_⟩
  have hmono := hA.1 (x',y') hm (x,y) hxy
  change 0 ≤ inner ℝ (x' - x) (y' - y) at hmono
  rw [hx, real_inner_smul_left] at hmono
  have hi := nonneg_of_mul_nonneg_right hmono hh
  have he' : inner ℝ (F - y') (y' - y) =
      inner ℝ (F - y') (F - y) - ‖F - y'‖ ^ 2 := by
    rw [show y' - y = (F - y) - (F - y') by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
  rw [he'] at hi
  have hle := real_inner_le_norm (F - y') (F - y)
  by_cases hn : ‖F - y'‖ = 0
  · rw [hn]
    positivity
  · exact le_of_mul_le_mul_left (by nlinarith only [hi, hle])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))

omit [CompleteSpace H] in
private lemma step_error {A : Set (H × H)} {T : ℝ} {f u : ℝ → H}
    (hu : IsIntegralSolution A T f u) (hf : ContinuousOn f (Icc 0 T))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {x x' y' : H} (hm : (x', y') ∈ A) (hx : x' - x = (b-a) • (f b - y'))
    {η P K : ℝ} (hη : 0 ≤ η) (hK : ‖f b - y'‖ ≤ K)
    (hclose : ∀ r ∈ Icc a b, ‖f r - f b‖ ≤ η ∧ ‖u r - u a‖ ≤ η ∧ ‖u r - x'‖ ≤ P) :
    ‖u b - x'‖ ^ 2 ≤ ‖u a - x‖ ^ 2 + 2 * (b-a) * (η * (P+K)) := by
  let L := inner ℝ (f b - y') (u a - x')
  let ψ (r : ℝ) := inner ℝ (f r - y') (u r - x')
  have hψ : ContinuousOn ψ (Icc a b) :=
    ((hf.mono (Icc_subset_Icc ha hb)).sub continuousOn_const).inner
      ((hu.1.mono (Icc_subset_Icc ha hb)).sub continuousOn_const)
  have hi : IntervalIntegrable ψ volume a b := hψ.intervalIntegrable_of_Icc hab
  have hp (r : ℝ) (hr : r ∈ Icc a b) : ψ r ≤ L + η * (P+K) := by
    obtain ⟨hf', hu', hx'⟩ := hclose r hr
    have h1 := (real_inner_le_norm (f r - f b) (u r - x')).trans
      (mul_le_mul hf' hx' (norm_nonneg _) hη)
    have h2 := (real_inner_le_norm (f b - y') (u r - u a)).trans
      (mul_le_mul hK hu' (norm_nonneg _) ((norm_nonneg _).trans hK))
    dsimp [ψ, L]
    rw [show f r - y' = (f r - f b) + (f b - y') by abel,
      inner_add_left,
      show u r - x' = (u r - u a) + (u a - x') by abel]
    rw [inner_add_right (f b - y')]
    rw [← show (u r - u a) + (u a - x') = u r - x' by abel] at h1
    nlinarith only [h1, h2]
  have hInt := intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const (c := L + η * (P+K))) hp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hineq := hu.2.2 (x', y') hm a b ha hab hb
  change ‖u b - x'‖ ^ 2 ≤ ‖u a - x'‖ ^ 2 + 2 * ∫ r in a..b, ψ r at hineq
  have hn : ‖u a - x‖ ^ 2 =
      ‖u a - x'‖ ^ 2 + 2 * (b-a) * L + ‖(b-a) • (f b - y')‖ ^ 2 := by
    rw [show u a - x = (u a - x') + (b-a) • (f b - y') by rw [← hx]; abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (f b - y') (u a - x')]
    dsimp [L]
    ring
  nlinarith only [hInt, hineq, hn, sq_nonneg ‖(b-a) • (f b - y')‖]

private lemma regularity {A : Set (H × H)} (hA : IsMaximalMonotoneGraph A)
    {T : ℝ} {f u : ℝ → H} (hT : 0 < T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (h₀ : u 0 ∈ graphDomain A) (hu : IsIntegralSolution A T f u) :
    ∀ t ∈ Icc 0 T, u t ∈ graphDomain A := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | ht₀
  · simpa only [← h] using h₀
  obtain ⟨y₀, hy₀⟩ := h₀
  obtain ⟨V, hV₀, hVT, hV⟩ := forcing_variation hT.le hf
  have hfc : ContinuousOn f (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hf.continuousOn
  have huc : ContinuousOn (fun r => ‖u r - u 0‖) (Icc 0 T) :=
    (hu.1.sub continuousOn_const).norm
  obtain ⟨t₀, _, ht₀max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) huc
  let U := ‖u t₀ - u 0‖
  let M := ‖f 0 - y₀‖
  let K := M + V T
  let P := U + T * K
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (hV₀ _)
  apply mem_of_bounded_approximation hA (R := K + ‖f t‖)
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (sq_pos_of_pos hε) (2 * t * (P+K))
  obtain ⟨δf, hδf, huf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfc) η hη
  obtain ⟨δu, hδu, huu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu.1) η hη
  let δ := min δf δu
  have hδ : 0 < δ := lt_min hδf hδu
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  let N := n + 1
  let h := t / (N : ℝ)
  let τ (i : ℕ) := (i : ℝ) * h
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hh : 0 < h := div_pos ht₀ hN
  have hhδ : h < δ := by
    apply (div_lt_iff₀ hN).2
    have hn' := (div_lt_iff₀ hδ).1 hn
    rw [mul_comm δ]
    exact hn'.trans_le (mul_le_mul_of_nonneg_right (by dsimp [N]; push_cast; linarith) hδ.le)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = t := by
    dsimp [τ, h]
    field_simp
  have hτsucc (i : ℕ) : τ (i+1) = τ i + h := by simp [τ, Nat.cast_add, add_mul]
  have hτmem (i : ℕ) (hi : i ≤ N) : τ i ∈ Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, ?_⟩
    calc
      τ i ≤ τ N := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le
      _ = t := hτN
      _ ≤ T := ht.2
  have hgrid (i : ℕ) : i ≤ N → ∃ x y : H, (x, y) ∈ A ∧
      ‖f (τ i) - y‖ ≤ M + V (τ i) ∧ ‖x - u 0‖ ≤ τ i * K ∧
      ‖u (τ i) - x‖ ^ 2 ≤ 2 * τ i * (η * (P+K)) := by
    induction i with
    | zero =>
        intro _
        refine ⟨u 0, y₀, hy₀, ?_, ?_, ?_⟩
        · rw [hτ0]
          exact le_add_of_nonneg_right (hV₀ _)
        · simp [hτ0]
        · simp [hτ0]
    | succ i ih =>
        intro hi
        have ha := hτmem i (Nat.le_of_succ_le hi)
        have hb := hτmem (i+1) hi
        have hab : τ i ≤ τ (i+1) := by rw [hτsucc]; exact le_add_of_nonneg_right hh.le
        obtain ⟨x, y, hxy, hv, hdist, herr⟩ := ih (Nat.le_of_succ_le hi)
        obtain ⟨x', y', hm, hx, hv'⟩ := implicit_step hA (F := f (τ (i+1))) hxy hh
        have hspeed : ‖f (τ (i+1)) - y'‖ ≤ M + V (τ (i+1)) := by
          calc
            ‖f (τ (i+1)) - y'‖ ≤ ‖f (τ (i+1)) - y‖ := hv'
            _ ≤ ‖f (τ (i+1)) - f (τ i)‖ + ‖f (τ i) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M + V (τ (i+1)) := by linarith only [hv, hV _ _ ha.1 hab hb.2]
        have hspeedK : ‖f (τ (i+1)) - y'‖ ≤ K :=
          hspeed.trans (add_le_add_right (hVT _ hb) M)
        have hxdist : ‖x' - u 0‖ ≤ τ (i+1) * K := by
          calc
            ‖x' - u 0‖ ≤ ‖x' - x‖ + ‖x - u 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ h * K + τ i * K := by
              rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
              exact add_le_add (mul_le_mul_of_nonneg_left hspeedK hh.le) hdist
            _ = τ (i+1) * K := by rw [hτsucc]; ring
        have hstep : τ (i+1) - τ i = h := by rw [hτsucc]; ring
        have hloc : ∀ r ∈ Icc (τ i) (τ (i+1)),
            ‖f r - f (τ (i+1))‖ ≤ η ∧ ‖u r - u (τ i)‖ ≤ η ∧ ‖u r - x'‖ ≤ P := by
          intro r hr
          have hr' : r ∈ Icc 0 T := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
          have hrf : dist r (τ (i+1)) ≤ h := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith only [hr.1, hstep]
          have hru : dist r (τ i) ≤ h := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            linarith only [hr.2, hstep]
          refine ⟨?_, ?_, ?_⟩
          · exact le_of_lt (by
              simpa only [dist_eq_norm] using huf r hr' _ hb
                (hrf.trans_lt (hhδ.trans_le (min_le_left _ _))))
          · exact le_of_lt (by
              simpa only [dist_eq_norm] using huu r hr' _ ha
                (hru.trans_lt (hhδ.trans_le (min_le_right _ _))))
          · calc
              ‖u r - x'‖ ≤ ‖u r - u 0‖ + ‖u 0 - x'‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ P := by
                rw [norm_sub_rev (u 0) x']
                exact add_le_add (ht₀max hr')
                  (hxdist.trans (mul_le_mul_of_nonneg_right hb.2 hK))
        have he := step_error hu hfc ha.1 hab hb.2 hm (by rw [hstep]; exact hx)
          hη.le hspeedK hloc
        refine ⟨x', y', hm, hspeed, hxdist, ?_⟩
        linarith only [he, herr]
  obtain ⟨x, y, hxy, hv, _, herr⟩ := hgrid N le_rfl
  rw [hτN] at hv herr
  refine ⟨x, y, hxy, ?_, ?_⟩
  · rw [norm_sub_rev x]
    apply le_of_sq_le_sq _ hε.le
    exact herr.trans (by nlinarith only [hηε])
  · calc
      ‖y‖ = ‖(y - f t) + f t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - f t‖ + ‖f t‖ := norm_add_le _ _
      _ ≤ K + ‖f t‖ := by
        rw [norm_sub_rev y]
        exact add_le_add_left (hv.trans (add_le_add_right (hVT _ ht) M)) _

end OMA.Mo511610Helper

theorem OMA.solution : type_of% @OMA.S_mo_511610.main := by
  intro H _ _ _ φ D B _ _ _ _ _ _ hA T f u hT hf h₀ hu
  apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
  intro t ht
  exact OMA.Mo511610Helper.regularity hA hT hf h₀ hu t ⟨ht.1.le, ht.2⟩
