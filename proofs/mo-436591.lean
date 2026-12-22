import OMAStatements.S_mo_436591
import Mathlib

/-!
For MathOverflow 436591, retain the FTC argument from @xor2k (#75826)
and the Baire strategy used in #155972. Work instead on the closure of
the exceptional set. On some relative ball a signed derivative is at
most 1/2. If it attains 1 anywhere in the ambient ball, Darboux gives
a value 3/4 there, necessarily exceptional. This excludes one sign
throughout the ball without choosing endpoints of complementary intervals.
-/

namespace MO436591

open MeasureTheory Set Topology Filter

/-- The hypotheses of the question. -/
def Hyp (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ volume {x : ℝ | deriv f x ∉ ({1, -1} : Set ℝ)} = 0

lemma ae_pm {f : ℝ → ℝ} (hf : Hyp f) : ∀ᵐ x : ℝ, deriv f x = 1 ∨ deriv f x = -1 := by
  have h : ∀ᵐ x : ℝ, deriv f x ∈ ({1, -1} : Set ℝ) := ae_iff.mpr hf.2
  filter_upwards [h] with x hx
  simpa using hx

lemma ftc {f : ℝ → ℝ} (hf : Hyp f) (a b : ℝ) : ∫ x in a..b, deriv f x = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact (hf.1 x).hasDerivAt
  · rw [intervalIntegrable_iff]
    apply Measure.integrableOn_of_bounded (M := 1)
    · exact measure_Ioc_lt_top.ne
    · exact (measurable_deriv f).aestronglyMeasurable
    · apply ae_restrict_of_ae
      filter_upwards [ae_pm hf] with x hx
      rcases hx with h | h <;> simp [h]

lemma affine_of_ne {f : ℝ → ℝ} (hf : Hyp f) {s : ℝ} (hs : s = 1 ∨ s = -1) {p ε : ℝ}
    (hp : p ∈ Metric.ball p ε) (h : ∀ x ∈ Metric.ball p ε, deriv f x ≠ s) :
    ∀ y ∈ Metric.ball p ε, f y - f p = -s * (y - p) := by
  intro y hy
  rw [← ftc hf p y]
  have e : ∫ x in p..y, deriv f x = ∫ _x in p..y, (-s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_pm hf] with x hx hxI
    have hxb : x ∈ Metric.ball p ε :=
      (convex_ball p ε).ordConnected.uIcc_subset hp hy (uIoc_subset_uIcc hxI)
    have h0 := h x hxb
    rcases hs with rfl | rfl <;> rcases hx with h1 | h1 <;> simp_all
  rw [e, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma deriv_of_affine {f : ℝ → ℝ} {c p ε : ℝ}
    (h : ∀ y ∈ Metric.ball p ε, f y - f p = c * (y - p)) :
    ∀ y ∈ Metric.ball p ε, deriv f y = c := by
  intro y hy
  have e : f =ᶠ[𝓝 y] fun z => f p + c * (z - p) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    linarith [h z hz]
  rw [e.deriv_eq]
  have hd : HasDerivAt (fun z : ℝ => f p + c * (z - p)) c y := by
    simpa using (((hasDerivAt_id y).sub_const p).const_mul c).const_add (f p)
  exact hd.deriv

/-- On a nonempty closed set, one of the two signs is excluded locally. -/
lemma local_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {P : Set ℝ} (hclosed : IsClosed P) (hne : P.Nonempty) :
    ∃ (p s ε : ℝ), p ∈ P ∧ (s = 1 ∨ s = -1) ∧ 0 < ε ∧
      ∀ y ∈ P, y ∈ Metric.ball p ε → s * deriv f y ≤ 1/2 := by
  let : Nonempty P := hne.to_subtype
  let : CompleteSpace P := hclosed.completeSpace_coe
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let q (n : ℕ) (x : P) := (t n)⁻¹ * (f (x + t n) - f x)
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => show 0 < t n by unfold t; positivity⟩
  have hq (x : P) : Tendsto (fun n => q n x) atTop (𝓝 (deriv f x)) :=
    (hf x).hasDerivAt.tendsto_slope_zero_right.comp ht
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let C (i : Bool × ℕ) : Set P :=
    ⋂ m ≥ i.2, {x | sign i.1 * q m x ≤ 1/2}
  have hc (i) : IsClosed (C i) := by
    have hfc := hf.continuous
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le (by unfold q; fun_prop) continuous_const
  have cover : ⋃ i, C i = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨b, hb⟩ : ∃ b, sign b * deriv f x < 1/2 := by
      rcases le_total (deriv f x) 0 with h | h
      · exact ⟨true, by simp [sign]; linarith⟩
      · exact ⟨false, by simp [sign]; linarith⟩
    obtain ⟨n, hn⟩ := eventually_atTop.1 (((hq x).const_mul (sign b)).eventually_lt_const hb)
    exact mem_iUnion.2 ⟨(b, n), mem_iInter₂.2 fun m hm => (hn m hm).le⟩
  obtain ⟨⟨b, n⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc cover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  refine ⟨x, sign b, ε, x.2, by cases b <;> simp [sign], hε, ?_⟩
  intro y hy hyb
  have hyC : (⟨y, hy⟩ : P) ∈ C (b,n) := hball hyb
  exact le_of_tendsto ((hq ⟨y, hy⟩).const_mul (sign b))
    (eventually_atTop.2 ⟨n, fun m hm => mem_iInter₂.1 hyC m hm⟩)

theorem solution_aux (f : ℝ → ℝ) (hf : Hyp f) : ∃ c : ℝ, ∀ x : ℝ, deriv f x = c := by
  let E := {x | deriv f x ∉ ({1, -1} : Set ℝ)}
  have no_exception : ¬ E.Nonempty := by
    intro hE
    obtain ⟨p, s, ε, hp, hs, hε, hbound⟩ := local_bound hf.1 isClosed_closure hE.closure
    have hpb : p ∈ Metric.ball p ε := Metric.mem_ball_self hε
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have avoids : ∀ x ∈ Metric.ball p ε, deriv f x ≠ s := by
      intro x hx he
      have hD : OrdConnected ((fun z => s * deriv f z) '' Metric.ball p ε) :=
        (convex_ball p ε).ordConnected.image_hasDerivWithinAt
          (f := fun z => s * f z) (fun z _ => ((hf.1 z).hasDerivAt.const_mul s).hasDerivWithinAt)
      have hp' : s * deriv f p ∈ (fun z => s * deriv f z) '' Metric.ball p ε := ⟨p, hpb, rfl⟩
      have hx' : (1:ℝ) ∈ (fun z => s * deriv f z) '' Metric.ball p ε := ⟨x, hx, by simp only [he, hss]⟩
      obtain ⟨z, hz, heq⟩ := hD.out hp' hx'
        (show (3/4:ℝ) ∈ Icc (s * deriv f p) 1 from ⟨by linarith [hbound p hp hpb], by norm_num⟩)
      have hzE : z ∈ E := by
        intro h
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases hs with rfl | rfl <;> rcases h with h | h <;> linarith
      linarith [hbound z (subset_closure hzE) hz]
    obtain ⟨z, hz, hzE⟩ := mem_closure_iff.1 hp (Metric.ball p ε) Metric.isOpen_ball hpb
    have heq := deriv_of_affine (affine_of_ne hf hs hpb avoids) z hz
    apply hzE
    rcases hs with rfl | rfl <;> simp [heq]
  have hpm (x : ℝ) : deriv f x = 1 ∨ deriv f x = -1 := by
    have hm : deriv f x ∈ ({1,-1} : Set ℝ) := Classical.byContradiction fun h => no_exception ⟨x,h⟩
    simpa using hm
  refine ⟨deriv f 0, fun x => ?_⟩
  have hD := (ordConnected_univ (α := ℝ)).image_deriv (fun y _ => hf.1 y)
  by_contra h
  have h0 : (0:ℝ) ∈ uIcc (deriv f x) (deriv f 0) := by
    rcases hpm x with hx | hx <;> rcases hpm 0 with hy | hy <;>
      simp [hx, hy] at h ⊢
  obtain ⟨z, _, hz⟩ := hD.uIcc_subset (mem_image_of_mem _ (mem_univ x))
    (mem_image_of_mem _ (mem_univ 0)) h0
  have := hpm z
  norm_num [hz] at this

end MO436591

theorem OMA.solution : type_of% @OMA.S_mo_436591.main :=
  fun f hd hm => MO436591.solution_aux f ⟨hd, hm⟩
