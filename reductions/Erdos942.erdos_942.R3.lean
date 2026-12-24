import FormalConjectures.ErdosProblems.«942»

/-!
The upper and lower powers need not match. H1 asks only for some
polylogarithmic upper bound, and H2 for some positive power infinitely
often. The lower side is motivated by the simultaneous approximation
argument in https://www.erdosproblems.com/forum/thread/942#post-8340 .
The limsup of the normalized logarithm selects the common exponent.
-/
namespace OMA.R_Erdos942_erdos_942_R3
open Erdos942 Filter Topology Asymptotics

def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ C

def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ᶠ n : ℕ in atTop, Real.log n ^ a ≤ (erdos_942.h n : ℝ)


/-- Off a sequence realizing the limsup only the excess above it matters.
On that sequence use the absolute error to obtain both inequalities. -/
theorem limsup_error (u : ℕ → ℝ) (hu : atTop.IsBoundedUnder (· ≤ ·) u)
    (hl : atTop.IsCoboundedUnder (· ≤ ·) u) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      (∀ n, u n < limsup u atTop + o n) ∧
      (∃ᶠ n in atTop, limsup u atTop - o n < u n) := by
  classical
  let c := limsup u atTop
  obtain ⟨x, hx, htop⟩ := exists_seq_tendsto_limsup hl hu
  let v (n : ℕ) := if n ∈ Set.range x then |u n - c| else max (u n - c) 0
  have hv : Tendsto v atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (by unfold v; split <;> positivity)
    · intro a ha
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hx a ha
      have he : ∀ᶠ n in atTop, n ∉ (Finset.range m).image x := by
        rw [← Nat.cofinite_eq_atTop]
        exact Finset.eventually_cofinite_notMem _
      filter_upwards [he, eventually_lt_of_limsup_lt (lt_add_of_pos_right c ha) hu]
        with n hn hupper
      unfold v
      split
      · obtain ⟨i, rfl⟩ := ‹n ∈ Set.range x›
        have hi : m ≤ i := le_of_not_gt fun hi =>
          hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        simpa only [Real.dist_eq, Function.comp_apply] using hm i hi
      · exact max_lt (by linarith) ha
  let o (n : ℕ) := v n + 1 / ((n : ℝ) + 1)
  have hvo (n : ℕ) : v n < o n := lt_add_of_pos_right _ (by positivity)
  refine ⟨o, ?_, ?_, ?_⟩
  · simpa only [add_zero] using hv.add tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    have he : u n - c ≤ v n := by
      unfold v
      split
      · exact le_abs_self _
      · exact le_max_left _ _
    change u n < c + o n
    linarith [hvo n]
  · apply frequently_atTop.mpr
    intro N
    obtain ⟨i, hi⟩ := (htop.eventually (eventually_ge_atTop N)).exists
    refine ⟨x i, hi, ?_⟩
    have he : -(u (x i) - c) ≤ v (x i) := by
      rw [show v (x i) = |u (x i) - c| from if_pos ⟨i, rfl⟩]
      exact neg_le_abs _
    change c - o (x i) < u (x i)
    linarith [hvo (x i)]

theorem of_power_bounds (h : ℕ → ℕ)
    (upper : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (h n : ℝ) ≤ Real.log n ^ C)
    (lower : ∃ a : ℝ, 0 < a ∧ ∃ᶠ n : ℕ in atTop, Real.log n ^ a ≤ (h n : ℝ)) :
    ∃ c > 0, ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      (∀ᶠ n in atTop, h n < (Real.log n) ^ (c + o n)) ∧
      {n | h n > (Real.log n) ^ (c - o n)}.Infinite := by
  obtain ⟨C, hC⟩ := upper
  obtain ⟨a, ha, hfreq⟩ := lower
  let u (n : ℕ) := Real.logb (Real.log n) (h n)
  have hbase : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  have hu : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨max C 0, ?_⟩
    change ∀ᶠ n in atTop, u n ≤ max C 0
    filter_upwards [hbase, hC] with n hb hn
    by_cases hz : h n = 0
    · simp [u, hz]
    · exact ((Real.logb_le_iff_le_rpow hb (by positivity)).mpr hn).trans (le_max_left _ _)
  have hf : ∃ᶠ n in atTop, a ≤ u n := by
    refine (hfreq.and_eventually hbase).mono ?_
    rintro n ⟨hn, hb⟩
    exact (Real.le_logb_iff_rpow_le hb
      ((Real.rpow_pos_of_pos (zero_lt_one.trans hb) a).trans_le hn)).mpr hn
  have hl : atTop.IsCoboundedUnder (· ≤ ·) u := by
    refine ⟨a, fun b hbound => ?_⟩
    obtain ⟨n, h₁, h₂⟩ := (hf.and_eventually hbound).exists
    exact h₁.trans h₂
  let c := limsup u atTop
  have hc : 0 < c := ha.trans_le (le_limsup_of_frequently_le hf hu)
  obtain ⟨o, ho, hhigh, hlow⟩ := limsup_error u hu hl
  refine ⟨c, hc, o, (isLittleO_one_iff ℝ).mpr ho, ?_, ?_⟩
  · filter_upwards [hbase] with n hb
    by_cases hz : h n = 0
    · rw [hz, Nat.cast_zero]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
    · exact (Real.logb_lt_iff_lt_rpow hb (by positivity)).mp (hhigh n)
  · apply Nat.frequently_atTop_iff_infinite.mp
    refine (hlow.and_eventually (hbase.and (ho.eventually (gt_mem_nhds hc)))).mono ?_
    rintro n ⟨hn, hb, he⟩
    have hz : h n ≠ 0 := by
      intro hz
      have : u n = 0 := by simp [u, hz]
      exact (not_lt_of_ge (sub_nonneg.mpr he.le)) (hn.trans_eq this)
    exact (Real.lt_logb_iff_rpow_lt hb (by positivity)).mp hn

theorem main : H1 → H2 → type_of% @Erdos942.erdos_942 :=
  of_power_bounds erdos_942.h

end OMA.R_Erdos942_erdos_942_R3
