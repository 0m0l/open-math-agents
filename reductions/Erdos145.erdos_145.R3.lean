import FormalConjectures.ErdosProblems.«145»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.R_Erdos145_erdos_145_R3

open Filter Erdos145
open scoped Topology BigOperators

-- Credit: @bigdegenenergy.

/-- Sublinear moments converge, with the individual gap densities recorded as well.
The densities are the finite-pattern input to the sublinear moment proof. -/
def H1 : Prop :=
  (∀ α : ℝ, 0 ≤ α → α < 1 → ∃ β : ℝ,
    Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α)
      atTop (𝓝 β)) ∧
  (∀ d : ℕ, ∃ ρ : ℝ,
    Tendsto (fun x : ℝ ↦ 1 / x * (( (A x).filter
      (fun n ↦ s (n + 1) - s n = d)).card : ℝ)) atTop (𝓝 ρ))

/-- The open input is boundedness, not convergence, of the normalized integer moments. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    1 / x * (∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ m) ≤ C

lemma converges_of_eventually_close {f : ℝ → ℝ}
    (h : ∀ ε > 0, ∃ (g : ℝ → ℝ) (b : ℝ), Tendsto g atTop (𝓝 b) ∧
      ∀ᶠ x in atTop, dist (f x) (g x) < ε) :
    ∃ b, Tendsto f atTop (𝓝 b) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨g, b, hg, hc⟩ := h (ε / 4) (by positivity)
  have hb : ∀ᶠ x in atTop, dist (g x) b < ε / 4 :=
    Metric.tendsto_nhds.mp hg _ (by positivity)
  refine ⟨f '' {x | dist (f x) (g x) < ε / 4 ∧ dist (g x) b < ε / 4}, ?_, ?_⟩
  · change f ⁻¹' (f '' _) ∈ (atTop : Filter ℝ)
    filter_upwards [hc, hb] with x hx hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have hxb := dist_triangle (f x) (g x) b
    have hyb := dist_triangle (f y) (g y) b
    have hxy := dist_triangle (f x) b (f y)
    rw [dist_comm b (f y)] at hxy
    linarith

private lemma cast_gap (n : ℕ) :
    ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) - s n : ℝ) := by
  exact Nat.cast_sub ((Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))

private lemma truncation (α : ℝ) (R : ℕ) (x : ℝ) :
    1 / x * (∑ n ∈ (A x).filter (fun n ↦ s (n + 1) - s n ≤ R),
      (s (n + 1) - s n : ℝ) ^ α) =
    ∑ d ∈ Finset.range (R + 1), (d : ℝ) ^ α *
      (1 / x * (((A x).filter (fun n ↦ s (n + 1) - s n = d)).card : ℝ)) := by
  let gap : ℕ → ℕ := fun n ↦ s (n + 1) - s n
  simp only [← cast_gap]
  change 1 / x * (∑ n ∈ (A x).filter (fun n ↦ gap n ≤ R), (gap n : ℝ) ^ α) = _
  have hf := Finset.sum_fiberwise_eq_sum_filter' (A x) (Finset.range (R + 1))
    gap (fun d ↦ (d : ℝ) ^ α)
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.sum_const, nsmul_eq_mul] at hf
  rw [← hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

private lemma truncated_limit (h : ∀ d : ℕ, ∃ ρ : ℝ,
    Tendsto (fun x : ℝ ↦ 1 / x * (((A x).filter
      (fun n ↦ s (n + 1) - s n = d)).card : ℝ)) atTop (𝓝 ρ)) (α : ℝ) (R : ℕ) :
    ∃ b : ℝ, Tendsto (fun x : ℝ ↦ 1 / x *
      ∑ n ∈ (A x).filter (fun n ↦ s (n + 1) - s n ≤ R),
        (s (n + 1) - s n : ℝ) ^ α) atTop (𝓝 b) := by
  choose ρ hρ using h
  refine ⟨∑ d ∈ Finset.range (R + 1), (d : ℝ) ^ α * ρ d, ?_⟩
  simp_rw [truncation]
  exact tendsto_finset_sum _ (fun d _ ↦ tendsto_const_nhds.mul (hρ d))

private lemma tail_bound (α : ℝ) (m R : ℕ) (hR : 0 < R) (hm : α < (m : ℝ))
    (x : ℝ) (hx : 0 < x) (C : ℝ)
    (hC : 1 / x * (∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ m) ≤ C) :
    dist (1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α)
      (1 / x * ∑ n ∈ (A x).filter (fun n ↦ s (n + 1) - s n ≤ R),
        (s (n + 1) - s n : ℝ) ^ α) ≤ C * (R : ℝ) ^ (α - m) := by
  let p : ℕ → Prop := fun n ↦ s (n + 1) - s n ≤ R
  let g : ℕ → ℝ := fun n ↦ (s (n + 1) - s n : ℝ)
  letI : DecidablePred p := fun n ↦ inferInstanceAs (Decidable (s (n + 1) - s n ≤ R))
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g]; rw [← cast_gap]; positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (A x) p (fun n ↦ g n ^ α)
  change dist (1 / x * ∑ n ∈ A x, g n ^ α)
    (1 / x * ∑ n ∈ (A x).filter p, g n ^ α) ≤ _
  rw [Real.dist_eq, ← hsplit, mul_add, add_sub_cancel_left, abs_of_nonneg]
  · have htail : (∑ n ∈ (A x).filter (fun n ↦ ¬p n), g n ^ α) ≤
        (R : ℝ) ^ (α - m) * (∑ n ∈ A x, g n ^ m) := by
      rw [Finset.mul_sum]
      calc
        (∑ n ∈ (A x).filter (fun n ↦ ¬p n), g n ^ α) ≤
            ∑ n ∈ (A x).filter (fun n ↦ ¬p n), (R : ℝ) ^ (α - m) * g n ^ m := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : R < s (i + 1) - s i := lt_of_not_ge (Finset.mem_filter.mp hi).2
          have hle : (R : ℝ) ≤ g i := by
            dsimp [g]
            rw [← cast_gap]
            exact_mod_cast hi'.le
          have hp : 0 < g i := lt_of_lt_of_le (by exact_mod_cast hR) hle
          calc
            g i ^ α = g i ^ (α - m) * g i ^ m := by
              rw [← Real.rpow_natCast (g i) m, ← Real.rpow_add hp]
              congr 1
              ring
            _ ≤ (R : ℝ) ^ (α - m) * g i ^ m := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hg i) _)
              exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hR) hle (sub_nonpos.mpr hm.le)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (hg i) _))
    calc
      _ ≤ 1 / x * ((R : ℝ) ^ (α - m) * ∑ n ∈ A x, g n ^ m) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (1 / x * ∑ n ∈ A x, g n ^ m) * (R : ℝ) ^ (α - m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ ↦ Real.rpow_nonneg (hg i) _))

theorem main : H1 → H2 → type_of% @Erdos145.erdos_145 := by
  intro h1 h2 α hα
  by_cases hsmall : α < 1
  · exact h1.1 α hα hsmall
  obtain ⟨m, hm⟩ := exists_nat_gt (max α 2)
  have hmα : α < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm2 : 2 ≤ m := by
    have h : (2 : ℝ) ≤ (m : ℝ) := (le_max_right α 2).trans hm.le
    exact_mod_cast h
  obtain ⟨C, hC, hbound⟩ := h2 m hm2
  apply converges_of_eventually_close
  intro ε hε
  have hlim : Tendsto (fun R : ℕ ↦ C * (R : ℝ) ^ (α - m)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hmα)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_apply, neg_sub, mul_zero] using tendsto_const_nhds.mul ht (a := C)
  have hev : ∀ᶠ R : ℕ in atTop, C * (R : ℝ) ^ (α - m) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  have hpos : ∀ᶠ R : ℕ in atTop, 0 < R := eventually_gt_atTop 0
  obtain ⟨R, hR, hεR⟩ := (hpos.and hev).exists
  obtain ⟨b, hb⟩ := truncated_limit h1.2 α R
  refine ⟨_, b, hb, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with x hx hboundx
  exact (tail_bound α m R hR hmα x hx C hboundx).trans_lt hεR

end OMA.R_Erdos145_erdos_145_R3
