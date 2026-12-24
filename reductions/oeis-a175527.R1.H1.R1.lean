import OMAReductions.R_oeis_a175527_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A175527: sparse cyclic autocorrelations of a signed decimal word.
namespace OMA.R_oeis_a175527_R1_H1_R1
open Filter Finset
open scoped Topology
noncomputable section

/-- At each resolution choose a fixed spacing. Negative correlations are unrestricted.
The comparison involves two positions within one power, never successive powers. -/
def H1 : Prop :=
  let w (n : ℕ) := (Nat.digits 10 (13^n)).map (fun d => if d%2 = 1 then (1:ℝ) else -1)
  ∀ K : ℕ, 0 < K → ∃ h : ℕ, 0 < h ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a ∈ range K, ∀ b ∈ range K, a ≠ b →
      (∑ i ∈ range (w n).length,
        ((w n).rotate (a*h)).getD i 0 * ((w n).rotate (b*h)).getD i 0) ≤
          ((w n).length:ℝ) / K

/-- A finite second-moment inequality. Proved below. -/
def H2 : Prop :=
  ∀ (L K : ℕ) (f : ℕ → ℕ → ℝ) (s : ℝ), 0 < K →
    (∀ a ∈ range K, ∑ i ∈ range L, f a i = s) →
    (∀ a ∈ range K, ∀ i ∈ range L, f a i ^ 2 ≤ 1) →
    (∀ a ∈ range K, ∀ b ∈ range K, a ≠ b →
      (∑ i ∈ range L, f a i * f b i) ≤ (L:ℝ)/K) →
    K * s ^ 2 ≤ 2 * (L:ℝ)^2

theorem H2_holds : H2 := by
  intro L K f s hk sums diag cross
  have kp : (0:ℝ) < K := by positivity
  let g (i : ℕ) := ∑ a ∈ range K, f a i
  have gs : ∑ i ∈ range L, g i = (K:ℝ) * s := by
    unfold g
    rw [sum_comm,sum_congr rfl sums]
    simp
  have row (a : ℕ) (ha : a ∈ range K) :
      (∑ b ∈ range K, ∑ i ∈ range L, f a i * f b i) ≤ 2 * (L:ℝ) := by
    calc
      _ ≤ ∑ b ∈ range K, ((if a = b then (L:ℝ) else 0) + (L:ℝ)/K) := by
        refine sum_le_sum fun b hb => ?_
        by_cases e : a = b
        · subst b
          rw [if_pos rfl]
          apply le_add_of_le_of_nonneg _ (by positivity)
          calc
            _ ≤ ∑ _i ∈ range L, (1:ℝ) := sum_le_sum fun i hi => by
              rw [← sq]; exact diag a ha i hi
            _ = _ := by simp
        · rw [if_neg e,zero_add]
          exact cross a ha b hb e
      _ = _ := by
        rw [sum_add_distrib]
        simp [ha]
        field_simp
        ring
  have gsq : (∑ i ∈ range L, g i ^ 2) ≤ K * (2 * (L:ℝ)) := by
    calc
      _ = ∑ a ∈ range K, ∑ b ∈ range K, ∑ i ∈ range L, f a i * f b i := by
        simp only [g,sq,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ _a ∈ range K, 2*(L:ℝ) := sum_le_sum row
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s:=range L) (f:=g)
  rw [gs,card_range] at cs
  apply le_of_mul_le_mul_left _ kp
  nlinarith [cs.trans (mul_le_mul_of_nonneg_left gsq (Nat.cast_nonneg L))]

lemma word_sum (w : List ℝ) :
    (∑ i ∈ range w.length, w.getD i 0) = w.sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  have a : (∑ i : Fin w.length, w.get i) = w.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  exact (sum_congr rfl fun i _ => List.getD_eq_getElem w 0 i.isLt).trans a

theorem main : H1 → H2 → OMA.R_oeis_a175527_R1.H1 := by
  intro pairs energy
  let w (n : ℕ) := (Nat.digits 10 (13^n)).map (fun d => if d%2 = 1 then (1:ℝ) else -1)
  have bound : Tendsto (fun n => (w n).sum / (w n).length) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨K,hk⟩ := exists_nat_gt (2/ε^2)
    have k : (0:ℝ) < K := lt_trans (by positivity) hk
    have kp : 0 < K := by exact_mod_cast k
    rw [div_lt_iff₀ (by positivity)] at hk
    obtain ⟨h,_,hh⟩ := pairs K kp
    filter_upwards [hh] with n hn
    let L := (w n).length
    let f (a i : ℕ) := ((w n).rotate (a*h)).getD i 0
    have sf (a : ℕ) (_ : a ∈ range K) : (∑ i ∈ range L, f a i) = (w n).sum := by
      have b := word_sum ((w n).rotate (a*h))
      rw [List.length_rotate,((w n).rotate_perm _).sum_eq] at b
      exact b
    have df (a : ℕ) (_ : a ∈ range K) (i : ℕ) (hi : i ∈ range L) : f a i ^ 2 ≤ 1 := by
      have il : i < ((w n).rotate (a*h)).length := by
        rw [List.length_rotate]; exact mem_range.mp hi
      have m : f a i ∈ w n := by
        unfold f
        rw [List.getD_eq_getElem _ _ il, ← List.mem_rotate (n:=a*h)]
        exact List.getElem_mem _
      obtain ⟨d,_,e⟩ := List.mem_map.mp m
      rw [← e]
      split <;> norm_num
    have est := energy L K f (w n).sum kp sf df hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (w n).length by positivity)]
    change |(w n).sum| / (L:ℝ) < ε
    by_cases z : L = 0
    · simpa [z] using he
    have lp : (0:ℝ) < L := by positivity
    rw [div_lt_iff₀ lp]
    have a : |(w n).sum|^2 < (ε * L)^2 := by
      rw [sq_abs,mul_pow]
      apply lt_of_mul_lt_mul_left _ k.le
      exact est.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hk (by positivity))
    nlinarith [mul_pos he lp, abs_nonneg (w n).sum]
  have len : Tendsto (fun n => ((w n).length:ℝ)/n) atTop
      (𝓝 (Real.log 13 / Real.log 10)) := by
    simpa only [w,List.length_map] using OMA.R_oeis_a175527_R1.places
  have t := bound.mul len
  rw [zero_mul] at t
  apply t.congr'
  filter_upwards with n
  change (w n).sum / (w n).length * ((w n).length / (n:ℝ)) = (w n).sum / n
  by_cases z : (w n).length = 0
  · simp [List.length_eq_zero_iff.mp z]
  have p : (0:ℝ) < (w n).length := by positivity
  field_simp

end
end OMA.R_oeis_a175527_R1_H1_R1
