import OMAStatements.S_oeis_a092687
import Mathlib
namespace CG
open Finset
def w (n k : ℕ) : ℕ := (n-k).choose k * 2^(n-2*k)
theorem wz {n k : ℕ} (h : n < 2*k) : w n k = 0 := by
  unfold w
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
@[simp] theorem wl (n : ℕ) : w n 0 = 2^n := by simp [w]
theorem ws (n k : ℕ) : w (n+2) (k+1) = 2 * w (n+1) (k+1) + w n k := by
  by_cases h : 2*k ≤ n
  · by_cases he : n = 2*k
    · subst n
      rw [wz (show 2*k+1 < 2*(k+1) by omega), mul_zero, zero_add]
      simp [w, show 2*k+2-(k+1)=k+1 by omega, show 2*k+2-2*(k+1)=0 by omega, show 2*k-k=k by omega]
    · unfold w
      rw [show n+2-(k+1)=n-k+1 by omega, show n+1-(k+1)=n-k by omega, Nat.choose_succ_succ', show n+2-2*(k+1)=n-2*k by omega, show n-2*k=(n+1-2*(k+1))+1 by omega, pow_succ]
      ring
  · rw [wz (show n+2 < 2*(k+1) by omega), wz (show n+1 < 2*(k+1) by omega), wz (show n < 2*k by omega)]
noncomputable def T (s : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n+1), (w n k : ℝ)*s^k
theorem tr (s : ℝ) (n m : ℕ) (hm : n/2+1 ≤ m) : T s n = ∑ k ∈ range m, (w n k : ℝ)*s^k := by
  unfold T
  have h (l : ℕ) (hl : n/2+1 ≤ l) : (∑ k ∈ range (n/2+1), (w n k : ℝ)*s^k) = ∑ k ∈ range l, (w n k : ℝ)*s^k := by
    apply sum_subset (range_mono hl)
    intro k _ hk
    have hn2 : ¬ k < n/2+1 := fun h => hk (mem_range.mpr h)
    have hkn : n < 2*k := by omega
    simp [wz hkn]
  exact (h (n+1) (by omega)).symm.trans (h m hm)
@[simp] theorem t0 (s : ℝ) : T s 0 = 1 := by
  simp [T]
@[simp] theorem t1 (s : ℝ) : T s 1 = 2 := by
  rw [tr s 1 1 (by decide)]
  norm_num
theorem tst (s : ℝ) (n : ℕ) : T s (n+2) = 2*T s (n+1) + s*T s n := by
  rw [tr s (n+2) (n+3) (by omega), tr s (n+1) (n+3) (by omega), tr s n (n+2) (by omega), sum_range_succ' (n := n+2), sum_range_succ' (n := n+2)]
  simp only [wl, Nat.cast_pow, Nat.cast_ofNat, pow_zero, mul_one, ws, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib, pow_succ, mul_add, mul_sum]
  simp only [mul_assoc, mul_comm]
  ring
open Filter
open scoped Topology
def a : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k : Fin ((n+1)/2+1), w (n+1) k * a k
termination_by n => n
decreasing_by have := k.isLt; omega
theorem ar (n : ℕ) (hn : 0 < n) : a n = ∑ k ∈ range (n/2+1), w n k * a k := by
  rcases n with _ | n
  · omega
  · rw [a]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => w (n+1) k * a k) ((n+1)/2+1)
theorem a0 : a 0 = 1 := by rw [a]
theorem a1 : a 1 = 2 := by decide +kernel
theorem tb (n : ℕ) : (2/3 : ℝ)*3^n ≤ T 3 n ∧ T 3 n ≤ 3^n := by
  refine Nat.twoStepInduction ?_ ?_ ?_ n
  · norm_num
  · norm_num
  · intro i hi hi'
    obtain ⟨hl,h₁⟩ := hi
    obtain ⟨hl',h₂⟩ := hi'
    rw [tst]
    simp only [pow_succ] at hl' h₂ ⊢
    exact ⟨by linarith, by linarith⟩
theorem bd (n : ℕ) : (3:ℝ)^n/((n:ℝ)+1) ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [a0]
    · norm_num [a1]
    · have hn : 0 < n+2 := by omega
      have hR := congrArg (fun t : ℕ => (t : ℝ)) (ar (n+2) hn)
      push_cast at hR
      have hT := tr (3 : ℝ) (n+2) ((n+2)/2+1) le_rfl
      have hC : (((n+2)/2 : ℕ) : ℝ) * 2 ≤ (n : ℝ)+2 := by
        exact_mod_cast (show (n+2)/2*2 ≤ n+2 by omega)
      have hd : (((n+2)/2 : ℕ) : ℝ)+1 ≤ (2/3)*(((n+2 : ℕ) : ℝ)+1) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      constructor
      · have hle : (3:ℝ)^(n+2)/(((n+2 : ℕ) : ℝ)+1) ≤ ((2/3)*3^(n+2))/((((n+2)/2 : ℕ) : ℝ)+1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          calc
            _ ≤ (3:ℝ)^(n+2)*((2/3)*(((n+2 : ℕ) : ℝ)+1)) := mul_le_mul_of_nonneg_left hd (by positivity)
            _ = _ := by ring
        refine hle.trans ((div_le_div_of_nonneg_right (tb (n+2)).1 (by positivity)).trans ?_)
        rw [hT, hR, sum_div]
        apply sum_le_sum
        intro k hk
        have hkn : k ≤ (n+2)/2 := by have := mem_range.mp hk; omega
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans (ih k (by omega)).1
        exact add_le_add_left (Nat.cast_le.mpr hkn) 1
      · rw [hR]
        refine (sum_le_sum (fun k hk => ?_)).trans (hT ▸ (tb (n+2)).2)
        have hks : k < n+2 := by have := mem_range.mp hk; omega
        exact mul_le_mul_of_nonneg_left (ih k hks).2 (Nat.cast_nonneg _)
theorem nrl : Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ)/n)) atTop (𝓝 3) := by
  have hp (n : ℕ) (hn : 0 < n) : ((3:ℝ)^n)^((1:ℝ)/n) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (n:ℝ)*(1/n) = 1 by field_simp, Real.rpow_one]
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((1:ℝ)/n)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add (1:ℝ) 1 (-1) (by norm_num)).comp ht
    simpa [Function.comp_def] using h
  have hl : Tendsto (fun n : ℕ => 3/(((n:ℝ)+1)^((1:ℝ)/n))) atTop (𝓝 3) := by
    have h := (tendsto_const_nhds (x := (3:ℝ))).div hb one_ne_zero
    change Tendsto (fun n : ℕ => 3/(((n:ℝ)+1)^((1:ℝ)/n))) atTop (𝓝 ((3:ℝ)/1)) at h
    rwa [div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn, ← Real.div_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (bd n).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn]
    exact Real.rpow_le_rpow (by positivity) (bd n).2 (by positivity)
end CG
open CG Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main := fun a h0 hr => by
  rw [show a = CG.a by
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [h0, a0]
      · rw [hr n hn, ar n hn]
        exact sum_congr rfl fun k hk => by rw [ih k (by have := mem_range.mp hk; omega)]; rfl]
  exact nrl
