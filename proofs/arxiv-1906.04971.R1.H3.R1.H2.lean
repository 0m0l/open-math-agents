import OMAReductions.R_arxiv_1906_04971_R1_H3_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_1906_04971_R1_H3_R1.H2 := by
  intro G inst μ hn hm w f W B C hb hc hw hs grow pos bd pay
  let P (v : G → ℝ) (x : G) := ∑' s, μ s * v (x*s)
  let u (n : ℕ) := P^[n] f
  let v (n : ℕ) := P^[n] W
  have vu (n : ℕ) : v (n+1) = P (v n) := Function.iterate_succ_apply' P n W
  have uu (n : ℕ) : u (n+1) = P (u n) := Function.iterate_succ_apply' P n f
  have bounds (n : ℕ) (x : G) : 0 ≤ v n x ∧ v n x ≤ B := by
    induction n generalizing x with
    | zero => exact ⟨pos x,bd x⟩
    | succ n ih =>
      rw [vu]
      have h := hm.mul_right B
      have le (s : G) := mul_le_mul_of_nonneg_left (ih (x*s)).2 (hn s)
      have nn (s : G) := mul_nonneg (hn s) (ih (x*s)).1
      refine ⟨tsum_nonneg nn,?_⟩
      exact ((Summable.of_nonneg_of_le nn le h.summable).tsum_le_tsum le h.summable).trans
        (le_of_eq (by rw [h.tsum_eq,one_mul]))
  have vs (n : ℕ) (x : G) : HasSum (fun s => μ s * v n (x*s)) (v (n+1) x) := by
    rw [vu]
    exact (Summable.of_nonneg_of_le (fun s => mul_nonneg (hn s) (bounds n _).1)
      (fun s => mul_le_mul_of_nonneg_left (bounds n (x*s)).2 (hn s)) (hm.mul_right B).summable).hasSum
  have us (n : ℕ) (h : ∀ x, |u n x| + v n x ≤ C * w x + W x) (x : G) :
      HasSum (fun s => μ s * u n (x*s)) (u (n+1) x) := by
    have le (s : G) : ‖μ s * u n (x*s)‖ ≤ (C+B) * (μ s * w (x*s)) := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn s),mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hn s)
      have hw' := mul_le_mul_of_nonneg_left (hw (x*s)) hb
      nlinarith only [h (x*s), (bounds n (x*s)).1, bd (x*s), hw']
    rw [uu]
    exact (Summable.of_norm_bounded ((hs x).mul_left (C+B)) le).hasSum
  have inv (n : ℕ) : (∀ x, |u n x| + v n x ≤ C * w x + W x) ∧
      ∀ x, |u n x - u (n+1) x| + v (n+1) x ≤ v n x := by
    induction n with
    | zero =>
      refine ⟨fun x => add_le_add_left (grow x) _,fun x => ?_⟩
      rw [uu,vu]
      exact pay x
    | succ n ih =>
      have b (x) : |u (n+1) x| + v (n+1) x ≤ C * w x + W x := by
        have h := abs_sub_abs_le_abs_sub (u (n+1) x) (u n x)
        rw [abs_sub_comm (u (n+1) x)] at h
        linarith only [h,ih.1 x,ih.2 x]
      refine ⟨b,fun x => ?_⟩
      rw [← le_sub_iff_add_le,← Real.norm_eq_abs]
      apply ((us n ih.1 x).sub (us (n+1) b x)).norm_le_of_bounded
        ((vs n x).sub (vs (n+1) x))
      intro s
      rw [← mul_sub,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn s)]
      exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (ih.2 (x*s))) (hn s)
  have tail (x : G) (n : ℕ) :
      ∑ i ∈ range n, dist (u i x) (u (i+1) x) ≤ B := by
    calc
      _ ≤ ∑ i ∈ range n, (v i x - v (i+1) x) := by
        refine sum_le_sum fun i _ => ?_
        rw [Real.dist_eq]
        exact le_sub_iff_add_le.mpr ((inv i).2 x)
      _ = v 0 x - v n x := sum_range_sub' (fun i => v i x) n
      _ ≤ B := (sub_le_self _ (bounds n x).1).trans (bounds 0 x).2
  refine ⟨u,rfl,?_,fun n => us n (inv n).1,fun x =>
    summable_of_sum_range_le (fun _ => dist_nonneg) (tail x),fun x =>
    Real.tsum_le_of_sum_range_le (fun _ => dist_nonneg) (tail x)⟩
  intro n x
  nlinarith only [(inv n).1 x,(bounds n x).1,bd x,mul_le_mul_of_nonneg_left (hw x) hb]
