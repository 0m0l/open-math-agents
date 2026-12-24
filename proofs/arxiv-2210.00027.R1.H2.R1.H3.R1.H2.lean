import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private noncomputable def weight {ι : Type} (I : Finset ι) (D : ℕ) (x y : ι → ℂ) : ℝ :=
  Complex.normSq ((∑ r ∈ I, x r * conj (y r)) / (D:ℂ))

private theorem weight_swap {ι : Type} (I : Finset ι) (D : ℕ) (x y : ι → ℂ) :
    weight I D x y = weight I D y x := by
  have e : (∑ r ∈ I, x r * conj (y r)) / (D:ℂ) =
      conj ((∑ r ∈ I, y r * conj (x r)) / (D:ℂ)) := by
    simp [map_sum,mul_comm]
  unfold weight
  rw [e,Complex.normSq_conj]

private theorem weights_sum {ι κ : Type} [DecidableEq κ] (I : Finset ι) (D : ℕ)
    (hd : 0 < D) (K : Finset κ) (W : κ → ι → ℂ)
    (hw : ∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0)
    (x : ι → ℂ) (hx : ∑ r ∈ I, x r * conj (x r) = D) :
    (∑ j ∈ K, weight I D x (W j)) ≤ 1 := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let c (j) := (∑ r ∈ I, x r * conj (W j r)) / (D:ℂ)
  let y (r) := x r - ∑ j ∈ K, c j * W j r
  have hy (j) (hj : j ∈ K) : ∑ r ∈ I, y r * conj (W j r) = 0 := by
    unfold y
    simp_rw [sub_mul,sum_mul,mul_assoc]
    rw [sum_sub_distrib,sum_comm (s := I) (t := K)]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem j hj]
    · rw [hw j hj j hj,if_pos rfl]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd').symm
    · intro k hk hkj
      rw [hw k hk j hj,if_neg hkj,mul_zero]
  have orth : (∑ r ∈ I, y r * conj (y r)) = ∑ r ∈ I, y r * conj (x r) := by
    conv_lhs =>
      arg 2
      ext r
      rhs
      unfold y
    simp only [map_sub,map_sum,map_mul,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := I) (t := K)]
    refine sub_eq_self.mpr (sum_eq_zero fun j hj => ?_)
    simp_rw [mul_left_comm (y _) (conj (c j)),← mul_sum,hy j hj,mul_zero]
  have e : (∑ r ∈ I, y r * conj (x r)) =
      (D:ℂ) - (∑ j ∈ K, (weight I D x (W j):ℂ)) * (D:ℂ) := by
    unfold y
    simp_rw [sub_mul,sum_mul,mul_assoc]
    rw [sum_sub_distrib,hx,sum_comm (s := I) (t := K)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,show (weight I D x (W j):ℂ) = c j * conj (c j) from (Complex.mul_conj _).symm,
      mul_assoc]
    congr 1
    unfold c
    rw [map_div₀,map_natCast,div_mul_cancel₀ _ hd',map_sum]
    simp [mul_comm]
  have pos : 0 ≤ (∑ r ∈ I, y r * conj (y r)).re := by
    simp only [Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [orth,e,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re] at pos
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using sub_nonneg.mp pos)
    (by exact_mod_cast hd : (0:ℝ) < D)

private theorem weighted {ι : Type} (S : Finset ι) (w b : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i ≤ 1) (p : ℝ) (hp : 2 < p) :
    |∑ i ∈ S, w i * b i|^p ≤ ∑ i ∈ S, w i * |b i|^p := by
  have ha : |∑ i ∈ S, w i * b i| ≤ ∑ i ∈ S, w i * |b i| := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact sum_congr rfl fun i h => by rw [abs_mul,abs_of_nonneg (hw i h)]
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)) ?_
  have h := (convexOn_rpow (show 1 ≤ p by linarith)).map_add_sum_le
    (p := fun i => |b i|) hw (sub_add_cancel 1 _) (fun i _ => abs_nonneg (b i))
    (sub_nonneg.mpr hs) (show (0:ℝ) ∈ Set.Ici 0 by simp)
  simpa only [smul_eq_mul,Real.zero_rpow (show p ≠ 0 by linarith),mul_zero,zero_add] using h

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1.H2 := by
  intro p hp I D hd K E b W V hw hv B
  let w (n j) := weight I D (V n) (W j)
  have row (n) (hn : n ∈ E) : ∑ j ∈ K, w n j ≤ 1 :=
    weights_sum I D hd K W hw (V n) (by simpa using hv n hn n hn)
  have col (j) (hj : j ∈ K) : ∑ n ∈ E, w n j ≤ 1 := by
    unfold w
    simp_rw [weight_swap I D _ (W j)]
    exact weights_sum I D hd E V hv (W j) (by simpa using hw j hj j hj)
  have e (n) : (∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2 =
      ((∑ j ∈ K, w n j * b j:ℝ):ℂ) := by
    unfold B
    simp_rw [sum_mul]
    conv_lhs =>
      lhs
      arg 2
      ext r
      rw [sum_comm]
    rw [sum_comm,sum_div,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    unfold w weight
    rw [Complex.ofReal_mul,← Complex.mul_conj,map_div₀,map_natCast,map_sum,div_mul_div_comm,
      ← pow_two,div_mul_eq_mul_div,sum_mul_sum,sum_mul]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [map_mul,starRingEnd_self_apply]
    ring
  simp_rw [e,Complex.ofReal_re]
  refine le_trans (sum_le_sum (fun n hn => weighted K (w n) b
    (fun j _ => Complex.normSq_nonneg _) (row n hn) p hp)) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (col j hj)
