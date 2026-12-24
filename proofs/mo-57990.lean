import OMAStatements.S_mo_57990
import Mathlib.Tactic

open OMA.S_mo_57990 Finset
open scoped RealInnerProductSpace

private theorem rowSq {i j k} (x : Triple i j k) : ‖row x‖^2 = 3 := by
  rw [EuclideanSpace.real_norm_sq_eq]

  simp only [row, WithLp.ofLp_toLp]
  simp
  simp [pairs, Finset.card_insert_of_notMem]

private theorem oneStep {i j k} (b : Tables i j k) (p : Triple i j k → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    let u := ∑ x, p x • row x
    ‖b + row (pick fun x => ‖b+row x‖^2)‖^2 ≤ ‖b+u‖^2 + 3 := by
  dsimp only
  let v := pick fun x => ‖b+row x‖^2
  have hmin (x : Triple i j k) : ‖b+row v‖^2 ≤ ‖b+row x‖^2 :=
    (Finset.exists_min_image univ (fun y : Triple i j k => ‖b+row y‖^2) univ_nonempty).choose_spec.2 x (mem_univ x)
  have hle := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (hmin x) (hp x))
  rw [← sum_mul,hs,one_mul] at hle
  apply hle.trans
  simp_rw [norm_add_sq_real,rowSq,mul_add]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,hs,one_mul,one_mul,inner_sum]
  simp_rw [real_inner_smul_right]
  have hd : (∑ x, p x * (2 * ⟪b,row x⟫)) = 2* ∑ x, p x * ⟪b,row x⟫ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [hd]
  nlinarith [sq_nonneg ‖∑ x, p x • row x‖]

theorem OMA.solution : type_of% @OMA.S_mo_57990.main := by
  intro i j k N a p hp hs
  dsimp only
  let u := ∑ x, p x • row x
  induction N with
  | zero => simp [sample,counts]
  | succ N ih =>
    let old := counts (sample a N)
    let b := old - ((N : ℝ)+1) • a
    have h := oneStep b p hp hs
    change ‖b + row (pick fun x => ‖b+row x‖^2)‖^2 ≤ ‖b+u‖^2+3 at h
    have bound : ‖b+u‖ ≤ ((N : ℝ)+1)*‖u-a‖ + Real.sqrt (3*(N : ℝ)) := by
      have he : b+u = (old-(N : ℝ) • a) + (u-a) := by dsimp [b]; rw [add_smul,one_smul]; abel
      rw [he]
      have hi := ih.2
      change ‖old-(N : ℝ) • a‖ ≤ (N : ℝ)*‖u-a‖ + Real.sqrt (3*(N : ℝ)) at hi
      linarith [norm_add_le (old-(N : ℝ) • a) (u-a)]
    have hsqrt : Real.sqrt (3*(N : ℝ)) ≤ Real.sqrt (3*((N : ℝ)+1)) := by
      apply Real.sqrt_le_sqrt
      linarith
    have final : ‖b + row (pick fun x => ‖b+row x‖^2)‖ ≤
        ((N : ℝ)+1)*‖u-a‖ + Real.sqrt (3*((N : ℝ)+1)) := by
      have hsq := mul_self_le_mul_self (norm_nonneg _) bound
      have hc : 0 ≤ ((N : ℝ)+1)*‖u-a‖ := by positivity
      have hm := mul_le_mul_of_nonneg_left hsqrt hc
      nlinarith [Real.sq_sqrt (show 0 ≤ 3*(N : ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ 3*((N : ℝ)+1) by positivity),
        Real.sqrt_nonneg (3*((N : ℝ)+1)), norm_nonneg (b + row (pick fun x => ‖b+row x‖^2))]
    constructor
    · simp [sample,ih.1]
    · simp only [sample,counts,List.map_cons,List.sum_cons,Nat.cast_succ]
      change ‖row (pick fun x => ‖b+row x‖^2) + old - ((N : ℝ)+1) • a‖ ≤ _
      convert final using 2
      dsimp [b]
      abel
