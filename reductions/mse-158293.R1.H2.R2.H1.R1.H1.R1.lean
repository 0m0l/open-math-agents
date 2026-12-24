import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Windows with few odd terms are rare if two kinds of pair correlation are not positive in the limit.

Let `x v` be `1` if `v % 4 = 1`, `-1` if `v % 4 = 3`, and `0` if `v` is even. The identity
`3 * (v % 2) + x v + 2 * (f v % 2) = 2 + 2 * (v % 2)` shows that a window of length `L` with fewer
than `(2/3-η)L` odd terms has a sum of `x` that is larger than `3ηL - 2`. The second moment of the
window sums is a sum of pair correlations of `x` along the orbit. Only an upper bound on the
correlation at large distances `D` is needed.

`H1` : after a term that is `1` modulo `4`, the class `1` at distance `D` does not exceed the
class `3` by a positive frequency.
`H2` : after a term that is `3` modulo `4`, the class `3` at distance `D` does not exceed the
class `1` by a positive frequency.

Each step involves two terms of the orbit at one distance, and no window. The two steps are
sufficient for the target. The converse is not claimed. Both steps concern the single orbit of `2`
and remain open here.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- After a term that is `1` modulo `4`, class `1` does not dominate class `3` at distance `D`. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 1).card : ℝ) ≤
    (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 3).card : ℝ) + η * K

/-- After a term that is `3` modulo `4`, class `3` does not dominate class `1` at distance `D`. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k => u k % 4 = 3 ∧ u (k + D) % 4 = 3).card : ℝ) ≤
    (((range K).filter fun k => u k % 4 = 3 ∧ u (k + D) % 4 = 1).card : ℝ) + η * K

section
/- `x` is the sign of an odd residue modulo `4`, and `0` on even numbers. The hypothesis `hx`
records this formula. -/
variable {x : ℕ → ℝ} (hx : ∀ v, x v = if v % 4 = 1 then 1 else if v % 4 = 3 then -1 else 0)
include hx

lemma x_abs (v : ℕ) : |x v| ≤ 1 := by
  rw [hx]
  split_ifs <;> norm_num

lemma step_identity (v : ℕ) :
    3 * ((v % 2 : ℕ) : ℝ) + x v + 2 * ((f v % 2 : ℕ) : ℝ) = 2 + 2 * ((v % 2 : ℕ) : ℝ) := by
  have h : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have a : v % 2 = 0 := by omega
    have b : f v % 2 = 1 := by unfold f; split_ifs <;> omega
    rw [a, b]; norm_num [hx, h]
  · have a : v % 2 = 1 := by omega
    have b : f v % 2 = 0 := by unfold f; split_ifs <;> omega
    rw [a, b]; norm_num [hx, h]
  · have a : v % 2 = 0 := by omega
    have b : f v % 2 = 1 := by unfold f; split_ifs <;> omega
    rw [a, b]; norm_num [hx, h]
  · have a : v % 2 = 1 := by omega
    have b : f v % 2 = 1 := by unfold f; split_ifs <;> omega
    rw [a, b]; norm_num [hx, h]

lemma window_identity (k L : ℕ) :
    3 * ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) + ∑ i ∈ range L, x (u (k + i)) +
      2 * ((u (k + L) % 2 : ℕ) : ℝ) = 2 * L + 2 * ((u k % 2 : ℕ) : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : u (k + (L + 1)) = f (u (k + L)) := Function.iterate_succ_apply' _ _ _
    have h := step_identity hx (u (k + L))
    rw [sum_range_succ, sum_range_succ, hs]
    push_cast at ih h ⊢
    linarith

/-- A window with few odd terms has a large sum of signs. -/
lemma low_window {k L : ℕ} {η : ℝ} (hL : 2 ≤ η * L)
    (h : ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η) * (L : ℝ)) :
    2 * (η * L) ≤ ∑ i ∈ range L, x (u (k + i)) := by
  have e := window_identity hx k L
  have a : ((u (k + L) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : u (k + L) % 2 ≤ 1)
  have b : (0 : ℝ) ≤ ((u k % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

end

lemma shift_le (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (K i : ℕ) :
    ∑ k ∈ range K, b (k + i) ≤ ∑ k ∈ range K, b k + 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := sum_range_succ (fun k => b (k + i)) K
    have h2 := sum_range_succ' (fun k => b (k + i)) K
    have h3 : ∑ k ∈ range K, b (k + 1 + i) = ∑ k ∈ range K, b (k + (i + 1)) :=
      sum_congr rfl fun k _ => by rw [show k + 1 + i = k + (i + 1) by omega]
    rw [h1, h3] at h2
    have h4 := abs_le.mp (hb (K + i))
    have h5 := abs_le.mp (hb (0 + i))
    push_cast
    linarith [h4.2, h5.1]

/-- The second moment of window sums is controlled by pair correlations at distances `≥ D₀`. -/
lemma energy (y : ℕ → ℝ) (hy : ∀ n, |y n| ≤ 1) (D₀ L K : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hC : ∀ D ∈ range L, D₀ ≤ D → ∑ k ∈ range K, y k * y (k + D) ≤ E * K) :
    ∑ k ∈ range K, (∑ i ∈ range L, y (k + i)) ^ 2 ≤
      2 * D₀ * L * K + (L : ℝ) ^ 2 * (E * K + 2 * L) := by
  have hyy (m n : ℕ) : |y m * y n| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hy m) (abs_nonneg _) (hy n)
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have ord : ∀ i j : ℕ, i ≤ j → j < L → ∑ k ∈ range K, y (k + i) * y (k + j) ≤
      (E * K + 2 * L) + (if i < j + D₀ ∧ j < i + D₀ then (K : ℝ) else 0) := by
    intro i j hij hj
    by_cases hc : i < j + D₀ ∧ j < i + D₀
    · rw [if_pos hc]
      have : ∑ k ∈ range K, y (k + i) * y (k + j) ≤ ∑ _k ∈ range K, (1 : ℝ) :=
        sum_le_sum fun k _ => (abs_le.mp (hyy _ _)).2
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      nlinarith [mul_nonneg hE K0]
    · rw [if_neg hc, add_zero]
      have hD : D₀ ≤ j - i := by omega
      have s := shift_le (fun k => y k * y (k + (j - i))) (fun _ => hyy _ _) K i
      have t := hC (j - i) (mem_range.mpr (by omega)) hD
      have e : ∑ k ∈ range K, y (k + i) * y (k + i + (j - i)) =
          ∑ k ∈ range K, y (k + i) * y (k + j) :=
        sum_congr rfl fun k _ => by rw [show k + i + (j - i) = k + j by omega]
      simp only [e] at s
      have hi : (i : ℝ) ≤ L := by exact_mod_cast (by omega : i ≤ L)
      linarith
  have pair : ∀ i ∈ range L, ∀ j ∈ range L, ∑ k ∈ range K, y (k + i) * y (k + j) ≤
      (E * K + 2 * L) + (if i < j + D₀ ∧ j < i + D₀ then (K : ℝ) else 0) := by
    intro i hi j hj
    rcases le_total i j with h | h
    · exact ord i j h (mem_range.mp hj)
    · have := ord j i h (mem_range.mp hi)
      simp only [and_comm (a := j < i + D₀)] at this
      simpa only [mul_comm (y (_ + j))] using this
  have near : ∀ i ∈ range L, ∑ j ∈ range L, (if i < j + D₀ ∧ j < i + D₀ then (K : ℝ) else 0) ≤
      2 * D₀ * K := by
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ K0
    have sub : (range L).filter (fun j => i < j + D₀ ∧ j < i + D₀) ⊆ Ico (i + 1 - D₀) (i + D₀) := by
      intro j hj
      have := (mem_filter.mp hj).2
      rw [mem_Ico]
      omega
    have c := card_le_card sub
    rw [Nat.card_Ico] at c
    exact_mod_cast (by omega : ((range L).filter (fun j => i < j + D₀ ∧ j < i + D₀)).card ≤ 2 * D₀)
  calc
    _ = ∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range K, y (k + i) * y (k + j) := by
      simp only [pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ range L, ∑ j ∈ range L,
        ((E * K + 2 * L) + (if i < j + D₀ ∧ j < i + D₀ then (K : ℝ) else 0)) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj
    _ ≤ ∑ _i ∈ range L, (L * (E * K + 2 * L) + 2 * D₀ * K) := by
      apply sum_le_sum
      intro i hi
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith [near i hi]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring

/-- The correlation of signs is a signed sum of four pair counts. -/
lemma correlation {x : ℕ → ℝ}
    (hx : ∀ v, x v = if v % 4 = 1 then 1 else if v % 4 = 3 then -1 else 0) (D K : ℕ) :
    ∑ k ∈ range K, x (u k) * x (u (k + D)) =
    (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 1).card : ℝ) -
    (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 3).card : ℝ) +
    ((((range K).filter fun k => u k % 4 = 3 ∧ u (k + D) % 4 = 3).card : ℝ) -
    (((range K).filter fun k => u k % 4 = 3 ∧ u (k + D) % 4 = 1).card : ℝ)) := by
  simp only [← sum_boole, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [hx, hx]
  by_cases a : u k % 4 = 1 <;> by_cases b : u k % 4 = 3 <;>
    by_cases c : u (k + D) % 4 = 1 <;> by_cases d : u (k + D) % 4 = 3 <;>
    first
    | omega
    | simp [a, b, c, d]

theorem main : H1 → H2 → OMA.R_mse_158293_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ v, x v =
      if v % 4 = 1 then 1 else if v % 4 = 3 then -1 else 0 := ⟨_, fun _ => rfl⟩
  have hε : 0 < η ^ 3 / 2 := by positivity
  obtain ⟨D₀, hD⟩ := eventually_atTop.mp ((h1 _ hε).and (h2 _ hε))
  filter_upwards [eventually_ge_atTop ⌈2 / η⌉₊, eventually_ge_atTop ⌈2 * D₀ / η ^ 3⌉₊,
    eventually_gt_atTop 0] with L a b L0
  have hL : 2 ≤ η * L := by
    have := Nat.ceil_le.mp a
    rw [div_le_iff₀ hη] at this
    linarith
  have hL2 : 2 * (D₀ : ℝ) ≤ η ^ 3 * L := by
    have := Nat.ceil_le.mp b
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have L0' : (0 : ℝ) < L := by exact_mod_cast L0
  have ev : ∀ᶠ K : ℕ in atTop, ∀ D ∈ range L, D₀ ≤ D →
      ∑ k ∈ range K, x (u k) * x (u (k + D)) ≤ η ^ 3 * K := by
    refine (Filter.eventually_all_finset _).mpr fun D _ => ?_
    by_cases hd : D₀ ≤ D
    · filter_upwards [(hD D hd).1, (hD D hd).2] with K p q _
      rw [correlation hx]
      linarith
    · exact Eventually.of_forall fun K h => absurd h hd
  filter_upwards [ev, eventually_ge_atTop ⌈2 * L / η ^ 3⌉₊] with K hC c
  have hK : 2 * (L : ℝ) ≤ η ^ 3 * K := by
    have := Nat.ceil_le.mp c
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have en := energy (fun k => x (u k)) (fun _ => x_abs hx _) D₀ L K (η ^ 3) (by positivity) hC
  set S := (range K).filter fun k =>
    ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η) * (L : ℝ) with hS
  have low : (S.card : ℝ) * (2 * (η * L)) ^ 2 ≤
      ∑ k ∈ range K, (∑ i ∈ range L, x (u (k + i))) ^ 2 := by
    calc
      _ = ∑ _k ∈ S, (2 * (η * L)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (∑ i ∈ range L, x (u (k + i))) ^ 2 :=
        sum_le_sum fun k hk =>
          pow_le_pow_left₀ (by positivity) (low_window hx hL (mem_filter.mp hk).2) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have t1 : 2 * (D₀ : ℝ) * L * K ≤ η ^ 3 * L * L * K := by gcongr
  have t2 : (L : ℝ) ^ 2 * (η ^ 3 * K + 2 * L) ≤ (L : ℝ) ^ 2 * (η ^ 3 * K + η ^ 3 * K) := by gcongr
  have pos : 0 < (2 * (η * L)) ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ pos
  have extra : 0 ≤ η ^ 3 * (L : ℝ) ^ 2 * K := by positivity
  nlinarith [low, en, t1, t2, extra]

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1
