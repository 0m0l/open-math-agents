import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The pair correlation step follows from a balance of one binary digit of the orbit.

Let `m = D + 1`. The residue `u (k + D) % 4` is a function of `u k % 2 ^ (m + 1)`. A change of the
top digit, from `r` to `2 ^ m + r`, adds `2 * 3 ^ D` to `f^[D] r`, and so it exchanges the classes
`1` and `3` modulo `4`. It does not change the class of `r` modulo `4` when `D ≥ 1`. Thus the excess
of the pairs `(1, 1)` over the pairs `(1, 3)` at distance `D` is at most the sum, over the residues
`r < 2 ^ m` with `r % 4 = 1`, of the difference between the number of times the orbit visits
`r` and `2 ^ m + r` modulo `2 ^ (m + 1)`.

`H1` : for the residues `r` with `r % 8 = 1`, the digit `m` of `u k` is balanced in total.
`H2` : for the residues `r` with `r % 8 = 5`, the digit `m` of `u k` is balanced in total.

Both steps concern the single orbit of `2` and remain open here.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- Digit `m` of the orbit is balanced over the residues `1` modulo `8`. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
    |(((range K).filter fun k => u k % 2 ^ (m + 1) = r).card : ℝ) -
      (((range K).filter fun k => u k % 2 ^ (m + 1) = 2 ^ m + r).card : ℝ)| ≤ η * K

/-- Digit `m` of the orbit is balanced over the residues `5` modulo `8`. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 5),
    |(((range K).filter fun k => u k % 2 ^ (m + 1) = r).card : ℝ) -
      (((range K).filter fun k => u k % 2 ^ (m + 1) = 2 ^ m + r).card : ℝ)| ≤ η * K

lemma orbit_add (k D : ℕ) : u (k + D) = f^[D] (u k) := by
  show f^[k + D] 2 = f^[D] (f^[k] 2)
  rw [Nat.add_comm k D, Function.iterate_add_apply]

lemma low_lift (D x : ℕ) : f^[D] x % 4 = f^[D] (x % 2 ^ (D + 1 + 1)) % 4 := by
  have h := OMA.R_mse_158293_R1.iterate_dyadic_shift D (x % 2 ^ (D + 1 + 1))
    (2 * (x / 2 ^ (D + 1 + 1)))
  have e : x % 2 ^ (D + 1 + 1) + 2 ^ (D + 1) * (2 * (x / 2 ^ (D + 1 + 1))) = x := by
    rw [← Nat.mul_assoc, ← pow_succ]
    exact Nat.mod_add_div x _
  rw [e] at h
  rw [h, show 2 * 3 ^ D * (2 * (x / 2 ^ (D + 1 + 1))) = 4 * (3 ^ D * (x / 2 ^ (D + 1 + 1)))
    by ring]
  omega

lemma top_flip (D s : ℕ) : f^[D] (2 ^ (D + 1) + s) % 4 = (f^[D] s + 2) % 4 := by
  have h := OMA.R_mse_158293_R1.iterate_dyadic_shift D s 1
  rw [mul_one, mul_one, Nat.add_comm s] at h
  have hthree : 3 ^ D % 2 = 1 := by simp [Nat.pow_mod]
  rw [h]
  omega

lemma top_mod (D s : ℕ) (hD : 1 ≤ D) : (2 ^ (D + 1) + s) % 4 = s % 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, D = j + 1 := ⟨D - 1, by omega⟩
  rw [pow_succ, pow_succ]
  omega

lemma low_mod (D v : ℕ) : v % 2 ^ (D + 1 + 1) % 4 = v % 4 := by
  apply Nat.mod_mod_of_dvd
  have : 2 ^ 2 ∣ 2 ^ (D + 1 + 1) := pow_dvd_pow 2 (by omega)
  simpa using this

/-- The excess of the pairs `(1, 1)` is bounded by the imbalance of digit `D + 1`. -/
lemma excess (D K : ℕ) (hD : 1 ≤ D) :
    (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 1).card : ℝ) ≤
      (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 3).card : ℝ) +
      (∑ r ∈ (range (2 ^ (D + 1))).filter (fun r => r % 8 = 1),
        |(((range K).filter fun k => u k % 2 ^ (D + 1 + 1) = r).card : ℝ) -
          (((range K).filter fun k => u k % 2 ^ (D + 1 + 1) = 2 ^ (D + 1) + r).card : ℝ)|) +
      (∑ r ∈ (range (2 ^ (D + 1))).filter (fun r => r % 8 = 5),
        |(((range K).filter fun k => u k % 2 ^ (D + 1 + 1) = r).card : ℝ) -
          (((range K).filter fun k => u k % 2 ^ (D + 1 + 1) = 2 ^ (D + 1) + r).card : ℝ)|) := by
  set M := 2 ^ (D + 1) with hM
  set Q := 2 ^ (D + 1 + 1) with hQ
  let w : ℕ → ℝ := fun v => if v % 4 = 1 then 1 else if v % 4 = 3 then -1 else 0
  let F : ℕ → ℝ := fun r => if r % 4 = 1 then w (f^[D] r) else 0
  let N : ℕ → ℝ := fun r => (((range K).filter fun k => u k % Q = r).card : ℝ)
  have hQM : Q = M + M := by rw [hQ, hM, pow_succ]; omega
  -- Step 1: the difference of the two counts is a sum over the orbit.
  have s1 : (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 1).card : ℝ) -
      (((range K).filter fun k => u k % 4 = 1 ∧ u (k + D) % 4 = 3).card : ℝ) =
      ∑ k ∈ range K, F (u k % Q) := by
    rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have a : (u k % Q) % 4 = u k % 4 := low_mod D (u k)
    have b : f^[D] (u k % Q) % 4 = u (k + D) % 4 := by
      rw [orbit_add, low_lift D (u k)]
    simp only [F, w, a, b]
    by_cases c1 : u k % 4 = 1 <;> by_cases c2 : u (k + D) % 4 = 1 <;>
      by_cases c3 : u (k + D) % 4 = 3 <;> simp [c1, c2, c3] <;> omega
  -- Step 2: the sum over the orbit is a sum over the residues modulo `Q`.
  have maps : ∀ k ∈ range K, u k % Q ∈ range Q :=
    fun k _ => mem_range.mpr (Nat.mod_lt _ (by rw [hQ]; positivity))
  have s2 : ∑ k ∈ range K, F (u k % Q) = ∑ r ∈ range Q, N r * F r := by
    rw [← sum_fiberwise_of_maps_to' maps F]
    apply sum_congr rfl
    intro r _
    simp only [N, sum_const, nsmul_eq_mul]
  -- Step 3: pair `r` with `M + r`.
  have flipF : ∀ s, F (M + s) = - F s := by
    intro s
    have t := top_mod D s hD
    have g := top_flip D s
    rw [← hM] at t g
    simp only [F, w, t]
    by_cases c1 : s % 4 = 1
    · simp only [c1, if_true]
      have : f^[D] s % 4 = 0 ∨ f^[D] s % 4 = 1 ∨ f^[D] s % 4 = 2 ∨ f^[D] s % 4 = 3 := by omega
      rcases this with h | h | h | h
      · have : f^[D] (M + s) % 4 = 2 := by omega
        simp [h, this]
      · have : f^[D] (M + s) % 4 = 3 := by omega
        simp [h, this]
      · have : f^[D] (M + s) % 4 = 0 := by omega
        simp [h, this]
      · have : f^[D] (M + s) % 4 = 1 := by omega
        simp [h, this]
    · simp [c1]
  have s3 : ∑ r ∈ range Q, N r * F r = ∑ s ∈ range M, F s * (N s - N (M + s)) := by
    rw [hQM, sum_range_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [flipF]
    ring
  -- Step 4: bound each term.
  have s4 : ∑ s ∈ range M, F s * (N s - N (M + s)) ≤
      ∑ s ∈ range M, ((if s % 8 = 1 then |N s - N (M + s)| else 0) +
        (if s % 8 = 5 then |N s - N (M + s)| else 0)) := by
    apply sum_le_sum
    intro s _
    have hw : ∀ v, w v = 1 ∨ w v = -1 ∨ w v = 0 := by
      intro v
      simp only [w]
      split_ifs <;> simp
    by_cases c1 : s % 4 = 1
    · have hF : F s = w (f^[D] s) := by simp [F, c1]
      have c8 : s % 8 = 1 ∨ s % 8 = 5 := by omega
      rw [hF]
      rcases c8 with c | c
      · have c' : ¬ s % 8 = 5 := by omega
        rw [if_pos c, if_neg c', add_zero]
        rcases hw (f^[D] s) with h | h | h <;> rw [h]
        · linarith [le_abs_self (N s - N (M + s))]
        · linarith [neg_abs_le (N s - N (M + s))]
        · simp
      · have c' : ¬ s % 8 = 1 := by omega
        rw [if_neg c', if_pos c, zero_add]
        rcases hw (f^[D] s) with h | h | h <;> rw [h]
        · linarith [le_abs_self (N s - N (M + s))]
        · linarith [neg_abs_le (N s - N (M + s))]
        · simp
    · have hF : F s = 0 := by simp [F, c1]
      rw [hF, zero_mul]
      apply add_nonneg <;> split_ifs <;> simp
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at s4
  have := s1.trans (s2.trans s3)
  linarith

theorem main : H1 → H2 → OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 η hη
  have hη2 : 0 < η / 2 := by positivity
  have e1 := (tendsto_add_atTop_nat 1).eventually (h1 _ hη2)
  have e2 := (tendsto_add_atTop_nat 1).eventually (h2 _ hη2)
  filter_upwards [e1, e2, eventually_ge_atTop 1] with D a b hD
  filter_upwards [a, b] with K a b
  have := excess D K hD
  linarith

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1
