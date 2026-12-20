import OMAReductions.R_oeis_a064537_R2
import Mathlib

/-!
# Proof of oeis-a064537.R2.H1

For any positive integer `y₀`, let `y_j = H^[j] y₀` where `H(y) = (5 * y + 2) / 3` and
`r_j = y_j % 3 ∈ {0, 1, 2}`. Since `3 * H(y) = 5 * y + (y % 3)`, the normalized sequence
`x_j = y_j * (3 / 5)^j` satisfies `x_{j+1} - x_j = (r_j / 5) * (3 / 5)^j`.
Setting `α = y₀ + ∑' k, (r_k / 5) * (3 / 5)^k > 0`, we obtain
`α * (5 / 3)^j - y_j = r_j / 5 + ∑' m, (r_{j+1+m} / 5) * (3 / 5)^(m+1)`.
Neither `r_{j+1+m} = 0` for all `m` nor `r_{j+1+m} = 2` for all `m` can occur, because
otherwise `3^m` would divide `y_{j+1}` (resp. `y_{j+1} + 1`) for all `m`. Hence the tail
lies strictly in `(0, 3 / 5)`.
-/
-- Credit: @longvvy

namespace OMA.R_oeis_a064537_R2

private lemma hStep_pos {y : ℕ} (hy : 0 < y) : 0 < (5 * y + 2) / 3 := by omega

private lemma iter_hStep_pos (y₀ : ℕ) (hy₀ : 0 < y₀) (j : ℕ) :
    0 < ((fun y : ℕ => (5 * y + 2) / 3)^[j] y₀) := by
  induction j with
  | zero => exact hy₀
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hStep_pos ih

private lemma three_mul_hStep (y : ℕ) : 3 * ((5 * y + 2) / 3) = 5 * y + y % 3 := by omega

private lemma pow_three_dvd_of_all_mod_zero (y₀ : ℕ) :
    ∀ (m k : ℕ),
      (∀ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[k + t] y₀) % 3 = 0) →
      3 ^ m ∣ ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀)
  | 0, k, _ => by simp
  | m + 1, k, h => by
    have hstep :
        ∀ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[(k + 1) + t] y₀) % 3 = 0 := by
      intro t
      rw [show (k + 1) + t = k + (t + 1) by omega]
      exact h (t + 1)
    have ih := pow_three_dvd_of_all_mod_zero y₀ m (k + 1) hstep
    have hmul : 3 ^ (m + 1) ∣ 3 * ((fun y : ℕ => (5 * y + 2) / 3)^[k + 1] y₀) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 3 ih
    have hk0 : ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀) % 3 = 0 := by simpa using h 0
    have heq : 3 * ((fun y : ℕ => (5 * y + 2) / 3)^[k + 1] y₀) =
        5 * ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀) := by
      rw [Function.iterate_succ_apply']
      linarith [three_mul_hStep ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀)]
    rw [heq] at hmul
    exact (Nat.Coprime.pow_left (m + 1) (by decide : Nat.Coprime 3 5)).dvd_of_dvd_mul_left hmul

private lemma pow_three_dvd_succ_of_all_mod_two (y₀ : ℕ) :
    ∀ (m k : ℕ),
      (∀ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[k + t] y₀) % 3 = 2) →
      3 ^ m ∣ (((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀) + 1)
  | 0, k, _ => by simp
  | m + 1, k, h => by
    have hstep :
        ∀ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[(k + 1) + t] y₀) % 3 = 2 := by
      intro t
      rw [show (k + 1) + t = k + (t + 1) by omega]
      exact h (t + 1)
    have ih := pow_three_dvd_succ_of_all_mod_two y₀ m (k + 1) hstep
    have hmul : 3 ^ (m + 1) ∣ 3 * (((fun y : ℕ => (5 * y + 2) / 3)^[k + 1] y₀) + 1) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 3 ih
    have hk2 : ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀) % 3 = 2 := by simpa using h 0
    have heq : 3 * (((fun y : ℕ => (5 * y + 2) / 3)^[k + 1] y₀) + 1) =
        5 * (((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀) + 1) := by
      rw [Function.iterate_succ_apply']
      linarith [three_mul_hStep ((fun y : ℕ => (5 * y + 2) / 3)^[k] y₀)]
    rw [heq] at hmul
    exact (Nat.Coprime.pow_left (m + 1) (by decide : Nat.Coprime 3 5)).dvd_of_dvd_mul_left hmul

private lemma exists_mod_ne_zero (y₀ : ℕ) (hy₀ : 0 < y₀) (k : ℕ) :
    ∃ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[k + t] y₀) % 3 ≠ 0 := by
  by_contra h
  push Not at h
  let yk := (fun y : ℕ => (5 * y + 2) / 3)^[k] y₀
  have hpos : 0 < yk := iter_hStep_pos y₀ hy₀ k
  have hdvd : 3 ^ yk ∣ yk := pow_three_dvd_of_all_mod_zero y₀ yk k h
  have hle : 3 ^ yk ≤ yk := Nat.le_of_dvd hpos hdvd
  have hlt : yk < 3 ^ yk := Nat.lt_pow_self (by decide : 1 < 3)
  omega

private lemma exists_mod_ne_two (y₀ : ℕ) (k : ℕ) :
    ∃ t : ℕ, ((fun y : ℕ => (5 * y + 2) / 3)^[k + t] y₀) % 3 ≠ 2 := by
  by_contra h
  push Not at h
  let yk := (fun y : ℕ => (5 * y + 2) / 3)^[k] y₀
  have hpos : 0 < yk + 1 := Nat.succ_pos yk
  have hdvd : 3 ^ (yk + 1) ∣ yk + 1 := pow_three_dvd_succ_of_all_mod_two y₀ (yk + 1) k h
  have hle : 3 ^ (yk + 1) ≤ yk + 1 := Nat.le_of_dvd hpos hdvd
  have hlt : yk + 1 < 3 ^ (yk + 1) := Nat.lt_pow_self (by decide : 1 < 3)
  omega

private lemma solution_aux : H1 := by
  intro y₀ hy₀
  let H : ℕ → ℕ := fun y => (5 * y + 2) / 3
  let y : ℕ → ℕ := fun k => H^[k] y₀
  let r : ℕ → ℕ := fun k => y k % 3
  let term : ℕ → ℝ := fun k => ((r k : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ k
  have hr_le : ∀ k, r k ≤ 2 := fun k => by
    have hlt : r k < 3 := Nat.mod_lt (y k) (by decide)
    omega
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k => by
    dsimp [term]
    positivity
  have hgeom : Summable (fun k : ℕ => (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 5 : ℝ)
  have hterm_le : ∀ k, term k ≤ (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ k := fun k => by
    dsimp [term]
    have hrk : ((r k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hr_le k
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ k := by positivity
    nlinarith
  have hsum_term : Summable term :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hgeom
  refine ⟨(y₀ : ℝ) + ∑' k : ℕ, term k, ?_, ?_⟩
  · have hy0R : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀
    have htsum_nn : 0 ≤ ∑' k : ℕ, term k := tsum_nonneg hterm_nonneg
    linarith
  · intro j
    let α : ℝ := (y₀ : ℝ) + ∑' k : ℕ, term k
    have hpref : ∀ n : ℕ, (y n : ℝ) * (3 / 5 : ℝ) ^ n = (y₀ : ℝ) + ∑ k ∈ Finset.range n, term k := by
      intro n
      induction n with
      | zero => simp [y, H]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        have hnat : 3 * y (n + 1) = 5 * y n + r n := by
          change 3 * H^[n + 1] y₀ = 5 * H^[n] y₀ + (H^[n] y₀) % 3
          rw [Function.iterate_succ_apply']
          exact three_mul_hStep (H^[n] y₀)
        have hreal : (3 : ℝ) * (y (n + 1) : ℝ) = 5 * (y n : ℝ) + ((r n : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hy_next : (y (n + 1) : ℝ) = (5 / 3 : ℝ) * (y n : ℝ) + ((r n : ℕ) : ℝ) / 3 := by
          linarith
        rw [hy_next, pow_succ]
        dsimp [term]
        ring
    have hsplit : (∑ k ∈ Finset.range j, term k) + ∑' m : ℕ, term (j + m) = ∑' k : ℕ, term k := by
      have h := hsum_term.sum_add_tsum_nat_add j
      have hcongr : (∑' m : ℕ, term (j + m)) = ∑' m : ℕ, term (m + j) :=
        tsum_congr fun m => by rw [Nat.add_comm]
      rw [hcongr]
      exact h
    have hrem_norm : α - (y j : ℝ) * (3 / 5 : ℝ) ^ j = ∑' m : ℕ, term (j + m) := by
      dsimp [α]
      rw [hpref j, ← hsplit]
      ring
    have hsum_shift : Summable (fun m : ℕ => term (j + m)) := by
      have h := (summable_nat_add_iff j).mpr hsum_term
      exact h.congr fun m => by rw [Nat.add_comm m j]
    have hscale : α * (5 / 3 : ℝ) ^ j - (y j : ℝ) =
        ∑' m : ℕ, ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m := by
      have hmul := congrArg (fun z : ℝ => (5 / 3 : ℝ) ^ j * z) hrem_norm
      have hlhs : (5 / 3 : ℝ) ^ j * (α - (y j : ℝ) * (3 / 5 : ℝ) ^ j) =
          α * (5 / 3 : ℝ) ^ j - (y j : ℝ) := by
        have hcancel : (5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ j = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          (5 / 3 : ℝ) ^ j * (α - (y j : ℝ) * (3 / 5 : ℝ) ^ j)
              = α * (5 / 3 : ℝ) ^ j - (y j : ℝ) * ((5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ j) := by ring
          _ = α * (5 / 3 : ℝ) ^ j - (y j : ℝ) := by rw [hcancel, mul_one]
      have hrhs : (5 / 3 : ℝ) ^ j * ∑' m : ℕ, term (j + m) =
          ∑' m : ℕ, ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m := by
        rw [← hsum_shift.tsum_mul_left]
        refine tsum_congr fun m => ?_
        dsimp [term]
        have hcancel : (5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ (j + m) = (3 / 5 : ℝ) ^ m := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num
        calc
          (5 / 3 : ℝ) ^ j * (((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ (j + m))
              = ((r (j + m) : ℕ) : ℝ) / 5 * ((5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ (j + m)) := by ring
          _ = ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m := by rw [hcancel]
      exact hlhs.symm.trans (hmul.trans hrhs)
    let tailFun : ℕ → ℝ := fun m => ((r (j + 1 + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ (m + 1)
    have hsum_tail_full : Summable (fun m : ℕ => ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m) := by
      have hsub : ∀ m, ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m = (5 / 3 : ℝ) ^ j * term (j + m) := by
        intro m
        dsimp [term]
        rw [pow_add]
        have hcancel : (5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc
          ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m
              = ((r (j + m) : ℕ) : ℝ) / 5 * ((5 / 3 : ℝ) ^ j * (3 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ m) := by
                rw [hcancel, one_mul]
          _ = (5 / 3 : ℝ) ^ j * (((r (j + m) : ℕ) : ℝ) / 5 * ((3 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ m)) := by
                ring
      simp_rw [hsub]
      exact hsum_shift.mul_left ((5 / 3 : ℝ) ^ j)
    have hsplit_one :
        ∑' m : ℕ, ((r (j + m) : ℕ) : ℝ) / 5 * (3 / 5 : ℝ) ^ m =
          ((r j : ℕ) : ℝ) / 5 + ∑' m : ℕ, tailFun m := by
      rw [← hsum_tail_full.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]
      congr 1
      refine tsum_congr fun m => ?_
      dsimp [tailFun]
      rw [show j + (m + 1) = j + 1 + m by omega]
    have hsum_tailFun : Summable tailFun := by
      have h' := (summable_nat_add_iff 1).mpr hsum_tail_full
      refine h'.congr fun m => ?_
      dsimp [tailFun]
      rw [show j + (m + 1) = j + 1 + m by omega]
    have htail_pos : 0 < ∑' m : ℕ, tailFun m := by
      obtain ⟨t, ht⟩ := exists_mod_ne_zero y₀ hy₀ (j + 1)
      have hrt : 0 < r (j + 1 + t) := by
        change (H^[j + 1 + t] y₀) % 3 ≠ 0 at ht
        dsimp [r, y]
        omega
      refine hsum_tailFun.tsum_pos (fun m => by dsimp [tailFun]; positivity) t ?_
      dsimp [tailFun]
      have hrtR : (0 : ℝ) < ((r (j + 1 + t) : ℕ) : ℝ) := by exact_mod_cast hrt
      positivity
    have hmaj_sum : Summable (fun m : ℕ => (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    have hmaj_val : ∑' m : ℕ, (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ (m + 1) = 3 / 5 := by
      have hg : ∑' m : ℕ, (3 / 5 : ℝ) ^ m = (1 - 3 / 5 : ℝ)⁻¹ :=
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      have hstep : ∀ m : ℕ, (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ (m + 1) =
          ((2 / 5 : ℝ) * (3 / 5 : ℝ)) * (3 / 5 : ℝ) ^ m := fun m => by
        rw [pow_succ']
        ring
      simp_rw [hstep, tsum_mul_left, hg]
      norm_num
    have htail_lt : ∑' m : ℕ, tailFun m < 3 / 5 := by
      rw [← hmaj_val]
      obtain ⟨t, ht⟩ := exists_mod_ne_two y₀ (j + 1)
      have hrt : r (j + 1 + t) < 2 := by
        have hlt3 : r (j + 1 + t) < 3 := Nat.mod_lt _ (by decide)
        change (H^[j + 1 + t] y₀) % 3 ≠ 2 at ht
        dsimp [r, y]
        omega
      refine hsum_tailFun.tsum_lt_tsum (i := t) (fun m => ?_) ?_ hmaj_sum
      · dsimp [tailFun]
        have hrm : ((r (j + 1 + m) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hr_le (j + 1 + m)
        have hpow : 0 ≤ (3 / 5 : ℝ) ^ (m + 1) := by positivity
        nlinarith
      · dsimp [tailFun]
        have hrtR : ((r (j + 1 + t) : ℕ) : ℝ) < 2 := by exact_mod_cast hrt
        have hpow : 0 < (3 / 5 : ℝ) ^ (t + 1) := by positivity
        nlinarith
    change ((r j : ℕ) : ℝ) / 5 < α * (5 / 3 : ℝ) ^ j - (y j : ℝ) ∧
      α * (5 / 3 : ℝ) ^ j - (y j : ℝ) < ((r j : ℕ) : ℝ) / 5 + 3 / 5
    rw [hscale, hsplit_one]
    constructor <;> linarith

end OMA.R_oeis_a064537_R2

theorem OMA.solution : OMA.R_oeis_a064537_R2.H1 :=
  OMA.R_oeis_a064537_R2.solution_aux
