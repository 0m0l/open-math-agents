import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1

/-! Finite sieve logarithmic means via averaging shifts over one common period. -/

open Finset Filter
open scoped Classical

private noncomputable def wt (k : ℕ) : ℝ := ((↑(k+1) : ℝ))⁻¹

private noncomputable def S (f : ℕ → ℝ) (j m : ℕ) : ℝ :=
  ∑ k ∈ range m, f (k+j) * wt k

private lemma shiftBound (f : ℕ → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1)
    (j m : ℕ) : |S f j m - S f 0 m| ≤ (j : ℝ) := by
  have hw (k : ℕ) : 0 ≤ wt k := by unfold wt; positivity
  have hd (k : ℕ) : wt (k+1) ≤ wt k := by
    unfold wt
    exact inv_anti₀ (by positivity) (by push_cast; linarith)
  induction j with
  | zero => simp
  | succ j ih =>
    have aux (n : ℕ) :
        S f (j+1) n - S f j n - f (n+j) * wt n ∈
          Set.Icc (-1 : ℝ) (1 - wt n) := by
      induction n with
      | zero =>
        simp [S, wt, Set.mem_Icc]
        constructor <;> linarith [(hf j).1, (hf j).2]
      | succ n h =>
        simp only [S, sum_range_succ, show n + (j+1) = n+1+j by omega] at *
        constructor
        · linarith only [h.1, mul_nonneg (hf (n+1+j)).1 (sub_nonneg.mpr (hd n))]
        · linarith only [h.2, mul_nonneg (sub_nonneg.mpr (hf (n+1+j)).2)
            (sub_nonneg.mpr (hd n))]
    have step : |S f (j+1) m - S f j m| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith only [(aux m).1, mul_nonneg (hf (m+j)).1 (hw m)]
      · linarith only [(aux m).2, mul_le_of_le_one_left (hw m) (hf (m+j)).2]
    push_cast
    exact (abs_sub_le _ (S f j m) _).trans (by linarith)

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1_H2_R1.H1 := by
  intro q r hq mono _ J ε he
  let P (x : ℕ) := ∀ i < J, x < q i ∨ x % q i ≠ r i
  letI : DecidablePred P := fun x => Classical.propDecidable (P x)
  let f (k : ℕ) : ℝ := if P (k+1) then 1 else 0
  have hf (k : ℕ) : f k ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split <;> simp
  let D := ∏ i ∈ range J, q i
  have hD : 0 < D := prod_pos fun i _ => hq i
  let A := q J
  have per (k : ℕ) : f (k+A+D) = f (k+A) := by
    have hp : P (k+A+D+1) ↔ P (k+A+1) := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have hi' : q i < A := mono hi
      have dv : q i ∣ D := dvd_prod_of_mem q (mem_range.mpr hi)
      rw [show k+A+D+1 = k+A+1+D by omega, Nat.add_mod (k+A+1) D,
        Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod]
      simp [show ¬ k+A+1+D < q i by omega, show ¬ k+A+1 < q i by omega]
    simp only [f, hp]
  let C := ∑ j ∈ range D, f (A+j)
  have window (k : ℕ) : ∑ j ∈ range D, f (k+(A+j)) = C := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      have e := sum_range_succ' (fun j => f (k+(A+j))) D
      rw [sum_range_succ, ih, ← add_assoc k A D, per] at e
      simp only [show ∀ j, k+1+(A+j) = k+(A+(j+1)) by intros; omega]
      simpa using (add_right_cancel (show C + f (k+A) =
        (∑ j ∈ range D, f (k+(A+(j+1)))) + f (k+A) by simpa using e)).symm
  let B : ℝ := ∑ j ∈ range D, ((A+j : ℕ) : ℝ)
  have bound (m : ℕ) (hm : 1 ≤ m) :
      |(D : ℝ) * S f 0 m - C * Real.log m| ≤ B + |C| := by
    have avg : ∑ j ∈ range D, S f (A+j) m = C * (harmonic m : ℝ) := by
      unfold S
      rw [sum_comm]
      simp only [← sum_mul, window, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        wt, mul_sum]
    have err : |(D : ℝ) * S f 0 m - C * (harmonic m : ℝ)| ≤ B := by
      rw [← avg, show (D : ℝ) * S f 0 m = ∑ _j ∈ range D, S f 0 m by simp,
        ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_sub_comm]
      exact shiftBound f hf (A+j) m
    refine (abs_sub_le _ (C * (harmonic m : ℝ)) _).trans (add_le_add err ?_)
    rw [← mul_sub, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    have hl := (Real.log_le_log (show (0 : ℝ) < m by positivity)
      (show (m : ℝ) ≤ ↑(m+1) by push_cast; linarith)).trans (log_add_one_le_harmonic m)
    exact abs_le.mpr (by constructor <;> linarith [harmonic_le_one_add_log m])
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  let δ := (D : ℝ) * ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((B + |C|) / δ)))
  let M (m : ℕ) := ∑ k ∈ (Iic m).filter P, (k : ℝ)⁻¹ / Real.log m
  have close (m : ℕ) (hm : max 2 N ≤ m) : |(D : ℝ) * M m - C| ≤ δ := by
    have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have eq : M m = S f 0 m / Real.log m := by
      unfold M S
      rw [show Iic m = range (m+1) by ext i; simp,
        sum_filter, sum_range_succ', sum_div]
      simp only [Nat.cast_zero, inv_zero, zero_div, ite_self, add_zero]
      refine sum_congr rfl fun k _ => ?_
      unfold f wt
      split_ifs with h h' <;> first | simp only [one_mul, zero_mul, zero_div] <;> done | contradiction
    rw [eq, ← mul_div_assoc, div_sub' hlog.ne', mul_comm (Real.log m) C, abs_div, abs_of_pos hlog]
    refine (div_le_iff₀ hlog).mpr ?_
    have hn : (B + |C|) / δ ≤ Real.log m := hN m (by omega)
    rw [mul_comm δ]
    exact (bound m (by omega)).trans ((div_le_iff₀ hd).mp hn)
  refine ⟨max 2 N, ?_⟩
  intro m n hm hn
  change |M m - M n| ≤ ε
  apply le_of_mul_le_mul_left _ d
  rw [← abs_of_pos d, ← abs_mul, mul_sub, abs_of_pos d]
  exact (abs_sub_le _ C _).trans (by
    rw [abs_sub_comm C]
    have h := add_le_add (close m hm) (close n hn)
    unfold δ at h
    linarith only [h])
