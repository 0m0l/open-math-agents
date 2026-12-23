import FormalConjectures.ErdosProblems.«295»

/-! Short proof of `Erdos295.exists_k`: locate the first harmonic crossing of `1`
by direct induction (avoiding `Nat.find`) and expand the remainder via greedy
Egyptian-fraction descent. Original formalization by @eitanteperman (#343);
previous shortening by @jacklarmer. SPDX-License-Identifier: Apache-2.0. -/

open Finset

private lemma egypt (a : ℕ) : ∀ b K, 0 < K → a * K < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b K hK hab
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨∅, by simp⟩
    have := Nat.div_add_mod (b + a - 1) a
    have := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
    set d := (b + a - 1) / a
    have hKd : K < d := by by_contra! h; have := Nat.mul_le_mul_left a h; omega
    obtain ⟨S, hS, hs⟩ := ih (a * d - b) (by omega) (b * d) d (by omega)
      (Nat.mul_lt_mul_of_pos_right (by have := Nat.le_mul_of_pos_right a hK; omega) (by omega))
    refine ⟨insert d S, fun s h => (mem_insert.1 h).elim (· ▸ hKd) (hKd.trans <| hS s ·), ?_⟩
    rw [sum_insert fun h => lt_irrefl d (hS d h), hs, Nat.cast_sub (by omega)]
    have : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    push_cast; field_simp; ring

theorem OMA.solution : type_of% @Erdos295.exists_k := by
  intro N
  set M := max N 2
  let f : ℕ → ℚ := fun i => 1 / i
  let p (m : ℕ) := ∑ i ∈ Ico M (M + m), f i
  have hex : ∃ k, p k < 1 ∧ 1 ≤ p (k + 1) := by
    obtain ⟨m, hR⟩ := (Filter.tendsto_atTop.1
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => by positivity).1
        fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff M).1 h)) 1).exists
    have hm : 1 ≤ p m := (Rat.cast_le (K := ℝ)).1 <| by
      simpa [p, f, sum_Ico_eq_sum_range, add_comm] using hR
    clear hR
    induction m with
    | zero => norm_num [p] at hm
    | succ m ih => by_cases h : 1 ≤ p m; exact ih h; exact ⟨m, lt_of_not_ge h, hm⟩
  obtain ⟨k, hk, hk1⟩ := hex
  set r := 1 - p k; set a := r.num.toNat
  have ha : 0 < r.num := Rat.num_pos.2 (sub_pos.2 hk)
  have hr : (a : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le, Rat.num_div_den]
  have hle : a * (M + k) ≤ r.den := by
    have := sum_Ico_succ_top (by omega : M ≤ M + k) f
    have h1 : (a : ℚ) / r.den ≤ f (M + k) := by
      rw [hr]; dsimp [p, r] at *; rw [← add_assoc] at hk1; linarith
    rw [div_le_div_iff₀ (by exact_mod_cast r.den_pos) (by positivity), one_mul] at h1
    exact_mod_cast h1
  obtain ⟨S, hS, hsum⟩ := egypt a r.den (M + k - 1) (by omega)
    (by have := r.den_pos; rw [Nat.mul_sub_one]; omega)
  let e := (Ico M (M + k) ∪ S).orderIsoOfFin rfl
  refine ⟨_, fun i => e i, fun i => (mem_union.1 (e i).2).elim
    (fun h => (le_max_left N 2).trans (mem_Ico.1 h).1) (fun h => by have := hS _ h; dsimp; omega),
    e.strictMono, ?_⟩
  have hq : ∑ s ∈ Ico M (M + k) ∪ S, f s = 1 := by
    rw [sum_union (disjoint_left.2 fun s hs hs' => by
      have := (mem_Ico.1 hs).2; have := hS s hs'; omega), hsum, hr]; dsimp [p, r]; ring
  have hreal : ∑ s ∈ Ico M (M + k) ∪ S, (1 / s : ℝ) = 1 := by
    simpa [f] using congrArg (Rat.cast : ℚ → ℝ) hq
  exact (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).trans ((sum_coe_sort _ _).trans hreal)
