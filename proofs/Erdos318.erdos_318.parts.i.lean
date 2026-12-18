import FormalConjectures.ErdosProblems.«318»

-- Problem: Erdős Problem 318 — i
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/318.lean:127 (declaration Erdos318.erdos_318.parts.i)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Shortened from the previously merged proof, same construction: `A` is the odd numbers and `2`.
Its density is `1 - 1/2 + 0`: below `b ≥ 3` it has one more element than the non-even numbers.
Take `f 2 = 1` and `f = -1` elsewhere. A vanishing sum without `2` is negative; with `2` it gives
`∑ 1/n = 1/2` over odd `n`, so the odd product `P` of those `n` is `2 * ∑ P/n`, which is even. -/

open Set in
theorem OMA.solution : type_of% @Erdos318.erdos_318.parts.i := by
  let A : Set ℕ := {n : ℕ | Odd n} ∪ {2}
  refine ⟨A, ⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub Nat.hasDensity_even).add
      tendsto_one_div_atTop_nhds_zero_nat
    rw [show (1 : ℝ) - 1 / 2 + 0 = 1 / 2 by norm_num] at this
    refine this.congr' (Filter.eventually_atTop.2 ⟨3, fun b hb => ?_⟩)
    have h1 := ncard_inter_add_ncard_diff_eq_ncard (Iio b) {n | Even n} (finite_Iio b)
    have h2 : A ∩ Iio b = insert 2 (Iio b \ {n | Even n}) := by
      ext x
      simp [A, ← Nat.not_even_iff_odd, Nat.even_iff]
      omega
    simp only [partialDensity, inter_univ, h2, ncard_Iio_nat, inter_comm _ (Iio b),
      ncard_insert_of_notMem (show 2 ∉ Iio b \ {n | Even n} by simp) ((finite_Iio b).diff)]
    have := congrArg ((↑) : ℕ → ℝ) h1
    have : (b : ℝ) ≠ 0 := by positivity
    push_cast [ncard_Iio_nat] at *
    field_simp
    linarith
  · simp only [Erdos318.P₁, not_forall, not_exists, not_and]
    refine ⟨fun n => if n = 2 then 1 else -1, fun h => ?_, fun h => ?_, fun x ⟨y, hy⟩ => ?_,
      fun S hS hSA hsum => ?_⟩
    · have := congr_fun h ⟨1, Or.inl odd_one, by decide⟩
      norm_num at this
    · have := congr_fun h ⟨2, Or.inr rfl, by decide⟩
      norm_num at this
    · by_cases y = 2 <;> simp_all
    by_cases h2 : 2 ∈ S
    · have hT (n) (hn : n ∈ S.erase 2) : Odd n :=
        (hSA (Finset.mem_of_mem_erase hn)).1.resolve_right (Finset.ne_of_mem_erase hn)
      set P := ∏ n ∈ S.erase 2, n
      have hs : ∑ n ∈ S.erase 2, (1 : ℝ) / n = 1 / 2 := by
        rw [← Finset.add_sum_erase S _ h2] at hsum
        rw [show ∑ x ∈ S.erase 2, (fun n => if n = 2 then (1 : ℝ) else -1) x / x =
          -∑ n ∈ S.erase 2, (1 : ℝ) / n by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun n hn => by simp [Finset.ne_of_mem_erase hn, neg_div]] at hsum
        norm_num at hsum ⊢
        linarith
      have := congrArg ((P : ℝ) * ·) hs
      simp only [Finset.mul_sum, mul_one_div] at this
      have : (P : ℝ) = 2 * ∑ n ∈ S.erase 2, ((P / n : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun n hn => Nat.cast_div (Finset.dvd_prod_of_mem (fun n => n) hn)
          (Nat.cast_ne_zero.2 (hT n hn).pos.ne')]
        linear_combination -2 * this
      exact Nat.not_even_iff_odd.2 (Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one hT)
        ⟨_, (by exact_mod_cast this : P = 2 * _).trans (two_mul _)⟩
    · exact (Finset.sum_neg (fun n hn => by
        simp [show n ≠ 2 by rintro rfl; exact h2 hn, neg_div]
        exact Nat.pos_of_ne_zero (hSA hn).2) hS).ne hsum
