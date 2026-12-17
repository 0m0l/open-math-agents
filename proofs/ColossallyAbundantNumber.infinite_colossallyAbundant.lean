import FormalConjectures.Wikipedia.ColossallyAbundantNumber
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Each positive exponent has a maximizer of sigma(n)/n^(1+eps); doubling beats any bounded n for small eps, so maximizers are unbounded. -/

open Filter ColossallyAbundantNumber
open scoped ArithmeticFunction.sigma Topology

noncomputable def sc (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma sh {n : ℕ} (hn : 0 < n) : (σ 1 n : ℝ) / n ≤ harmonic n := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one, Nat.cast_sum, Finset.sum_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := Finset.sum_congr rfl fun d hd => by
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
      field_simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd,
        Nat.divisor_le hd⟩) fun _ _ _ => by positivity

lemma st {ε : ℝ} (hε : 0 < ε) : Tendsto (sc ε) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ ε) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_rpow_atTop hε).inv_tendsto_atTop.add
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  refine tendsto_const_nhds.squeeze' (hb.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun n => by unfold sc; positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [sc, Function.comp, Real.rpow_add hnR, Real.rpow_one, ← div_div]
  gcongr
  exact (sh hn).trans (harmonic_le_one_add_log n)

lemma mx {ε : ℝ} (hε : 0 < ε) : ∃ n > 1, ∀ k > 1, sc ε k ≤ sc ε n := by
  have h2 : 0 < sc ε 2 := by
    rw [sc, show σ 1 2 = 3 by decide]
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((st hε).eventually (gt_mem_nhds h2))
  have h2m : 2 ∈ Finset.Icc 2 (N + 2) := by simp
  obtain ⟨n, hn, hm⟩ := Finset.exists_max_image _ (sc ε) ⟨2, h2m⟩
  refine ⟨n, (Finset.mem_Icc.1 hn).1, fun k hk => ?_⟩
  obtain h | h := le_total k (N + 2)
  · exact hm k (Finset.mem_Icc.2 ⟨hk, h⟩)
  · exact (hN k (by omega)).le.trans (hm 2 h2m)

lemma sd {n : ℕ} (hn : 0 < n) : 2 * σ 1 n < σ 1 (2 * n) := by
  have hsub : insert 1 (n.divisors.image (2 * ·)) ⊆ (2 * n).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_image, Nat.mem_divisors] at hd ⊢
    rcases hd with rfl | ⟨a, ⟨⟨b, hb⟩, _⟩, rfl⟩
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨b, by rw [hb]; ring⟩, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega),
    ← Finset.mul_sum] at this
  simp only [ArithmeticFunction.sigma_apply, pow_one]
  omega

lemma sx {n : ℕ} (hn : 0 < n) : Continuous (sc · n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sc
  fun_prop (disch := intros; positivity)

lemma ex (B : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ n ∈ Finset.Icc 2 B, sc ε n < sc ε (2 * n) := by
  refine ((Filter.eventually_all_finset _).2 fun n hn => ?_).exists_gt
  have hp : 0 < n := by have := (Finset.mem_Icc.1 hn).1; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hp
  refine (sx hp).continuousAt.eventually_lt (sx (by omega : 0 < 2 * n)).continuousAt ?_
  simp only [sc, add_zero, Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat]
  refine (div_lt_div_iff₀ hnR (by positivity)).2 ?_
  have hsig : 2 * (σ 1 n : ℝ) < (σ 1 (2 * n) : ℝ) := by exact_mod_cast sd hp
  linarith only [mul_lt_mul_of_pos_right hsig hnR]

theorem OMA.solution : type_of% @ColossallyAbundantNumber.infinite_colossallyAbundant := by
  by_contra h
  obtain ⟨B, hB⟩ := (Set.not_infinite.1 h).bddAbove
  obtain ⟨ε, hε, hs⟩ := ex B
  obtain ⟨n, hn, hm⟩ := mx hε
  exact (hm (2 * n) (by omega)).not_gt (hs n (Finset.mem_Icc.2 ⟨hn, hB ⟨hn, ε, hε, hm⟩⟩))
