import FormalConjectures.ErdosProblems.«697»

/-! The centered counting error is periodic. The membership periodicity
uses the same factorial period as the proof by VinnyMo in PR #752. -/

open Filter Set Nat

theorem OMA.solution : type_of% @Erdos697.density_exists := by
  classical
  intro m α
  let B := Real.exp ((m : ℝ) ^ α)
  let T := (⌈B⌉₊).factorial
  let S := {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n}
  let N (n : ℕ) : ℝ := count (· ∈ S) n
  let c := N T / T
  let g (n : ℕ) := ‖N n - n * c‖
  have hT : 0 < T := factorial_pos _
  have hp (n : ℕ) : n + T ∈ S ↔ n ∈ S := exists_congr fun d => and_congr_right fun _ =>
    and_congr_right fun hd => (Nat.dvd_add_iff_left (dvd_factorial
      (by exact_mod_cast zero_lt_one.trans hd.1) (lt_ceil.mpr hd.2).le)).symm
  have h (n : ℕ) : N (n + T) = N n + T * c := by
    simp [N, c, count_add' _ n, hp, mul_div_cancel₀, hT.ne']
  have periodic : g.Periodic T := fun n => by
    simp [g, h]
    ring_nf
  obtain ⟨M, hM⟩ := ((finite_Iio T).image g).bddAbove
  change ∃ d, HasDensity S d
  refine ⟨c, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
    (eventually_atTop.2 ⟨1, ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat M))⟩
  intro n hn
  have card : (S ∩ univ ∩ Iio n).ncard = count (· ∈ S) n := by
    simp [count_eq_card_filter_range, ← ncard_coe_finset, inter_def, and_comm]
  rw [partialDensity, card, univ_inter, ncard_Iio_nat, div_sub' (by positivity),
    norm_div, Real.norm_natCast]
  gcongr
  exact hM ⟨_, n.mod_lt hT, periodic.map_mod_nat n⟩
