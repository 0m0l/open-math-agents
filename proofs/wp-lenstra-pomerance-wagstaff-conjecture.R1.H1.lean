import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1

-- Credit: @Oceanswave

/-!
Proves `wp-lenstra-pomerance-wagstaff-conjecture.R1.H1`: proves strict monotonicity of `mersenne`,
derives the exact sandwich `E(⌊log₂ x⌋₊) ≤ mersennePrimeCount x ≤ E(⌊log₂ x⌋₊) + 1` for `x ≥ 4`,
squeezes `log₂ ⌊log₂ x⌋₊ / log₂ (log₂ x) → 1`, and concludes via
`Asymptotics.isEquivalent_of_tendsto_one`.
-/

open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

private lemma q1 : StrictMono mersenne := by
  intro a b z24
  simp only [mersenne]
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have h2 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) z24
  omega

private lemma q2 {x : ℝ} (hx : 4 ≤ x) :
    ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card ≤
      mersennePrimeCount x ∧
    mersennePrimeCount x ≤
      ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card + 1 := by
  set N : ℕ := ⌊Real.logb 2 x⌋₊
  have z0 : (1 : ℝ) < 2 := by norm_num
  have z2 : (0 : ℝ) < 2 := by norm_num
  have z1 : (2 : ℝ) ≠ 1 := by norm_num
  have z3 : (0 : ℝ) < x := by linarith
  have z22 : (2 : ℝ) ≤ Real.logb 2 x := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one z0]
      norm_num
    exact h4.symm.le.trans (Real.logb_le_logb_of_le z0 (by norm_num) hx)
  have z17 : (N : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
  have z18 : Real.logb 2 x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 x)
  have z9 : (2 : ℝ) ^ N ≤ x := by
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x := Real.rpow_le_rpow_of_exponent_le (by norm_num) z17
      _ = x := Real.rpow_logb z2 z1 z3
  have z23 : x < (2 : ℝ) ^ (N + 1) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb z2 z1 z3).symm
      _ < (2 : ℝ) ^ ((N : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt z0 z18
      _ = (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (N + 1) := Real.rpow_natCast 2 (N + 1)
  set A : Set ℕ := {m : ℕ | (m : ℝ) < x ∧ m.Prime ∧ ∃ k : ℕ, m = mersenne k}
  set S₁ : Finset ℕ := (Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)
  set S₂ : Finset ℕ := (Finset.range (N + 2)).filter (fun p => (mersenne p).Prime)
  have z21 : ((S₁.image mersenne : Finset ℕ) : Set ℕ) ⊆ A := by
    rintro m hm
    rw [Finset.mem_coe, Finset.mem_image] at hm
    obtain ⟨p, hpS₁, rfl⟩ := hm
    obtain ⟨z16, hp_pr⟩ := Finset.mem_filter.mp hpS₁
    have z20 : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp z16)
    refine ⟨?_, hp_pr, p, rfl⟩
    have z8 : mersenne p < 2 ^ p := by
      simp only [mersenne]
      have := Nat.one_le_pow p 2 (by decide)
      omega
    have z7 : 2 ^ p ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) z20
    have z4 : (mersenne p : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast lt_of_lt_of_le z8 z7
    exact lt_of_lt_of_le z4 z9
  have z5 : A ⊆ ((S₂.image mersenne : Finset ℕ) : Set ℕ) := by
    rintro m ⟨z25, z19, k, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z19⟩, rfl⟩
    by_contra hge
    have hk : N + 2 ≤ k := by omega
    have z6 : 2 ^ (N + 1) ≤ mersenne k := by
      simp only [mersenne]
      have h1 : 2 ^ (N + 1) + 1 ≤ 2 ^ (N + 1) + 2 ^ (N + 1) := by
        have := Nat.one_le_pow (N + 1) 2 (by decide)
        omega
      have z26 : 2 ^ (N + 1) + 2 ^ (N + 1) = 2 ^ (N + 2) := by ring
      have h3 : 2 ^ (N + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have z4 : (2 : ℝ) ^ (N + 1) ≤ (mersenne k : ℝ) := by exact_mod_cast z6
    linarith
  have z10 : A.Finite := (Finset.finite_toSet (S₂.image mersenne)).subset z5
  have z13 : S₁.card ≤ A.ncard := by
    have z15 := Set.ncard_le_ncard z21 z10
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective S₁ q1.injective] at z15
  have z14 : A.ncard ≤ S₂.card := by
    have z15 := Set.ncard_le_ncard z5 (Finset.finite_toSet (S₂.image mersenne))
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective S₂ q1.injective] at z15
  have z12 : S₂.card ≤ S₁.card + 1 := by
    have z11 : S₂ = (insert (N + 1) (Finset.range (N + 1))).filter
        (fun p => (mersenne p).Prime) := by
      simp only [S₂, Finset.range_add_one]
    rw [z11, Finset.filter_insert]
    by_cases hpr : (mersenne (N + 1)).Prime
    · rw [if_pos hpr]
      exact Finset.card_insert_le (N + 1) S₁
    · rw [if_neg hpr]
      exact Nat.le_succ S₁.card
  exact ⟨z13, le_trans z14 z12⟩

theorem OMA.solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1.H1 := by
  intro h2
  apply Asymptotics.isEquivalent_of_tendsto_one
  set c : ℝ := Real.exp Real.eulerMascheroniConstant
  have z7 : 0 < c := Real.exp_pos _
  have z0 : (1 : ℝ) < 2 := by norm_num
  have z4 : Tendsto (fun x : ℝ => Real.logb 2 x) atTop atTop :=
    Real.tendsto_logb_atTop z0
  have z10 : Tendsto (fun x : ℝ => Real.logb 2 (Real.logb 2 x)) atTop atTop :=
    z4.comp z4
  have z12 : Tendsto (fun x : ℝ => ⌊Real.logb 2 x⌋₊) atTop atTop :=
    (tendsto_nat_floor_atTop (α := ℝ)).comp z4
  have z21 : Tendsto (fun x : ℝ =>
      (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ)) atTop (𝓝 c) :=
    h2.comp z12
  have z16 : Tendsto (fun x : ℝ => (Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp z10
  have z13 : Tendsto (fun x : ℝ =>
      Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) / Real.logb 2 (Real.logb 2 x)) atTop (𝓝 1) := by
    have z20 : Tendsto (fun x : ℝ => 1 - (Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub z16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z20 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have z3 : (2 : ℝ) ≤ Real.logb 2 x := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one z0]
          norm_num
        exact h4.symm.le.trans (Real.logb_le_logb_of_le z0 (by norm_num) hx)
      set N : ℕ := ⌊Real.logb 2 x⌋₊
      have z6 : 2 ≤ N := Nat.le_floor z3
      have z26 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast z6
      have z27 : Real.logb 2 x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 x)
      have z18 : Real.logb 2 x ≤ 2 * (N : ℝ) := by linarith
      have z1 : 0 < Real.logb 2 (Real.logb 2 x) :=
        Real.logb_pos z0 (by linarith)
      have z24 : Real.logb 2 (Real.logb 2 x) ≤ 1 + Real.logb 2 (N : ℝ) := by
        calc Real.logb 2 (Real.logb 2 x)
            ≤ Real.logb 2 (2 * (N : ℝ)) :=
              Real.logb_le_logb_of_le z0 (by linarith) z18
          _ = Real.logb 2 2 + Real.logb 2 (N : ℝ) :=
              Real.logb_mul (by norm_num) (by linarith)
          _ = 1 + Real.logb 2 (N : ℝ) := by rw [Real.logb_self_eq_one z0]
      rw [show (1 : ℝ) - (Real.logb 2 (Real.logb 2 x))⁻¹ =
          (Real.logb 2 (Real.logb 2 x) - 1) / Real.logb 2 (Real.logb 2 x) by
        field_simp [z1.ne']]
      exact div_le_div_of_nonneg_right (by linarith) z1.le
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have z3 : (2 : ℝ) ≤ Real.logb 2 x := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one z0]
          norm_num
        exact h4.symm.le.trans (Real.logb_le_logb_of_le z0 (by norm_num) hx)
      set N : ℕ := ⌊Real.logb 2 x⌋₊
      have z6 : 2 ≤ N := Nat.le_floor z3
      have z19 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have z22 : (N : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
      have z1 : 0 < Real.logb 2 (Real.logb 2 x) :=
        Real.logb_pos z0 (by linarith)
      exact (div_le_one z1).mpr (Real.logb_le_logb_of_le z0 z19 z22)
  let z2 : ℝ → ℝ := fun x =>
    ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ)) *
      (Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) / Real.logb 2 (Real.logb 2 x)) / c
  have z11 : Tendsto z2 atTop (𝓝 1) := by
    have h1 := (z21.mul z13).div_const c
    have z25 : c * 1 / c = 1 := by
      rw [mul_one, div_self z7.ne']
    rwa [z25] at h1
  have z17 : Tendsto (fun x : ℝ => z2 x + (c * Real.logb 2 (Real.logb 2 x))⁻¹)
      atTop (𝓝 1) := by
    have z23 : Tendsto (fun x : ℝ => (c * Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop z7 z10)
    simpa using z11.add z23
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z11 z17 ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have z3 : (2 : ℝ) ≤ Real.logb 2 x := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one z0]
        norm_num
      exact h4.symm.le.trans (Real.logb_le_logb_of_le z0 (by norm_num) hx)
    have z6 : 2 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor z3
    have z8 : (1 : ℝ) < (⌊Real.logb 2 x⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊Real.logb 2 x⌋₊ by omega)
    have z5 : 0 < Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) := Real.logb_pos z0 z8
    have z1 : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos z0 (by linarith)
    have z14 := (q2 hx).1
    have z9 : (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) ≤
        (mersennePrimeCount x : ℝ) := by exact_mod_cast z14
    change z2 x ≤ (mersennePrimeCount x : ℝ) / (c * Real.logb 2 (Real.logb 2 x))
    have z15 : z2 x =
        (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
          (c * Real.logb 2 (Real.logb 2 x)) := by
      dsimp only [z2]
      field_simp [z5.ne', z1.ne', z7.ne']
    rw [z15]
    exact div_le_div_of_nonneg_right z9 (by positivity)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have z3 : (2 : ℝ) ≤ Real.logb 2 x := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one z0]
        norm_num
      exact h4.symm.le.trans (Real.logb_le_logb_of_le z0 (by norm_num) hx)
    have z6 : 2 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor z3
    have z8 : (1 : ℝ) < (⌊Real.logb 2 x⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊Real.logb 2 x⌋₊ by omega)
    have z5 : 0 < Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) := Real.logb_pos z0 z8
    have z1 : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos z0 (by linarith)
    have z14 := (q2 hx).2
    have z9 : (mersennePrimeCount x : ℝ) ≤
        (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) + 1 := by
      exact_mod_cast z14
    change (mersennePrimeCount x : ℝ) / (c * Real.logb 2 (Real.logb 2 x)) ≤
      z2 x + (c * Real.logb 2 (Real.logb 2 x))⁻¹
    have z15 : z2 x + (c * Real.logb 2 (Real.logb 2 x))⁻¹ =
        ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) + 1) /
          (c * Real.logb 2 (Real.logb 2 x)) := by
      dsimp only [z2]
      field_simp [z5.ne', z1.ne', z7.ne']
    rw [z15]
    exact div_le_div_of_nonneg_right z9 (by positivity)
