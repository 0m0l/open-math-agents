import OMAStatements.S_mo_143522

open scoped BigOperators
open OMA.S_mo_143522

theorem OMA.solution : type_of% @OMA.S_mo_143522.main := by
  constructor
  · intro n q hq
    let d : ℕ := ∏ i : Fin n, (q i).den
    have hdpos : 0 < d := Finset.prod_pos fun i _ => (q i).pos
    let a : Fin n → ℤ := fun i => (q i).num * ↑(∏ k ∈ Finset.univ.erase i, (q k).den)
    have hmul_den : ∀ i : Fin n, ((q i).den : ℕ) * ∏ k ∈ Finset.univ.erase i, (q k).den = d :=
      fun i => Finset.mul_prod_erase Finset.univ (fun k => (q k).den) (Finset.mem_univ i)
    have haR : ∀ i : Fin n, (a i : ℝ) = (d : ℝ) * (q i : ℝ) := by
      intro i
      have hdQ : (d : ℚ) = ((q i).den : ℚ) * ((∏ k ∈ Finset.univ.erase i, (q k).den : ℕ) : ℚ) := by
        exact_mod_cast (hmul_den i).symm
      have haQ : (a i : ℚ) = (d : ℚ) * q i := by
        dsimp [a]
        rw [hdQ]
        push_cast
        have hmul : (∏ k ∈ Finset.univ.erase i, ((q k).den : ℚ)) * (q i * ((q i).den : ℚ)) =
            (∏ k ∈ Finset.univ.erase i, ((q k).den : ℚ)) * ((q i).num : ℚ) := by
          rw [Rat.mul_den_eq_num]
        linear_combination -hmul
      exact_mod_cast haQ
    have hane : ∀ i : Fin n, a i ≠ 0 := by
      intro i
      have hnum : (q i).num ≠ 0 := Rat.num_ne_zero.mpr (hq i)
      have hprod_pos : 0 < ∏ k ∈ Finset.univ.erase i, (q k).den :=
        Finset.prod_pos fun k _ => (q k).pos
      exact mul_ne_zero hnum (by exact_mod_cast hprod_pos.ne')
    refine ⟨d, a, hdpos, fun i => ⟨haR i, hane i⟩, ?_, ?_, ?_⟩
    · intro x y
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨Complex.exp (t / (d : ℂ)), Complex.exp_ne_zero _, fun i => ?_⟩
        rw [ht i, ← Complex.exp_int_mul]
        congr 2
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
        have haC : (a i : ℂ) = (d : ℂ) * ((q i : ℝ) : ℂ) := by exact_mod_cast haR i
        rw [haC]
        field_simp [hdC]
      · rintro ⟨z, hz, hz_eq⟩
        refine ⟨(d : ℂ) * Complex.log z, fun i => ?_⟩
        rw [hz_eq i]
        congr 1
        have haC : (a i : ℂ) = (d : ℂ) * ((q i : ℝ) : ℂ) := by exact_mod_cast haR i
        have hmul : ((q i : ℝ) : ℂ) * ((d : ℂ) * Complex.log z) = (a i : ℂ) * Complex.log z := by
          rw [haC]; ring
        rw [hmul, Complex.exp_int_mul, Complex.exp_log hz]
    · intro j x hxj
      let z : ℂ := Complex.exp (Complex.log ((x j)⁻¹) / (a j : ℂ))
      have hz : z ≠ 0 := Complex.exp_ne_zero _
      have haj : (a j : ℂ) ≠ 0 := by exact_mod_cast hane j
      have hzaj : z ^ a j = (x j)⁻¹ := by
        dsimp [z]
        rw [← Complex.exp_int_mul]
        have heq : (a j : ℂ) * (Complex.log ((x j)⁻¹) / (a j : ℂ)) = Complex.log ((x j)⁻¹) :=
          mul_div_cancel₀ _ haj
        rw [heq, Complex.exp_log (inv_ne_zero hxj)]
      refine ⟨⟨fun i => z ^ a i * x i, ?_⟩, z, hz, fun _ => rfl⟩
      dsimp only
      rw [hzaj, inv_mul_cancel₀ hxj]
    · intro j x y
      constructor
      · rintro ⟨z, hz, hxy⟩
        have hj := hxy j
        rw [x.prop, y.prop, mul_one] at hj
        refine ⟨z, ?_, hxy⟩
        rcases le_or_gt 0 (a j) with hnonneg | hneg
        · have habs : ((a j).natAbs : ℤ) = a j := Int.natAbs_of_nonneg hnonneg
          rw [← zpow_natCast, habs, ← hj]
        · have habs : ((a j).natAbs : ℤ) = -a j := by
            rw [← Int.natAbs_neg (a j), Int.natAbs_of_nonneg (by omega)]
          rw [← zpow_natCast, habs, zpow_neg, ← hj, inv_one]
      · rintro ⟨z, hzpow, hxy⟩
        have hne : z ≠ 0 := by
          intro hz0
          subst hz0
          have hpos : 0 < (a j).natAbs := Int.natAbs_pos.mpr (hane j)
          rw [zero_pow hpos.ne'] at hzpow
          exact zero_ne_one hzpow
        exact ⟨z, hne, hxy⟩
  · intro n w
    constructor
    · intro hw
      have hex : ∀ i : Fin n, ∃ k : ℤ, w i = (k : ℝ) := by
        intro i
        have hexp : Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0 := by
          rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]
        have hi := hw (2 * Real.pi * Complex.I) 0 hexp i
        rw [mul_zero, Complex.exp_zero] at hi
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hi
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hwC : (w i : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hk
        have hwre := congrArg Complex.re hwC
        simp only [Complex.ofReal_re, Complex.intCast_re] at hwre
        exact ⟨k, hwre⟩
      exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩
    · rintro ⟨a, ha⟩ s t hst i
      rw [ha i]
      have haC : ((a i : ℝ) : ℂ) = (a i : ℤ) := by simp
      rw [haC, Complex.exp_int_mul, Complex.exp_int_mul, hst]
