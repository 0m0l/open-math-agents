import OMAReductions.R_mo_324865_R1
import Mathlib

/-!
Proof of step `mo-324865.R1.H2`:
cyclotomic exclusion showing the unshifted geometric product at an `N`-th root of unity
(`N = n * (n - 1) / 2`) never equals `-1`.
-/

theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z _ hzN hprod
  by_cases hz1 : z = 1
  · subst hz1
    have hpos : 0 < ∏ i ∈ Finset.range n, (i + 1) :=
      Finset.prod_pos fun i _ => Nat.succ_pos i
    have hcast : (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (1 : ℂ) ^ j) =
        ((∏ i ∈ Finset.range n, (i + 1) : ℕ) : ℂ) := by
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    rw [hcast] at hprod
    have hre := congrArg Complex.re hprod
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    have hpos_r : (0 : ℝ) < (∏ i ∈ Finset.range n, (i + 1) : ℝ) := by exact_mod_cast hpos
    linarith
  · by_cases hn4 : n < 4
    · interval_cases n
      · simp at hprod
        have hre := congrArg Complex.re hprod
        norm_num at hre
      · have hz_eq1 : z = 1 := by simpa [Finset.sum_range_succ] using hzN
        exact hz1 hz_eq1
      · have hz3 : z ^ 3 = 1 := by simpa [Finset.sum_range_succ] using hzN
        have hmul0 : (∑ j ∈ Finset.range 3, z ^ j) * (z - 1) = 0 := by
          rw [geom_sum_mul, hz3, sub_self]
        have hsum0 : ∑ j ∈ Finset.range 3, z ^ j = 0 :=
          (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hz1)
        have hp0 : (∏ i ∈ Finset.range 3, ∑ j ∈ Finset.range (i + 1), z ^ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (by decide : 2 < 3)) hsum0
        rw [hp0] at hprod
        have hre := congrArg Complex.re hprod
        norm_num at hre
    · replace hn4 : 4 ≤ n := Nat.le_of_not_lt hn4
      have hsum_pos : 0 < ∑ i ∈ Finset.range n, i := by
        have h1 : 1 ≤ ∑ i ∈ Finset.range n, i :=
          Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : 1 < n))
        omega
      have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hsum_pos, hzN⟩
      let m : ℕ := orderOf z
      have hm_pos : 0 < m := orderOf_pos_iff.mpr hfin
      have hm_ne1 : m ≠ 1 := fun h => hz1 (orderOf_eq_one_iff.mp h)
      have hm2 : 2 ≤ m := by omega
      by_cases hmn : m ≤ n
      · have hzm : z ^ m = 1 := pow_orderOf_eq_one z
        have hmul0 : (∑ j ∈ Finset.range m, z ^ j) * (z - 1) = 0 := by
          rw [geom_sum_mul, hzm, sub_self]
        have hsum0 : ∑ j ∈ Finset.range ((m - 1) + 1), z ^ j = 0 := by
          rw [show (m - 1) + 1 = m by omega]
          exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hz1)
        have hp0 : (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), z ^ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < n)) hsum0
        rw [hp0] at hprod
        have hre := congrArg Complex.re hprod
        norm_num at hre
      · have hm5 : 5 ≤ m := by omega
        let P : Polynomial ℚ :=
          (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (Polynomial.X : Polynomial ℚ) ^ j) + 1
        have haeval_z : Polynomial.aeval z P = 0 := by
          simp only [P, map_add, map_prod, map_sum, map_pow, Polynomial.aeval_X, map_one, hprod]
          ring
        have hprim_z : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
        let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
        have hprim_ζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
        have : NeZero (m : ℚ) := ⟨by exact_mod_cast hm_pos.ne'⟩
        have hirr := Polynomial.cyclotomic.irreducible_rat hm_pos
        have hmin_z := hprim_z.minpoly_eq_cyclotomic_of_irreducible hirr
        have hmin_ζ := hprim_ζ.minpoly_eq_cyclotomic_of_irreducible hirr
        obtain ⟨Q, hPQ⟩ := minpoly.dvd ℚ z haeval_z
        have haeval_ζ : Polynomial.aeval ζ P = 0 := by
          rw [hPQ, map_mul, ← hmin_z, hmin_ζ, minpoly.aeval, zero_mul]
        simp only [P, map_add, map_prod, map_sum, map_pow, Polynomial.aeval_X, map_one] at haeval_ζ
        have hζ_eq : (∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), ζ ^ j) = -1 :=
          eq_neg_of_add_eq_zero_left haeval_ζ
        have hprod_nsq : ∏ i ∈ Finset.range n, Complex.normSq (∑ j ∈ Finset.range (i + 1), ζ ^ j) = 1 := by
          have h := congrArg Complex.normSq hζ_eq
          simpa only [map_prod, Complex.normSq_neg, Complex.normSq_one] using h
        have hnsq_exp : ∀ φ : ℝ,
            Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I) - 1) = 2 - 2 * Real.cos φ := by
          intro φ
          have h1 : Complex.exp ((φ : ℂ) * Complex.I) - 1 =
              ((Real.cos φ - 1 : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            push_cast
            ring
          rw [h1, Complex.normSq_add_mul_I]
          linarith [Real.cos_sq_add_sin_sq φ]
        let θ : ℝ := 2 * Real.pi / (m : ℝ)
        have hpi : 0 < Real.pi := Real.pi_pos
        have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        have hθ_pos : 0 < θ := by dsimp [θ]; positivity
        have hθ_mul : (m : ℝ) * θ = 2 * Real.pi := by
          dsimp [θ]
          field_simp
        have h2θ_lt : 2 * θ < Real.pi := by nlinarith
        have hζ_θ : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
          dsimp [ζ, θ]
          push_cast
          ring_nf
        have hζ_pow : ∀ k : ℕ, ζ ^ k = Complex.exp (Complex.ofReal ((k : ℝ) * θ) * Complex.I) := by
          intro k
          rw [hζ_θ, ← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hcosθ_lt1 : Real.cos θ < 1 := by
          have h := Real.strictAntiOn_cos ⟨le_refl 0, hpi.le⟩ ⟨hθ_pos.le, by linarith⟩ hθ_pos
          simpa using h
        have hden_pos : 0 < Complex.normSq (ζ - 1) := by
          rw [hζ_θ, hnsq_exp θ]
          linarith
        have hterm_eq : ∀ k : ℕ,
            Complex.normSq (∑ j ∈ Finset.range k, ζ ^ j) * Complex.normSq (ζ - 1) =
              2 - 2 * Real.cos ((k : ℝ) * θ) := by
          intro k
          rw [← map_mul, geom_sum_mul, hζ_pow k]
          exact hnsq_exp ((k : ℝ) * θ)
        have hge1 : ∀ i ∈ Finset.range n,
            1 ≤ Complex.normSq (∑ j ∈ Finset.range (i + 1), ζ ^ j) := by
          intro i hi
          have hi_lt : i < n := Finset.mem_range.mp hi
          let k : ℕ := i + 1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos i
          have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
          have hcos_le : Real.cos ((k : ℝ) * θ) ≤ Real.cos θ := by
            by_cases hk_pi : (k : ℝ) * θ ≤ Real.pi
            · exact Real.strictAntiOn_cos.antitoneOn
                ⟨hθ_pos.le, by linarith⟩ ⟨by positivity, hk_pi⟩ (by nlinarith)
            · have hψ_ge : θ ≤ 2 * Real.pi - (k : ℝ) * θ := by nlinarith
              have hψ_le : 2 * Real.pi - (k : ℝ) * θ ≤ Real.pi := by linarith
              have h := Real.strictAntiOn_cos.antitoneOn
                ⟨hθ_pos.le, by linarith⟩ ⟨by linarith, hψ_le⟩ hψ_ge
              rwa [Real.cos_two_pi_sub] at h
          have hmul_ge : 1 * Complex.normSq (ζ - 1) ≤
              Complex.normSq (∑ j ∈ Finset.range k, ζ ^ j) * Complex.normSq (ζ - 1) := by
            rw [hterm_eq k, hζ_θ, hnsq_exp θ]
            linarith
          exact le_of_mul_le_mul_right hmul_ge hden_pos
        have hgt1 : 1 < Complex.normSq (∑ j ∈ Finset.range (1 + 1), ζ ^ j) := by
          have hcos2 : Real.cos (((2 : ℕ) : ℝ) * θ) < Real.cos θ := by
            push_cast
            exact Real.strictAntiOn_cos ⟨hθ_pos.le, by linarith⟩ ⟨by linarith, h2θ_lt.le⟩ (by linarith)
          have hmul_gt : 1 * Complex.normSq (ζ - 1) <
              Complex.normSq (∑ j ∈ Finset.range 2, ζ ^ j) * Complex.normSq (ζ - 1) := by
            rw [hterm_eq 2, hζ_θ, hnsq_exp θ]
            linarith
          exact lt_of_mul_lt_mul_right hmul_gt hden_pos.le
        have h1_mem : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hrest_ge1 : 1 ≤ ∏ i ∈ (Finset.range n).erase 1,
            Complex.normSq (∑ j ∈ Finset.range (i + 1), ζ ^ j) :=
          Finset.one_le_prod fun i hi => hge1 i (Finset.mem_of_mem_erase hi)
        have hprod_gt1 : 1 < ∏ i ∈ Finset.range n,
            Complex.normSq (∑ j ∈ Finset.range (i + 1), ζ ^ j) := by
          rw [← Finset.mul_prod_erase (Finset.range n) _ h1_mem]
          nlinarith
        linarith
