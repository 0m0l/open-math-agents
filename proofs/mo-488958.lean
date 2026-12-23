import OMAStatements.S_mo_488958

open OMA.S_mo_488958

namespace OMA.P_mo_488958

lemma odd_reps (n : ℕ) (hn : n % 2 = 1) : reps 2 0 2 n = 0 := by
  unfold reps
  have he : {p : ℤ × ℤ | (2 : ℤ)*p.1^2+0*p.1*p.2+2*p.2^2 = (n:ℤ)} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, zero_mul, add_zero]
    omega
  rw [he, Set.ncard_empty]

lemma finite_reps (n : ℕ) :
    {p : ℤ × ℤ | (2 : ℤ)*p.1^2+0*p.1*p.2+2*p.2^2 = (n:ℤ)}.Finite := by
  apply (((Finset.Icc (-(n:ℤ)) (n:ℤ)).product
    (Finset.Icc (-(n:ℤ)) (n:ℤ))) : Finset (ℤ × ℤ)).finite_toSet.subset
  intro p hp
  simp only [Set.mem_setOf_eq, zero_mul, add_zero] at hp
  change p ∈ (Finset.Icc (-(n:ℤ)) (n:ℤ)).product (Finset.Icc (-(n:ℤ)) (n:ℤ))
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals nlinarith [Int.le_self_sq p.1, Int.le_self_sq p.2,
    Int.le_self_sq (-p.1), Int.le_self_sq (-p.2), sq_nonneg p.1, sq_nonneg p.2]

lemma total_lower (N X : ℕ) (hX : 4*N^2 ≤ X) : N^2 ≤ total 2 0 2 X := by
  classical
  let s : Finset (ℤ × ℤ) := (Finset.Icc 1 (N:ℤ)).product (Finset.Icc 1 (N:ℤ))
  let f : ℤ × ℤ → ℕ := fun p => (2*p.1^2+2*p.2^2).toNat
  have hcard : s.card = N^2 := by
    simp [s, Finset.card_product, Int.card_Icc, pow_two]
  have hf (p : ℤ × ℤ) : (f p : ℤ) = 2*p.1^2+2*p.2^2 := by
    exact Int.toNat_of_nonneg (by positivity)
  have hm : (s : Set (ℤ × ℤ)).MapsTo f (Finset.Icc 1 X : Finset ℕ) := by
    intro p hp
    have hp' : (1 ≤ p.1 ∧ p.1 ≤ (N:ℤ)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (N:ℤ)) := by
      change p ∈ s at hp
      simpa only [s, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] using hp
    have hX' : (4:ℤ)*(N:ℤ)^2 ≤ (X:ℤ) := by exact_mod_cast hX
    have h1 : p.1^2 ≤ (N:ℤ)^2 := by gcongr <;> omega
    have h2 : p.2^2 ≤ (N:ℤ)^2 := by gcongr <;> omega
    have hl : (1:ℤ) ≤ (f p:ℤ) := by
      rw [hf]
      nlinarith [Int.le_self_sq p.1, sq_nonneg p.2]
    have hu : (f p:ℤ) ≤ (X:ℤ) := by
      rw [hf]
      linarith
    simpa only [Finset.mem_coe, Finset.mem_Icc] using
      (show 1 ≤ f p ∧ f p ≤ X from ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩)
  calc
    N^2 = s.card := hcard.symm
    _ = ∑ n ∈ Finset.Icc 1 X, (s.filter fun p => f p = n).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ ≤ total 2 0 2 X := by
      unfold total
      apply Finset.sum_le_sum
      intro n hn
      have hh : (s.filter fun p => f p = n).card ≤ reps 2 0 2 n := by
        unfold reps
        rw [← Set.ncard_coe_finset]
        apply Set.ncard_le_ncard _ (finite_reps n)
        intro p hp
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        have hh := hf p
        rw [h] at hh
        simpa only [Set.mem_setOf_eq, zero_mul, add_zero] using hh.symm
      exact hh.trans (by simpa [pow_two] using Nat.le_mul_self (reps 2 0 2 n))

lemma prog_zero (X : ℕ) : progression 2 0 2 2 1 X = 0 := by
  unfold progression
  apply Finset.sum_eq_zero
  intro n hn
  rw [odd_reps n (Finset.mem_filter.mp hn).2]
  norm_num

end OMA.P_mo_488958

open OMA.P_mo_488958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488958.main) := by
  intro h
  have hp : positive 2 0 2 := by
    intro x y hxy
    norm_num
    rcases hxy with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  obtain ⟨C, hC, X₀, hbound⟩ := h 2 0 2 hp 2 1 (by decide) (by decide) (by decide)
  obtain ⟨m, hm⟩ := exists_nat_gt (16*C + (X₀:ℝ) + 1)
  have hm' : 16*C < (m:ℝ) := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hmX : X₀ ≤ m := by
    exact_mod_cast (show (X₀:ℝ) ≤ (m:ℝ) by linarith)
  have hX : X₀ ≤ (2*m)^4 := hmX.trans ((show m ≤ 2*m by omega).trans
    (Nat.le_pow (by decide : 0 < 4)))
  have hl : (m^2)^2 ≤ total 2 0 2 ((2*m)^4) := by
    apply total_lower
    calc
      4*(m^2)^2 ≤ 16*m^4 := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_right _ (by decide)
      _ = (2*m)^4 := by ring
  have hl' : (m:ℝ)^4 ≤ (total 2 0 2 ((2*m)^4):ℝ) := by
    have h' : ((m:ℝ)^2)^2 ≤ (total 2 0 2 ((2*m)^4):ℝ) := by exact_mod_cast hl
    simpa [← pow_mul] using h'
  have hb := hbound ((2*m)^4) hX
  rw [prog_zero] at hb
  push_cast at hb
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hb
  have hpow : (((2:ℝ)*(m:ℝ))^4)^((3:ℝ)/4) = (2*(m:ℝ))^3 := by
    rw [← Real.rpow_natCast_mul (by positivity) 4]
    norm_num [Real.rpow_natCast]
  rw [hpow] at hb
  have hbad := mul_lt_mul_of_pos_right hm' (show 0 < (m:ℝ)^3 by positivity)
  nlinarith
