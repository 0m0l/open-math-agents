import OMAStatements.S_mo_488879

-- Disproof of mo-488879 using D = ℤ and X = {2^(k^3) : k ∈ ℕ}.

namespace OMA_mo_488879

open Polynomial Finset OMA.S_mo_488879

private abbrev K := FractionRing ℤ
private abbrev ι : ℤ →+* K := algebraMap ℤ K
private def a (k : ℕ) : ℤ := (2 : ℤ) ^ (k ^ 3)
private def X2 : Set ℤ := Set.range a

private lemma a_inj : Function.Injective a := fun _ _ h =>
  Nat.pow_left_injective (by decide : 3 ≠ 0)
    (Nat.pow_right_injective (by decide : 1 < 2) (Int.ofNat.inj (by simpa [a] using h)))

private lemma ι_pow_ne (e : ℕ) : ι ((2 : ℤ) ^ e) ≠ 0 := fun h =>
  pow_ne_zero e (by decide : (2 : ℤ) ≠ 0) (IsFractionRing.injective ℤ K (by rw [h, map_zero]))

private lemma exists_denom : ∀ n (u : ℕ → ℤ), Function.Injective u →
    ∃ M : ℤ, M ≠ 0 ∧ ∀ f : K[X], f.natDegree ≤ n →
      (∀ k ≤ n, f.eval (ι (u k)) ∈ ι.range) → ι M * f.coeff n ∈ ι.range
  | 0, u, _ => ⟨1, one_ne_zero, fun f hd hv => by
      have hf := eq_C_of_natDegree_le_zero hd
      have h0 := hv 0 le_rfl
      rw [hf, eval_C] at h0
      simpa using h0⟩
  | n + 1, u, hu => by
      obtain ⟨M, hM, ih⟩ := exists_denom n (fun k => u (k + 1)) fun _ _ h => Nat.succ.inj (hu h)
      let L : ℤ := ∏ k ∈ range (n + 1), (u (k + 1) - u 0)
      have hL : L ≠ 0 := prod_ne_zero_iff.mpr fun k _ =>
        sub_ne_zero.mpr fun h => Nat.succ_ne_zero k (hu h)
      refine ⟨L * M, mul_ne_zero hL hM, fun f hd hv => ?_⟩
      obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr (show (f - C (f.eval (ι (u 0)))).IsRoot (ι (u 0)) by simp)
      have hdeg : h.natDegree ≤ n := by
        by_cases h0 : h = 0
        · simp [h0]
        · have h1 : (f - C (f.eval (ι (u 0)))).natDegree ≤ n + 1 :=
            le_trans (natDegree_sub_le _ _) (max_le hd (by rw [natDegree_C]; exact Nat.zero_le _))
          rw [hh, natDegree_mul (X_sub_C_ne_zero _) h0, natDegree_X_sub_C] at h1
          omega
      have hcn : h.coeff n = f.coeff (n + 1) := by
        have hc := congrArg (fun p : K[X] => p.coeff (n + 1)) hh
        rw [coeff_sub, coeff_C_of_ne_zero (Nat.succ_ne_zero n), sub_zero, sub_mul, coeff_sub,
          coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 1),
          mul_zero, sub_zero] at hc
        exact hc.symm
      have hq := ih (C (ι L) * h) (le_trans (natDegree_C_mul_le _ _) hdeg) fun k hk => by
        obtain ⟨t, ht⟩ := dvd_prod_of_mem (fun j => u (j + 1) - u 0)
          (mem_range.mpr (Nat.lt_succ_of_le hk))
        have hev := congrArg (eval (ι (u (k + 1)))) hh
        simp only [eval_sub, eval_mul, eval_X, eval_C] at hev
        have hval : (C (ι L) * h).eval (ι (u (k + 1))) =
            ι t * (f.eval (ι (u (k + 1))) - f.eval (ι (u 0))) := by
          rw [eval_mul, eval_C, show L = (u (k + 1) - u 0) * t from ht,
            map_mul, map_sub, mul_comm _ (ι t), mul_assoc, ← hev]
        rw [hval]
        exact Subring.mul_mem _ ⟨t, rfl⟩
          (Subring.sub_mem _ (hv (k + 1) (Nat.succ_le_succ hk)) (hv 0 (Nat.zero_le _)))
      rw [coeff_C_mul, hcn, ← mul_assoc, ← map_mul, mul_comm M L] at hq
      exact hq

private lemma inv_d_mem (n : ℕ) : (ι ((2 : ℤ) ^ (n ^ 3)))⁻¹ ∈ lcSet ℤ X2 (n + 1) := by
  let q : K[X] := ∏ j ∈ range (n + 1), (X - C (ι (a j)))
  have hqm : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hqd : q.natDegree = n + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  refine ⟨C (ι ((2 : ℤ) ^ (n ^ 3)))⁻¹ * q,
    by rw [natDegree_C_mul (inv_ne_zero (ι_pow_ne _)), hqd],
    by rw [coeff_C_mul, ← hqd, ← leadingCoeff, hqm.leadingCoeff, mul_one], ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨t, ht⟩ : (2 : ℤ) ^ (n ^ 3) ∣ ∏ j ∈ range (n + 1), (a k - a j) := by
    by_cases hk : k < n + 1
    · rw [prod_eq_zero (mem_range.mpr hk) (sub_self _)]; exact dvd_zero _
    · exact dvd_trans (dvd_sub (pow_dvd_pow 2 (Nat.pow_le_pow_left (by omega) 3)) dvd_rfl)
        (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self n)))
  refine ⟨t, ?_⟩
  have hev : q.eval (ι (a k)) = ι (∏ j ∈ range (n + 1), (a k - a j)) := by
    rw [map_prod, eval_prod]
    exact prod_congr rfl fun _ _ => by rw [eval_sub, eval_X, eval_C, map_sub]
  rw [eval_mul, eval_C, hev, ht, map_mul, ← mul_assoc, inv_mul_cancel₀ (ι_pow_ne _), one_mul]

private lemma quot_zmod (I : Ideal ℤ) (hI : I ≠ ⊥) :
    ∃ x : ℤ, x ≠ 0 ∧ I = Ideal.span {x} ∧ Nat.card (ℤ ⧸ I) = x.natAbs ∧ Finite (ℤ ⧸ I) := by
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal I
  have hx0 : x ≠ 0 := fun h0 => hI (by rw [hx, h0, Ideal.span_singleton_eq_bot])
  have hsp : Ideal.span ({x} : Set ℤ) = Ideal.span ({(x.natAbs : ℤ)} : Set ℤ) := by
    rcases Int.natAbs_eq x with h | h
    · exact congrArg (fun y : ℤ => Ideal.span ({y} : Set ℤ)) h
    · rw [← Ideal.span_singleton_neg, show -x = (x.natAbs : ℤ) by omega]
  have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx0⟩
  have e : (ℤ ⧸ I) ≃+* ZMod x.natAbs :=
    (Ideal.quotEquivOfEq (hx.trans hsp)).trans (Int.quotientSpanNatEquivZMod x.natAbs)
  exact ⟨x, hx0, hx, by rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card],
    Finite.of_equiv _ e.symm.toEquiv⟩

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_488879.main) := by
  intro hmain
  obtain ⟨c, N, hbound⟩ := hmain ℤ (fun I hI => (quot_zmod I hI).choose_spec.2.2.2)
    X2 (Set.infinite_range_of_injective a_inj)
  let g (k : ℕ) : ℝ := (Nat.card (ℤ ⧸ factorialIdeal ℤ X2 k) : ℝ)
  have hne : ∀ k, factorialIdeal ℤ X2 k ≠ ⊥ := fun k hbot => by
    obtain ⟨M, hM, hMprop⟩ := exists_denom k a a_inj
    have hmem : M ∈ factorialIdeal ℤ X2 k := by
      rintro _ ⟨f, hd, rfl, hv⟩
      exact hMprop f hd fun j _ => hv _ ⟨j, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact hM hmem
  have hg_pos : ∀ k, 0 < g k := fun k => by
    obtain ⟨x, hx0, _, hcard, _⟩ := quot_zmod _ (hne k)
    dsimp [g]; rw [hcard]
    exact_mod_cast Int.natAbs_pos.mpr hx0
  have hg_lb : ∀ n : ℕ, (2 : ℝ) ^ (n ^ 3) ≤ g (n + 1) := fun n => by
    obtain ⟨x, hx0, hsp, hcard, _⟩ := quot_zmod _ (hne (n + 1))
    obtain ⟨t, ht⟩ := (hsp ▸ Ideal.subset_span rfl : x ∈ factorialIdeal ℤ X2 (n + 1)) _ (inv_d_mem n)
    have hdvd : (2 : ℤ) ^ (n ^ 3) ∣ x := ⟨t, IsFractionRing.injective ℤ K (by
      rw [map_mul, ht, mul_comm (ι _), mul_assoc, inv_mul_cancel₀ (ι_pow_ne _), mul_one])⟩
    have hnat : 2 ^ (n ^ 3) ∣ x.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr hdvd
    dsimp [g]; rw [hcard]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hnat
  let N₀ := max N 2
  let C : ℝ := max c 0
  have hC : 0 ≤ C := le_max_right c 0
  have hlog_ub : ∀ m : ℕ, Real.log (g (N₀ + m)) ≤ Real.log (g N₀) + C * ((N₀ + m : ℕ) : ℝ) ^ 2 := by
    intro m; induction m with
    | zero => simp only [add_zero]; linarith [mul_nonneg hC (sq_nonneg ((N₀ : ℝ)))]
    | succ m ih =>
      set k := N₀ + m + 1
      have h1 := hbound k (by omega) (by omega)
      change Real.log (g k / g (k - 1)) ≤ c * Real.log (k : ℝ) at h1
      rw [show k - 1 = N₀ + m by omega, Real.log_div (hg_pos _).ne' (hg_pos _).ne'] at h1
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      have hstep : c * Real.log (k : ℝ) ≤ C * (k : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hlog_nn)
          (mul_le_mul_of_nonneg_left hlog_le hC)
      have hk_eq : (k : ℝ) = ((N₀ + m : ℕ) : ℝ) + 1 := by dsimp [k]; push_cast; ring
      have hdiff : ((N₀ + m : ℕ) : ℝ) ^ 2 + (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ ((N₀ + m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiff hC
      rw [show N₀ + (m + 1) = k by omega]
      linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max (Real.log (g N₀)) 0
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * C + B) / Real.log 2)
  let n : ℕ := N₀ + m
  have hub := hlog_ub (m + 1)
  have hlb : (n : ℝ) ^ 3 * Real.log 2 ≤ Real.log (g (n + 1)) := by
    calc (n : ℝ) ^ 3 * Real.log 2
        = ((n ^ 3 : ℕ) : ℝ) * Real.log 2 := by push_cast; rfl
      _ = Real.log ((2 : ℝ) ^ (n ^ 3)) := by rw [Real.log_pow]
      _ ≤ Real.log (g (n + 1)) := Real.log_le_log (by positivity) (hg_lb n)
  rw [show N₀ + (m + 1) = n + 1 by omega] at hub
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB : Real.log (g N₀) ≤ B := le_max_left _ _
  have hBn2 : B ≤ B * (n : ℝ) ^ 2 := le_mul_of_one_le_right (le_max_right _ _) (by nlinarith)
  have hCn2 : C * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * C * (n : ℝ) ^ 2 := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (show ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 by nlinarith) hC
    linarith
  have hcmp : (n : ℝ) * Real.log 2 ≤ 4 * C + B :=
    le_of_mul_le_mul_right (by linarith : (n : ℝ) * Real.log 2 * (n : ℝ) ^ 2 ≤ (4 * C + B) * (n : ℝ) ^ 2)
      (sq_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ)))
  have hgt : 4 * C + B < (n : ℝ) * Real.log 2 :=
    (div_lt_iff₀ hlog2).mp (lt_of_lt_of_le hm (by exact_mod_cast (by omega : m ≤ n)))
  linarith

end OMA_mo_488879

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488879.main) :=
  OMA_mo_488879.disproof_main
