import OMAStatements.S_mo_275387

open OMA.S_mo_275387

namespace OMA.P275387

lemma exists_prime_nonres (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ q % 8 = 5 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≤ N → ¬ IsSquare ((q : ℕ) : ZMod ℓ) := by
  classical
  have hnr : ∀ ℓ : ℕ, ∃ r : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ IsSquare (r : ZMod ℓ) := by
    intro ℓ
    by_cases h : ℓ.Prime ∧ ℓ ≠ 2
    · have : Fact ℓ.Prime := ⟨h.1⟩
      have hc : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h.2
      obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hc
      refine ⟨a.val, fun _ _ => ?_⟩
      rwa [ZMod.natCast_zmod_val]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr using hnr
  let t : Finset ℕ := insert 0 ((Finset.Icc 1 N).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ 2))
  let s : ℕ → ℕ := fun i => if i = 0 then 8 else i
  let a : ℕ → ℕ := fun i => if i = 0 then 5 else r i
  have hmem : ∀ i, i ∈ t ↔ i = 0 ∨ (1 ≤ i ∧ i ≤ N ∧ i.Prime ∧ i ≠ 2) := by
    intro i
    simp only [t, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hs : ∀ i ∈ t, s i ≠ 0 := by
    intro i hi
    by_cases h0 : i = 0
    · simp [s, h0]
    · simp only [s, h0, if_false]; exact h0
  have hc8 : ∀ j : ℕ, j.Prime → j ≠ 2 → Nat.Coprime 8 j := by
    intro j hj hj2
    have h2 : Nat.Coprime 2 j := (Nat.coprime_primes Nat.prime_two hj).2 (Ne.symm hj2)
    have := Nat.Coprime.pow_left 3 h2
    simpa using this
  have pp : Set.Pairwise (↑t : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    have hi' := (hmem i).1 hi
    have hj' := (hmem j).1 hj
    simp only [Function.onFun, s]
    rcases hi' with rfl | ⟨_, _, hip, hi2⟩
    · rcases hj' with rfl | ⟨_, _, hjp, hj2⟩
      · exact absurd rfl hij
      · have : j ≠ 0 := hjp.ne_zero
        simp only [this, if_false, if_true]
        exact hc8 j hjp hj2
    · rcases hj' with rfl | ⟨_, _, hjp, hj2⟩
      · have : i ≠ 0 := hip.ne_zero
        simp only [this, if_false, if_true]
        exact (hc8 i hip hi2).symm
      · have h1 : i ≠ 0 := hip.ne_zero
        have h2 : j ≠ 0 := hjp.ne_zero
        simp only [h1, h2, if_false]
        exact (Nat.coprime_primes hip hjp).2 hij
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s t hs pp
  have hM : (∏ i ∈ t, s i) ≠ 0 := Finset.prod_ne_zero_iff.2 hs
  have hk8 : k % 8 = 5 := by
    have := hk 0 ((hmem 0).2 (Or.inl rfl))
    simpa [a, s, Nat.ModEq] using this
  have hcop : Nat.Coprime k (∏ i ∈ t, s i) := by
    apply Nat.Coprime.prod_right
    intro i hi
    rcases (hmem i).1 hi with rfl | ⟨_, _, hip, hi2⟩
    · have h2 : Nat.Coprime 2 k :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      have := Nat.Coprime.pow_left 3 h2
      simpa [s] using this.symm
    · have hi0 : i ≠ 0 := hip.ne_zero
      have hnd : ¬ i ∣ k := by
        intro hd
        have h1 : (k : ZMod i) = (r i : ZMod i) := by
          rw [ZMod.natCast_eq_natCast_iff]
          simpa [a, s, hi0] using hk i hi
        have h2 : (k : ZMod i) = 0 := (ZMod.natCast_eq_zero_iff k i).2 hd
        apply hr i hip hi2
        rw [← h1, h2]
        exact ⟨0, by simp⟩
      simpa [s, hi0] using ((Nat.Prime.coprime_iff_not_dvd hip).2 hnd).symm
  have hcopZ : IsCoprime (k : ℤ) ((∏ i ∈ t, s i : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨p, hpN, hpp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq N hM hcopZ
  have hpmod' : p ≡ k [MOD ∏ i ∈ t, s i] := Int.natCast_modEq_iff.1 hpmod
  have hpa : ∀ i ∈ t, p ≡ a i [MOD s i] := fun i hi =>
    ((hpmod'.of_dvd (Finset.dvd_prod_of_mem s hi)).trans (hk i hi))
  refine ⟨p, hpp, hpN, ?_, ?_⟩
  · have := hpa 0 ((hmem 0).2 (Or.inl rfl))
    simpa [a, s, Nat.ModEq] using this
  · intro ℓ hℓ hℓ2 hℓN
    have hℓt : ℓ ∈ t := (hmem ℓ).2 (Or.inr ⟨hℓ.one_lt.le, hℓN, hℓ, hℓ2⟩)
    have h1 := hpa ℓ hℓt
    have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
    have h2 : (p : ZMod ℓ) = (r ℓ : ZMod ℓ) := by
      rw [ZMod.natCast_eq_natCast_iff]
      simpa [a, s, hℓ0] using h1
    rw [h2]
    exact hr ℓ hℓ hℓ2

lemma sum_inv_sq_le (M : ℕ) :
    ∑ t ∈ Finset.Icc 2 M, (1 : ℝ) / ((t : ℝ) * t) ≤ 3 / 4 := by
  by_cases hM : 2 ≤ M
  · have key : ∀ M : ℕ, 2 ≤ M →
        ∑ t ∈ Finset.Icc 2 M, (1 : ℝ) / ((t : ℝ) * t) ≤ 3 / 4 - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ M hM ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
        have h1 : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) ≤
            1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        linarith
    have := key M hM
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · have : Finset.Icc 2 M = ∅ := by
      ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this]; norm_num

lemma sqfree_card (N : ℕ) :
    (N : ℝ) ≤ 4 * (((Finset.Icc 1 N).filter Squarefree).card : ℝ) := by
  classical
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ Squarefree n) ⊆
      (Finset.Icc 2 N).biUnion (fun t => (Finset.Ioc 0 N).filter (fun n => t * t ∣ n)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, hns⟩ := hn
    unfold Squarefree at hns
    push Not at hns
    obtain ⟨x, hx, hxu⟩ := hns
    have hx1 : x ≠ 1 := by
      intro h; apply hxu; rw [h]; exact isUnit_one
    have hx0 : x ≠ 0 := by
      intro h; rw [h] at hx; simp at hx; omega
    have hxn : x * x ≤ n := Nat.le_of_dvd (by omega) hx
    have hxx : x ≤ x * x := Nat.le_mul_self x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨x, ⟨by omega, by omega⟩, ⟨by omega, h2⟩, hx⟩
  have hcard : ((Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)).card ≤
      ∑ t ∈ Finset.Icc 2 N, N / (t * t) := by
    calc _ ≤ ((Finset.Icc 2 N).biUnion (fun t => (Finset.Ioc 0 N).filter (fun n => t * t ∣ n))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Finset.Icc 2 N, ((Finset.Ioc 0 N).filter (fun n => t * t ∣ n)).card :=
          Finset.card_biUnion_le
      _ = ∑ t ∈ Finset.Icc 2 N, N / (t * t) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Nat.Ioc_filter_dvd_card_eq_div N (t * t)
  have hreal : (((Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 3 / 4 * N := by
    have h1 : (((Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
        ∑ t ∈ Finset.Icc 2 N, ((N / (t * t) : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : ∑ t ∈ Finset.Icc 2 N, ((N / (t * t) : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.Icc 2 N, (N : ℝ) * (1 / ((t : ℝ) * t)) := by
      apply Finset.sum_le_sum
      intro t _
      calc ((N / (t * t) : ℕ) : ℝ) ≤ (N : ℝ) / ((t * t : ℕ) : ℝ) := Nat.cast_div_le
        _ = (N : ℝ) * (1 / ((t : ℝ) * t)) := by push_cast; ring
    rw [← Finset.mul_sum] at h2
    have h3 := sum_inv_sq_le N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hsum : ((Finset.Icc 1 N).filter Squarefree).card +
      ((Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)).card = N := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have : (((Finset.Icc 1 N).filter Squarefree).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n => ¬ Squarefree n)).card : ℝ) = N := by exact_mod_cast hsum
  linarith

lemma legendre_small (N q : ℕ) [Fact q.Prime] (hq8 : q % 8 = 5)
    (hn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≤ N → ¬ IsSquare ((q : ℕ) : ZMod ℓ)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N →
      legendreSym q (n : ℤ) = (-1) ^ (ArithmeticFunction.cardFactors n) := by
  have hprime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ N → legendreSym q (ℓ : ℤ) = -1 := by
    intro ℓ hℓ hℓN
    by_cases h2 : ℓ = 2
    · subst h2
      have hq2 : q ≠ 2 := by omega
      have h := legendreSym.at_two hq2
      rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
      have h8 : q % 2 ≠ 0 := by omega
      simp only [h8, if_false] at h
      have h8' : ¬ (q % 8 = 1 ∨ q % 8 = 7) := by omega
      simp only [h8', if_false] at h
      exact_mod_cast h
    · have : Fact ℓ.Prime := ⟨hℓ⟩
      have h4 : q % 4 = 1 := by omega
      have h := legendreSym.quadratic_reciprocity_one_mod_four h4 h2
      have hns := hn ℓ hℓ h2 hℓN
      have h' : legendreSym ℓ (q : ℤ) = -1 := (legendreSym.eq_neg_one_iff' ℓ).2 hns
      rw [← h]
      exact h'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hnN
    by_cases hn1 : n = 1
    · subst hn1; simp [legendreSym.at_one]
    · have hn1' : 2 ≤ n := by omega
      have hmf := Nat.minFac_prime hn1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : m ≠ 0 := by
        rintro rfl; simp at hm; omega
      have hmn : m < n := by
        have := hmf.two_le
        rw [hm]; nlinarith [Nat.pos_of_ne_zero hm0]
      have hpN : n.minFac ≤ N := le_trans (Nat.minFac_le (by omega)) hnN
      have hmN : m ≤ N := by omega
      have e1 := ih m hmn (Nat.pos_of_ne_zero hm0) hmN
      have e2 := hprime _ hmf hpN
      conv_lhs => rw [hm]
      push_cast
      rw [legendreSym.mul, e1, e2]
      conv_rhs => rw [hm, ArithmeticFunction.cardFactors_mul hmf.ne_zero hm0,
        ArithmeticFunction.cardFactors_apply_prime hmf]
      ring

noncomputable def chi (q : ℕ) [Fact q.Prime] : DirichletCharacter ℂ q :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

lemma chi_apply (q : ℕ) [Fact q.Prime] (n : ℕ) :
    chi q (n : ZMod q) = ((legendreSym q (n : ℤ) : ℤ) : ℂ) := by
  simp [chi, legendreSym, MulChar.ringHomComp_apply]

lemma sum_eq_card (N q : ℕ) [Fact q.Prime] (hq8 : q % 8 = 5)
    (hn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≤ N → ¬ IsSquare ((q : ℕ) : ZMod ℓ)) :
    ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * chi q (n : ZMod q) =
      (((Finset.Icc 1 N).filter Squarefree).card : ℂ) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn'
  rw [Finset.mem_Icc] at hn'
  rw [chi_apply, legendre_small N q hq8 hn n hn'.1 hn'.2]
  by_cases hsq : Squarefree n
  · rw [if_pos hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [← mul_pow]
    simp
  · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

end OMA.P275387

theorem OMA.solution : type_of% @OMA.S_mo_275387.main := by
  intro A hA
  rintro ⟨C, hC⟩
  obtain ⟨N, hN4, hNlog⟩ : ∃ N : ℕ, 4 ≤ N ∧ 4 * C < Real.log N ^ A := by
    set T : ℝ := |4 * C| + 1 with hT
    have hTpos : 0 < T := by positivity
    set L : ℝ := T ^ (1 / A) with hL
    refine ⟨⌈Real.exp L⌉₊ + 4, by omega, ?_⟩
    have h1 : Real.exp L ≤ ((⌈Real.exp L⌉₊ + 4 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (Real.exp L)
      linarith
    have h2 : L ≤ Real.log ((⌈Real.exp L⌉₊ + 4 : ℕ) : ℝ) := by
      have := Real.log_le_log (Real.exp_pos L) h1
      rwa [Real.log_exp] at this
    have hLnn : 0 ≤ L := by positivity
    have h3 : L ^ A ≤ Real.log ((⌈Real.exp L⌉₊ + 4 : ℕ) : ℝ) ^ A :=
      Real.rpow_le_rpow hLnn h2 hA.le
    have h4 : L ^ A = T := by
      rw [hL, ← Real.rpow_mul hTpos.le, one_div, inv_mul_cancel₀ hA.ne', Real.rpow_one]
    have h5 : 4 * C ≤ |4 * C| := le_abs_self _
    linarith
  obtain ⟨q, hqp, hqN, hq8, hn⟩ := OMA.P275387.exists_prime_nonres N
  have hfact : Fact q.Prime := ⟨hqp⟩
  have hnz : NeZero q := ⟨hqp.ne_zero⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hmain := hC (N : ℝ) hN2 q (OMA.P275387.chi q)
  rw [Nat.floor_natCast, OMA.P275387.sum_eq_card N q hq8 hn, Complex.norm_natCast] at hmain
  have hcard := OMA.P275387.sqfree_card N
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hLpos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hlogpos A
  rw [Real.rpow_neg hlogpos.le] at hmain
  have h6 : (N : ℝ) * Real.log (N : ℝ) ^ A ≤ 4 * C * N := by
    have h7 : (N : ℝ) ≤ 4 * (C * N * (Real.log (N : ℝ) ^ A)⁻¹) := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hLpos.le
    have h9 : 4 * (C * N * (Real.log (N : ℝ) ^ A)⁻¹) * Real.log (N : ℝ) ^ A = 4 * C * N := by
      field_simp
    linarith
  nlinarith

