import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1

/-!
# Proof of Erdos1052.erdos_1052.R6.H2.R2.H2.R2.H2.R1.H2

Finiteness of bounded-length multisets of positive integers `x` with fixed rational
product `∏ (1 + 1 / x) = q`, applied to the prime-power factors `p ^ n.factorization p`
of a unitary perfect number with at most `K` distinct prime factors.
-/

open scoped Classical

private def invFactor (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

private lemma one_add_inv_pow_le (m n : ℕ) (hm : 1 ≤ m) :
    (invFactor m) ^ n ≤ 1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
  simp only [invFactor]
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have hm_ge : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hcast : ((2 ^ (n + 1) - 1 : ℕ) : ℚ) = 2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1 := by
      have h1 : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      exact_mod_cast h1
    rw [pow_succ, hcast]
    have h1 : (1 + 1 / (m : ℚ)) ^ n * (1 + 1 / (m : ℚ)) ≤
        (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have h2 : ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) ≤
        ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
      have hinv : 1 / (m : ℚ) ≤ 1 := (div_le_one hm_pos).mpr hm_ge
      calc ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ))
          ≤ ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * 1 :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := mul_one _
    have hexp : (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) =
        1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by ring
    have hrhs : 1 + (2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1) / (m : ℚ) =
        1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by ring
    linarith

private lemma multiset_prod_le_pow {M : Multiset ℕ} {c : ℚ} (hc : 0 ≤ c)
    (hle : ∀ x ∈ M, 0 ≤ invFactor x ∧ invFactor x ≤ c) :
    (M.map invFactor).prod ≤ c ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := hle a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 ≤ invFactor x ∧ invFactor x ≤ c :=
      fun x hx => hle x (Multiset.mem_cons_of_mem hx)
    have hs_nonneg : 0 ≤ (s.map invFactor).prod :=
      Multiset.prod_nonneg fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact (hs x hx).1
    exact mul_le_mul ha.2 (ih hs) hs_nonneg hc

private lemma multiset_prod_gt_one {M : Multiset ℕ} (hne : M ≠ 0) (hpos : ∀ x ∈ M, 0 < x) :
    (1 : ℚ) < (M.map invFactor).prod := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons]
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast hpos a ha
  have h1 : (1 : ℚ) < invFactor a := by
    simp only [invFactor]
    linarith [show (0 : ℚ) < 1 / (a : ℚ) by positivity]
  have h2 : (1 : ℚ) ≤ ((M.erase a).map invFactor).prod := by
    apply Multiset.one_le_prod
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [invFactor]
    have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hpos x (Multiset.mem_of_mem_erase hx)
    linarith [show (0 : ℚ) < 1 / (x : ℚ) by positivity]
  nlinarith

private lemma multiset_prod_one_add_inv_finite :
    ∀ (k : ℕ) (q : ℚ),
      {M : Multiset ℕ | M.card ≤ k ∧ (∀ x ∈ M, 0 < x) ∧
        (M.map invFactor).prod = q}.Finite := by
  intro k
  induction k with
  | zero =>
    intro q
    apply (Set.finite_singleton (0 : Multiset ℕ)).subset
    rintro M ⟨hcard, _, _⟩
    exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  | succ k ih =>
    intro q
    have hsplit :
        {M : Multiset ℕ | M.card ≤ k + 1 ∧ (∀ x ∈ M, 0 < x) ∧
          (M.map invFactor).prod = q} ⊆
        {(0 : Multiset ℕ)} ∪
        {M : Multiset ℕ | M ≠ 0 ∧ M.card ≤ k + 1 ∧ (∀ x ∈ M, 0 < x) ∧
          (M.map invFactor).prod = q} := by
      intro M hM
      by_cases h0 : M = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, hM⟩
    apply Set.Finite.subset _ hsplit
    apply Set.Finite.union (Set.finite_singleton 0)
    by_cases hq : 1 < q
    · let B : ℕ := Nat.ceil (((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (q - 1))
      have hsub :
          {M : Multiset ℕ | M ≠ 0 ∧ M.card ≤ k + 1 ∧ (∀ x ∈ M, 0 < x) ∧
            (M.map invFactor).prod = q} ⊆
          ⋃ m ∈ (Finset.Icc 1 B : Set ℕ),
            (fun M' => m ::ₘ M') ''
              {M' : Multiset ℕ | M'.card ≤ k ∧ (∀ x ∈ M', 0 < x) ∧
                (M'.map invFactor).prod = q / invFactor m} := by
        rintro M ⟨hne, hcard, hpos, hprod⟩
        have hfs_ne : M.toFinset.Nonempty := by
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
        let m : ℕ := M.toFinset.min' hfs_ne
        have hm_mem : m ∈ M := Multiset.mem_toFinset.mp (Finset.min'_mem M.toFinset hfs_ne)
        have hm_pos : 0 < m := hpos m hm_mem
        have hm_le : ∀ x ∈ M, m ≤ x := fun x hx =>
          Finset.min'_le M.toFinset x (Multiset.mem_toFinset.mpr hx)
        have hm_q_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
        have hfac_ge1 : (1 : ℚ) ≤ invFactor m := by
          simp only [invFactor]
          linarith [show (0 : ℚ) ≤ 1 / (m : ℚ) by positivity]
        have hq_le_pow : q ≤ (invFactor m) ^ (k + 1) := by
          rw [← hprod]
          have h1 : (M.map invFactor).prod ≤ (invFactor m) ^ M.card := by
            apply multiset_prod_le_pow (by linarith)
            intro x hx
            have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hpos x hx
            have hmx : (m : ℚ) ≤ (x : ℚ) := by exact_mod_cast hm_le x hx
            have hdiv : 1 / (x : ℚ) ≤ 1 / (m : ℚ) := one_div_le_one_div_of_le hm_q_pos hmx
            simp only [invFactor]
            exact ⟨by positivity, by linarith⟩
          have h2 : (invFactor m) ^ M.card ≤ (invFactor m) ^ (k + 1) :=
            pow_le_pow_right₀ hfac_ge1 hcard
          linarith
        have hq_le_lin : q ≤ 1 + ((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (m : ℚ) :=
          hq_le_pow.trans (one_add_inv_pow_le m (k + 1) hm_pos)
        have hm_le_B : m ≤ B := by
          have hq1_pos : (0 : ℚ) < q - 1 := by linarith
          have hmul : (q - 1) * (m : ℚ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℚ) := by
            have hsub' : q - 1 ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := by linarith
            exact (le_div_iff₀ hm_q_pos).mp hsub'
          have hdiv : (m : ℚ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (q - 1) :=
            (le_div_iff₀ hq1_pos).mpr (by linarith)
          have hceil : (m : ℚ) ≤ (B : ℚ) := hdiv.trans (Nat.le_ceil _)
          exact_mod_cast hceil
        refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_B⟩, M.erase m, ?_,
          Multiset.cons_erase hm_mem⟩
        refine ⟨?_, fun x hx => hpos x (Multiset.mem_of_mem_erase hx), ?_⟩
        · have hce : (M.erase m).card = M.card - 1 := Multiset.card_erase_of_mem hm_mem
          have hpos_card : 1 ≤ M.card := Multiset.card_pos.mpr hne
          omega
        · have hfac : invFactor m ≠ 0 := by linarith
          have hcons : invFactor m * ((M.erase m).map invFactor).prod = q := by
            rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hm_mem]
            exact hprod
          exact eq_div_of_mul_eq hfac (by linarith)
      apply Set.Finite.subset _ hsub
      exact (Finset.finite_toSet (Finset.Icc 1 B)).biUnion fun m _ =>
        (ih (q / invFactor m)).image _
    · have hempty :
          {M : Multiset ℕ | M ≠ 0 ∧ M.card ≤ k + 1 ∧ (∀ x ∈ M, 0 < x) ∧
            (M.map invFactor).prod = q} = ∅ := by
        ext M
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hne _ hpos hprod
        have hgt := multiset_prod_gt_one hne hpos
        linarith
      rw [hempty]
      exact Set.finite_empty

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  let F : Finset (Multiset ℕ) := (multiset_prod_one_add_inv_finite K 2).toFinset
  let A : ℕ := F.sup (fun M => M.toFinset.sup id)
  refine ⟨A, ?_⟩
  intro n ⟨hn_pos, hprod⟩ hcard
  by_cases h2 : 2 ∈ n.primeFactors
  · let M : Multiset ℕ := n.primeFactors.val.map (fun p => p ^ n.factorization p)
    have hM_mem : M ∈ F := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_, ?_⟩
      · simpa [M] using hcard
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
        exact pow_pos hp'.pos _
      · have hmap : (M.map invFactor).prod =
            ∏ p ∈ n.primeFactors, invFactor (p ^ n.factorization p) := by
          dsimp only [M]
          rw [Multiset.map_map]
          rfl
        rw [hmap]
        have hfrac : ∏ p ∈ n.primeFactors, invFactor (p ^ n.factorization p) =
            (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
            (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
          rw [← Finset.prod_div_distrib]
          apply Finset.prod_congr rfl
          intro p hp
          simp only [invFactor]
          have hp_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
            exact_mod_cast pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
          push_cast
          field_simp [hp_pos.ne']
          ring
        rw [hfrac]
        have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) =
            2 * (n : ℚ) := by
          have : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) = 2 * n := hprod
          exact_mod_cast this
        have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
          have : (∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) = n :=
            Nat.prod_factorization_pow_eq_self hn_pos.ne'
          exact_mod_cast this
        rw [hnum, hden]
        have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        field_simp [hnq]
    have h2pow_mem : 2 ^ n.factorization 2 ∈ M :=
      Multiset.mem_map.mpr ⟨2, h2, rfl⟩
    have h2pow_le : 2 ^ n.factorization 2 ≤ A := by
      have h1 : 2 ^ n.factorization 2 ≤ M.toFinset.sup id :=
        Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr h2pow_mem)
      exact h1.trans (Finset.le_sup (f := fun M : Multiset ℕ => M.toFinset.sup id) hM_mem)
    have hval_eq : padicValNat 2 n = n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
    rw [hval_eq]
    have hlt : n.factorization 2 < 2 ^ n.factorization 2 := Nat.lt_two_pow_self
    omega
  · have hndvd : ¬ (2 ∣ n) := by
      intro hd
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn_pos.ne'⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le _
