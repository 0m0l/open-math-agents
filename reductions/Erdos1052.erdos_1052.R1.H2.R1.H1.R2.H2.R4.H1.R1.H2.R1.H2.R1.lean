import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1

/-!
# Bounding the even exponent from finite prime support

The two hypotheses bound the simple odd prime support in the two failure
cases of the repeated-prime guard. A finite rational product argument
then bounds the prime powers themselves.
-/

-- The merged parent is credited to @usjpin.
-- The finite-product argument is adapted from the supplied draft.

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1_H2_R1

private theorem one_add_pow_bound
    (x : ℚ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (1 : ℚ) ≤ 2 ^ k := by
      calc
        1 = (1 : ℚ) ^ k := by simp
        _ ≤ 2 ^ k := by gcongr <;> norm_num
    calc
      (1 + x) ^ (k + 1) ≤ (1 + ((2 : ℚ) ^ k - 1) * x) * (1 + x) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * x := by
        rw [pow_succ]
        have h := mul_nonneg (sub_nonneg.mpr hk)
          (mul_nonneg hx (sub_nonneg.mpr hx₁))
        nlinarith only [h]

private theorem bounded_denominators (k : ℕ) (r : ℚ) :
    ∃ B : ℕ, ∀ (T : Finset ℕ) (d : ℕ → ℕ), T.card ≤ k →
      (∀ p ∈ T, 0 < d p) →
      (∏ p ∈ T, ((1 : ℚ) + (d p : ℚ)⁻¹)) = r →
      ∀ p ∈ T, d p ≤ B := by
  classical
  induction k generalizing r with
  | zero =>
    refine ⟨0, ?_⟩
    intro T d hc hd hprod i hi
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  | succ k ih =>
    by_cases hr : 1 < r
    · obtain ⟨L, hL⟩ := exists_nat_gt (max 1 ((2 : ℚ) ^ (k + 1) / (r - 1)))
      have hL₁ : (1 : ℚ) < L := (le_max_left _ _).trans_lt hL
      have hL₀ : (0 : ℚ) < L := by linarith
      have hgap : (2 : ℚ) ^ (k + 1) < (L : ℚ) * (r - 1) :=
        (div_lt_iff₀ (sub_pos.mpr hr)).mp ((le_max_right _ _).trans_lt hL)
      have hInv : (L : ℚ)⁻¹ ≤ 1 := by
        simpa [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hL₁.le)
      choose B hB using (fun j : ℕ => ih (r / (1 + (j : ℚ)⁻¹)))
      refine ⟨max L ((Finset.range (L + 1)).sup B), ?_⟩
      intro T d hc hd hprod i hi
      have hsmall : ∃ p ∈ T, d p ≤ L := by
        by_contra h
        have hlt : r < r := calc
          r = ∏ p ∈ T, ((1 : ℚ) + (d p : ℚ)⁻¹) := hprod.symm
          _ ≤ ∏ _p ∈ T, ((1 : ℚ) + (L : ℚ)⁻¹) := by
            apply Finset.prod_le_prod
            · intro p hp
              have hp₀ : (0 : ℚ) < d p := by exact_mod_cast hd p hp
              linarith [inv_pos.mpr hp₀]
            · intro p hp
              have hpL : L < d p := lt_of_not_ge (fun hle => h ⟨p, hp, hle⟩)
              have hpL' : (L : ℚ) ≤ d p := by exact_mod_cast hpL.le
              have hinv : (d p : ℚ)⁻¹ ≤ (L : ℚ)⁻¹ := by
                simpa only [one_div] using one_div_le_one_div_of_le hL₀ hpL'
              linarith
          _ = ((1 : ℚ) + (L : ℚ)⁻¹) ^ T.card := by simp [Finset.prod_const]
          _ ≤ ((1 : ℚ) + (L : ℚ)⁻¹) ^ (k + 1) :=
            pow_le_pow_right₀ (by linarith [inv_pos.mpr hL₀]) hc
          _ ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (L : ℚ)⁻¹ :=
            one_add_pow_bound _ (inv_pos.mpr hL₀).le hInv _
          _ < r := by
            have hgap' : (2 : ℚ) ^ (k + 1) - 1 < (r - 1) * (L : ℚ) := by
              rw [mul_comm (r - 1)]
              linarith only [hgap]
            have hdiv := (div_lt_iff₀ hL₀).mpr hgap'
            rw [div_eq_mul_inv] at hdiv
            linarith only [hdiv]
        exact (lt_irrefl r) hlt
      obtain ⟨p, hp, hpL⟩ := hsmall
      by_cases hip : i = p
      · subst i
        exact hpL.trans (le_max_left _ _)
      · have hi' : i ∈ T.erase p := Finset.mem_erase.mpr ⟨hip, hi⟩
        have hc' : (T.erase p).card ≤ k := by
          have hcard := Finset.card_erase_of_mem hp
          omega
        have hp₀ : (0 : ℚ) < d p := by exact_mod_cast hd p hp
        have hp₁ : (1 : ℚ) + (d p : ℚ)⁻¹ ≠ 0 := by
          linarith [inv_pos.mpr hp₀]
        have hprod' : (∏ q ∈ T.erase p, ((1 : ℚ) + (d q : ℚ)⁻¹)) =
            r / (1 + (d p : ℚ)⁻¹) := by
          apply (eq_div_iff hp₁).2
          rw [mul_comm]
          exact (Finset.mul_prod_erase T
            (fun q : ℕ => (1 : ℚ) + (d q : ℚ)⁻¹) hp).trans hprod
        have hb := hB (d p) (T.erase p) d hc'
          (fun q hq => hd q (Finset.mem_of_mem_erase hq)) hprod' i hi'
        have hsup : B (d p) ≤ (Finset.range (L + 1)).sup B :=
          Finset.le_sup (Finset.mem_range.mpr (by omega))
        exact hb.trans (hsup.trans (le_max_right _ _))
    · refine ⟨0, ?_⟩
      intro T d hc hd hprod i hi
      have hrest : (1 : ℚ) ≤ ∏ p ∈ T.erase i, (1 + (d p : ℚ)⁻¹) := by
        calc
          1 = ∏ _p ∈ T.erase i, (1 : ℚ) := by simp
          _ ≤ _ := by
            apply Finset.prod_le_prod (fun _ _ => zero_le_one)
            intro p hp
            have hp₀ : (0 : ℚ) < d p := by
              exact_mod_cast hd p (Finset.mem_of_mem_erase hp)
            linarith [inv_pos.mpr hp₀]
      have hi₀ : (0 : ℚ) < d i := by exact_mod_cast hd i hi
      have hi₁ : (1 : ℚ) < 1 + (d i : ℚ)⁻¹ := by linarith [inv_pos.mpr hi₀]
      have hr' : 1 < r := calc
        1 < (1 : ℚ) + (d i : ℚ)⁻¹ := hi₁
        _ ≤ (1 + (d i : ℚ)⁻¹) * (∏ p ∈ T.erase i, (1 + (d p : ℚ)⁻¹)) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hrest (zero_le_one.trans hi₁.le)
        _ = r := (Finset.mul_prod_erase T
          (fun p : ℕ => (1 : ℚ) + (d p : ℚ)⁻¹) hi).trans hprod
      exact (hr hr').elim

def H1 : Prop :=
  ∀ K z e : ℕ, ∃ B : ℕ, ∀ (T : Finset ℕ) (b : ℕ → ℕ),
    (∀ p ∈ T, p.Prime ∧ 0 < b p) →
    2 ∈ T → b z = e → Even (b 2) → 2 ≤ b 2 →
    (∏ p ∈ T, (1 + ((p ^ b p : ℕ) : ℚ)⁻¹)) = 2 →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      let U := T.filter (fun x => p ∣ 1 + x ^ b x)
      U.card ≤ b p ∧ (0 < U.card ↔ p ∈ T)) →
    let S := T.filter (fun p => p ≠ 2 ∧ 2 ≤ b p)
    S.card ≤ K → z ∈ S →
    (∃ q ∈ S, q < 128 ∨ q < S.card + 3) →
    T.card ≤ S.card + B

def H2 : Prop :=
  ∀ K z e : ℕ, ∃ B : ℕ, ∀ (T : Finset ℕ) (b : ℕ → ℕ),
    (∀ p ∈ T, p.Prime ∧ 0 < b p) →
    2 ∈ T → b z = e → Even (b 2) → 2 ≤ b 2 →
    (∏ p ∈ T, (1 + ((p ^ b p : ℕ) : ℚ)⁻¹)) = 2 →
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      let U := T.filter (fun x => p ∣ 1 + x ^ b x)
      U.card ≤ b p ∧ (0 < U.card ↔ p ∈ T)) →
    let S := T.filter (fun p => p ≠ 2 ∧ 2 ≤ b p)
    S.card ≤ K → z ∈ S →
    (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (2101 / 2097 : ℚ) <
      (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) →
    T.card ≤ S.card + B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 K z e
  obtain ⟨B1, hB1⟩ := h1 K z e
  obtain ⟨B2, hB2⟩ := h2 K z e
  obtain ⟨A, hA⟩ := bounded_denominators (K + max B1 B2) 2
  refine ⟨A, ?_⟩
  intro a _ hex
  obtain ⟨n, hn, _, _, _, S, hS, hbad, hK, hz, ha, he, hev, ha₂, _, _, _, _⟩ := hex
  have hn₀ : n ≠ 0 := hn.2.ne'
  let T := n.primeFactors
  let b := n.factorization
  let d : ℕ → ℕ := fun p => p ^ b p
  have hT : ∀ p ∈ T, p.Prime ∧ 0 < b p := by
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hp₁ : p ^ (1 : ℕ) ∣ n := by simpa using hpn
    exact ⟨hpp, (hpp.pow_dvd_iff_le_factorization hn₀).mp hp₁⟩
  have hd : ∀ p ∈ T, 0 < d p := by
    intro p hp
    exact pow_pos (hT p hp).1.pos _
  have h2T : 2 ∈ T := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn₀⟩
    have hle : 1 ≤ n.factorization 2 := by omega
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn₀).mpr hle
  have hprod : (∏ p ∈ T, (1 + d p)) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hbase : (∏ p ∈ T, d p) = n := by
    change (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n
    exact Nat.prod_factorization_pow_eq_self hn₀
  have hab : (∏ p ∈ T, ((1 : ℚ) + (d p : ℚ)⁻¹)) = 2 := by
    have hnum := congrArg (fun m : ℕ => (m : ℚ)) hprod
    have hden := congrArg (fun m : ℕ => (m : ℚ)) hbase
    push_cast at hnum hden
    calc
      _ = ∏ p ∈ T, ((1 : ℚ) + (d p : ℚ)) / (d p : ℚ) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp₀ : (d p : ℚ) ≠ 0 := by exact_mod_cast (hd p hp).ne'
        field_simp [hp₀] <;> ring
      _ = 2 := by
        rw [Finset.prod_div_distrib, hnum, hden]
        have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn₀
        field_simp [hnq]
  have hcapacity : ∀ p : ℕ, p.Prime → p ≠ 2 →
      let U := T.filter (fun x => p ∣ 1 + d x)
      U.card ≤ b p ∧ (0 < U.card ↔ p ∈ T) := by
    intro p hp hp₂
    let U := T.filter (fun x => p ∣ 1 + d x)
    change U.card ≤ b p ∧ (0 < U.card ↔ p ∈ T)
    have hnot : ¬ p ∣ 2 := by
      intro h
      exact hp₂ (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
    have hcop := hp.coprime_iff_not_dvd.mpr hnot
    have hpow (V : Finset ℕ) :
        (∀ x ∈ V, p ∣ 1 + d x) → p ^ V.card ∣ ∏ x ∈ V, (1 + d x) := by
      induction V using Finset.induction_on with
      | empty => simp
      | @insert x V hx ih =>
        intro hV
        have hc : (insert x V).card = V.card + 1 := by simp [hx]
        rw [hc, Finset.prod_insert hx, pow_succ']
        exact Nat.mul_dvd_mul (hV x (Finset.mem_insert_self _ _))
          (ih (fun y hy => hV y (Finset.mem_insert_of_mem hy)))
    have hsub : U ⊆ T := Finset.filter_subset _ _
    have hdiv : (∏ x ∈ U, (1 + d x)) ∣ ∏ x ∈ T, (1 + d x) := by
      refine ⟨∏ x ∈ T \ U, (1 + d x), ?_⟩
      rw [mul_comm, Finset.prod_sdiff hsub]
    have h2n : p ^ U.card ∣ 2 * n := by
      rw [← hprod]
      exact (hpow U (fun x hx => (Finset.mem_filter.mp hx).2)).trans hdiv
    have hpn : p ^ U.card ∣ n := (hcop.pow_left _).dvd_of_dvd_mul_left h2n
    have hc : U.card ≤ b p := (hp.pow_dvd_iff_le_factorization hn₀).mp hpn
    refine ⟨hc, ⟨?_, ?_⟩⟩
    · intro hU
      have hp₁ : 1 ≤ b p := by omega
      have hpd : p ∣ n := by simpa using (hp.pow_dvd_iff_le_factorization hn₀).mpr hp₁
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hn₀⟩
    · intro hpT
      have find_source (V : Finset ℕ) :
          p ∣ (∏ x ∈ V, (1 + d x)) → ∃ x ∈ V, p ∣ 1 + d x := by
        induction V using Finset.induction_on with
        | empty =>
          intro h
          have hp₁ : p ∣ (1 : ℕ) := by simpa using h
          have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hp₁
          have htwo := hp.two_le
          omega
        | @insert x V hx ih =>
          rw [Finset.prod_insert hx]
          intro h
          rcases hp.dvd_mul.mp h with hhead | htail
          · exact ⟨x, Finset.mem_insert_self _ _, hhead⟩
          · obtain ⟨y, hy, hpy⟩ := ih htail
            exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      have hp_prod : p ∣ ∏ x ∈ T, (1 + d x) := by
        rw [hprod]
        exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hpT).2.1 2
      obtain ⟨x, hx, hpx⟩ := find_source T hp_prod
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩
  have hSS : T.filter (fun p => p ≠ 2 ∧ 2 ≤ b p) = S := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, hS p]
    constructor
    · rintro ⟨hp, hp₂, hbp⟩
      have hpp := (hT p hp).1
      exact ⟨hpp, hp₂, (hpp.pow_dvd_iff_le_factorization hn₀).mpr hbp⟩
    · rintro ⟨hpp, hp₂, hpn⟩
      have hpT : p ∈ T := Nat.mem_primeFactors.mpr
        ⟨hpp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hpn, hn₀⟩
      exact ⟨hpT, hp₂, (hpp.pow_dvd_iff_le_factorization hn₀).mp hpn⟩
  have ha' : b 2 = a := ha
  have hev' : Even (b 2) := by rwa [ha']
  have ha₂' : 2 ≤ b 2 := by rwa [ha']
  have hs1 := hB1 T b hT h2T he hev' ha₂' hab hcapacity
  have hs2 := hB2 T b hT h2T he hev' ha₂' hab hcapacity
  simp only [hSS] at hs1 hs2
  have hcard : T.card ≤ K + max B1 B2 := by
    by_cases hc : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q
    · have hgt : (2101 / 2097 : ℚ) <
          (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) :=
        lt_of_not_ge (fun hle => hbad ⟨hc, hle⟩)
      have ht := hs2 hK hz hc hgt
      have hm := le_max_right B1 B2
      omega
    · have hsmall : ∃ q ∈ S, q < 128 ∨ q < S.card + 3 := by
        by_contra hh
        apply hc
        intro q hq
        exact ⟨le_of_not_gt (fun hq' => hh ⟨q, hq, Or.inl hq'⟩),
          le_of_not_gt (fun hq' => hh ⟨q, hq, Or.inr hq'⟩)⟩
      have ht := hs1 hK hz hsmall
      have hm := le_max_left B1 B2
      omega
  have hA₂ := hA T d hcard hd hab 2 h2T
  change 2 ^ b 2 ≤ A at hA₂
  rw [ha'] at hA₂
  have hle (j : ℕ) : j ≤ (2 : ℕ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hj : 0 < (2 : ℕ) ^ j := by positivity
      omega
  exact (hle a).trans hA₂

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1_H2_R1
