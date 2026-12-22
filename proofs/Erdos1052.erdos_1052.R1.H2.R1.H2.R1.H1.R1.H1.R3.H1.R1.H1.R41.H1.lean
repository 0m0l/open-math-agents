import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R41

/-!
Unitary perfect numbers prime to three have even 2-adic exponent at least fifty,
and every exact odd prime power is congruent to one modulo three.
-/

lemma aux_even_of_pow_mod (a : ℕ) (h : 2 ^ a % 3 = 1) : Even a := by
  rcases Nat.even_or_odd a with hev | hod
  · exact hev
  · exfalso
    obtain ⟨k, hk⟩ := hod
    have h4 : (4 : ℕ) ^ k % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have heq : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [hk, heq, Nat.mul_mod, h4] at h
    norm_num at h

def auxSeq (m : ℕ) : ℚ := ∏ j ∈ Finset.range m, (1 + (6 * (j : ℚ) + 7)⁻¹)

lemma auxSeq_pos (m : ℕ) : 0 < auxSeq m := by
  unfold auxSeq
  apply Finset.prod_pos
  intro j hj
  have h1 : (0 : ℚ) ≤ (6 * (j : ℚ) + 7)⁻¹ := by positivity
  linarith

lemma auxSeq_mono {s t : ℕ} (h : s ≤ t) : auxSeq s ≤ auxSeq t := by
  unfold auxSeq
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_subset_range.mpr h)
  · intro i hi
    have h1 : (0 : ℚ) ≤ (6 * (i : ℚ) + 7)⁻¹ := by positivity
    linarith
  · intro i hi his
    have h1 : (0 : ℚ) ≤ (6 * (i : ℚ) + 7)⁻¹ := by positivity
    linarith

lemma aux_sorted_bound (S : Finset ℕ) (hS : ∀ q ∈ S, q % 6 = 1 ∧ 1 < q) :
    ∏ q ∈ S, (1 + (q : ℚ)⁻¹) ≤ auxSeq S.card := by
  unfold auxSeq
  set f := S.orderEmbOfFin (rfl : S.card = S.card) with hf
  have hge : ∀ k : ℕ, ∀ hk : k < S.card, 6 * k + 7 ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : f ⟨0, hk⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩
      obtain ⟨h6, h1⟩ := hS _ hmem
      omega
    | succ k ih =>
      intro hk
      have hk2 : k < S.card := Nat.lt_of_succ_lt hk
      have ihv := ih hk2
      have hmem1 : f ⟨k, hk2⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨k, hk2⟩
      have hmem2 : f ⟨k + 1, hk⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨k + 1, hk⟩
      obtain ⟨h61, -⟩ := hS _ hmem1
      obtain ⟨h62, -⟩ := hS _ hmem2
      have hlt : f ⟨k, hk2⟩ < f ⟨k + 1, hk⟩ := by
        apply f.strictMono
        exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
      omega
  have hprod_eq : ∏ q ∈ S, (1 + (q : ℚ)⁻¹) = ∏ i : Fin S.card, (1 + ((f i : ℕ) : ℚ)⁻¹) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S (rfl : S.card = S.card)]
    rw [Finset.prod_map]
    rfl
  rw [hprod_eq]
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => (1 + (6 * (j : ℚ) + 7)⁻¹)) S.card]
  apply Finset.prod_le_prod
  · intro i hi
    have h1 : (0 : ℚ) ≤ ((f i : ℕ) : ℚ)⁻¹ := by positivity
    linarith
  · intro i hi
    have hleb : 6 * (i : ℕ) + 7 ≤ f i := hge (i : ℕ) i.isLt
    have hcast : (6 * (i : ℚ) + 7) ≤ ((f i : ℕ) : ℚ) := by exact_mod_cast hleb
    have hpos : (0 : ℚ) < 6 * (i : ℚ) + 7 := by positivity
    have hinv := inv_anti₀ hpos hcast
    linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R41.H1 := by
  intro n hn h3n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprodNat := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  set a := padicValNat 2 n with ha_def
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem_iff : (2 ∈ n.primeFactors) ↔ a ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hmod : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hdvd1 : (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprodNat]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
    have hdvdq : p ^ n.factorization p ∣ n := by
      have hd := Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hp
      rw [hself] at hd
      exact hd
    have hlt : p ^ n.factorization p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    by_cases h0 : p ^ n.factorization p % 3 = 0
    · exfalso
      exact h3n ((Nat.dvd_of_mod_eq_zero h0).trans hdvdq)
    by_cases h2 : p ^ n.factorization p % 3 = 2
    · exfalso
      have h3dvd : 3 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
      have h32n : 3 ∣ 2 * n := h3dvd.trans hdvd1
      rcases ((by norm_num : Nat.Prime 3).dvd_mul.mp h32n) with h | h
      · norm_num at h
      · exact h3n h
    omega
  have heven : Even a := by
    by_cases ha0 : a = 0
    · rw [ha0]
      exact ⟨0, rfl⟩
    · have h2mem : 2 ∈ n.primeFactors := h2mem_iff.mpr ha0
      have hm := hmod 2 h2mem
      rw [hfac2] at hm
      exact aux_even_of_pow_mod a hm
  have hQr : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) = 2 * (n : ℚ) := by
      exact_mod_cast hprodNat
    have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hself
    have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    calc ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)
        = (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
            (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
          rw [← Finset.prod_div_distrib]
          apply Finset.prod_congr rfl
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast pow_ne_zero _ hpp.ne_zero
          field_simp
          push_cast
          ring
      _ = (2 * (n : ℚ)) / (n : ℚ) := by rw [hnum, hden]
      _ = 2 := by field_simp
  set T := n.primeFactors.filter (fun p => p ≠ 2) with hTdef
  have htcard : T.card ≤ a + 1 := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hinjPF : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hinjT : Set.InjOn (fun p => p ^ n.factorization p) T := by
    apply hinjPF.mono
    rw [hTdef]
    exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
  set Q := T.image (fun p => p ^ n.factorization p) with hQdef
  have hQcard : Q.card = T.card := Finset.card_image_of_injOn hinjT
  have hodd_le_card : ∏ p ∈ T, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤ auxSeq T.card := by
    have hprod_image : ∏ q ∈ Q, (1 + (q : ℚ)⁻¹) =
        ∏ p ∈ T, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) := Finset.prod_image hinjT
    rw [← hprod_image, ← hQcard]
    apply aux_sorted_bound
    intro q hq
    rw [hQdef] at hq
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
    rw [hTdef] at hpT
    obtain ⟨hp, hpne⟩ := Finset.mem_filter.mp hpT
    have hprime := Nat.prime_of_mem_primeFactors hp
    constructor
    · have h3 := hmod p hp
      have hodd : Odd (p ^ n.factorization p) := (hprime.odd_of_ne_two hpne).pow
      have h2m : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    · exact Nat.one_lt_pow (hexp p hp).ne' hprime.one_lt
  have hodd_le : ∏ p ∈ T, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤ auxSeq (a + 1) :=
    hodd_le_card.trans (auxSeq_mono htcard)
  have h50 : 50 ≤ a := by
    by_contra hlt
    by_cases ha0 : a = 0
    · have h2not : 2 ∉ n.primeFactors := by simp [h2mem_iff, ha0]
      have hTeq : T = n.primeFactors := by
        rw [hTdef]
        apply Finset.filter_true_of_mem
        intro p hp hpe
        exact h2not (hpe ▸ hp)
      have ht1 : T.card ≤ 1 := by omega
      have hle2 : (2 : ℚ) ≤ auxSeq 1 := by
        rw [← hQr, ← hTeq]
        exact hodd_le_card.trans (auxSeq_mono ht1)
      have hseq1 : auxSeq 1 < 2 := by norm_num [auxSeq, Finset.prod_range_succ]
      linarith
    · have h2mem : 2 ∈ n.primeFactors := h2mem_iff.mpr ha0
      have h2notT : 2 ∉ T := by
        rw [hTdef]
        simp
      have hsplitPF : insert 2 T = n.primeFactors := by
        ext p
        rw [hTdef]
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hp, -⟩)
          · exact h2mem
          · exact hp
        · intro hp
          by_cases hpe : p = 2
          · exact Or.inl hpe
          · exact Or.inr ⟨hp, hpe⟩
      have hsplit : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)
          = (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) *
            ∏ p ∈ T, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) := by
        rw [← hsplitPF, Finset.prod_insert h2notT, hfac2]
      have hFpos : (0 : ℚ) ≤ (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) := by
        have h1 : (0 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ)⁻¹ := by positivity
        linarith
      have hmain_le : (2 : ℚ) ≤ (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) * auxSeq (a + 1) := by
        rw [← hQr, hsplit]
        exact mul_le_mul_of_nonneg_left hodd_le hFpos
      have ha48 : a ≤ 48 := by
        obtain ⟨k, hk⟩ := heven
        omega
      have ha2 : 2 ≤ a := by
        obtain ⟨k, hk⟩ := heven
        omega
      by_cases ha10 : a ≤ 10
      · have hFle : (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) ≤ (1 + (4 : ℚ)⁻¹) := by
          have hpow : (4 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by
            have hn4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
            have hn4' : (4 : ℕ) ≤ 2 ^ a := by simpa using hn4
            exact_mod_cast hn4'
          have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 4) hpow
          linarith
        have hbound : (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) * auxSeq (a + 1) ≤ (1 + (4 : ℚ)⁻¹) * auxSeq 11 :=
          mul_le_mul hFle (auxSeq_mono (by omega)) (le_of_lt (auxSeq_pos _)) (by norm_num)
        have hnum11 : (1 + (4 : ℚ)⁻¹) * auxSeq 11 < 2 := by
          norm_num [auxSeq, Finset.prod_range_succ]
        linarith
      · have ha11 : 11 ≤ a := by omega
        have hFle : (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) ≤ (1 + (2048 : ℚ)⁻¹) := by
          have hpow : (2048 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by
            have hn4 : 2 ^ 11 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha11
            have hn4' : (2048 : ℕ) ≤ 2 ^ a := by simpa using hn4
            exact_mod_cast hn4'
          have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2048) hpow
          linarith
        have hbound : (1 + ((2 ^ a : ℕ) : ℚ)⁻¹) * auxSeq (a + 1) ≤
            (1 + (2048 : ℚ)⁻¹) * auxSeq 49 :=
          mul_le_mul hFle (auxSeq_mono (by omega)) (le_of_lt (auxSeq_pos _)) (by norm_num)
        have hnum49 : (1 + (2048 : ℚ)⁻¹) * auxSeq 49 < 2 := by
          norm_num [auxSeq, Finset.prod_range_succ]
        linarith
  refine ⟨heven, h50, ?_⟩
  intro p hp hpne
  exact hmod p hp
