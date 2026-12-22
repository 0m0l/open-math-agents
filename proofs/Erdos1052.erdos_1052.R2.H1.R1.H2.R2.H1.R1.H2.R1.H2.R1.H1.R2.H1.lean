import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2

theorem L1 : ∀ (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n), n.primeFactors.prod (fun p => 1 + p ^ n.factorization p) = 2 * n := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hsplit :
      (n.primeFactors \ S).prod (fun p => 1 + p ^ n.factorization p) *
          S.prod (fun p => 1 + p ^ n.factorization p) =
        n.primeFactors.prod (fun p => 1 + p ^ n.factorization p) := by
    apply Finset.prod_sdiff
    exact hsub
  have hS :
      S.prod (fun p => 1 + p ^ n.factorization p) = S.prod (fun p => p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    change p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) at hp
    have hpow : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
    rw [hpow, pow_one, Nat.add_comm 1 p]
  rw [← hsplit, hS]
  simpa only [S, Nat.add_comm] using
    (OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.separated_product hn)

theorem L2 : ∀ (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n), 2 ≤ n.primeFactors.card := by
  intro n hn
  by_contra h
  have hprod := L1 n hn
  by_cases hz : n.primeFactors.card = 0
  · have hs : n.primeFactors = ∅ := Finset.card_eq_zero.mp hz
    rw [hs, Finset.prod_empty] at hprod
    omega
  · have hc : n.primeFactors.card = 1 := by omega
    obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hc
    have hmem : p ∈ n.primeFactors := by simp [hs]
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hd : p ^ n.factorization p ∣ n :=
      (hp.pow_dvd_iff_le_factorization hn.2.ne').2 le_rfl
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn.2 hd
    rw [hs, Finset.prod_singleton] at hprod
    have he : n = 1 := by omega
    subst n
    have hi : Finset.Ico (1 : ℕ) 1 = ∅ := by decide
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors, hi] at hn

theorem L3 : ∀ (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n), 2 ∈ n.primeFactors ∧ 0 < n.factorization 2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hmem : 2 ∈ n.primeFactors := by
    by_contra hnot
    have hcard : 1 < n.primeFactors.card := L2 n hn
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
    have heven (r : ℕ) (hr : r ∈ n.primeFactors) :
        2 ∣ 1 + r ^ n.factorization r := by
      have hrprime : r.Prime := (Nat.mem_primeFactors.mp hr).1
      have hr2 : r ≠ 2 := by
        intro h
        subst r
        exact hnot hr
      have hodd : Odd (r ^ n.factorization r) := by
        apply Odd.pow
        exact hrprime.odd_of_ne_two hr2
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hp
      · exact hq
    have hpq' : p ∉ ({q} : Finset ℕ) := by
      simpa only [Finset.mem_singleton] using hpq
    have hpair : 2 * 2 ∣ ({p, q} : Finset ℕ).prod
        (fun r => 1 + r ^ n.factorization r) := by
      simpa only [Finset.prod_insert hpq', Finset.prod_singleton] using
        mul_dvd_mul (heven p hp) (heven q hq)
    have hprod : ({p, q} : Finset ℕ).prod (fun r => 1 + r ^ n.factorization r) ∣
        n.primeFactors.prod (fun r => 1 + r ^ n.factorization r) := by
      apply Finset.prod_dvd_prod_of_subset
      exact hsub
    have hfour : 4 ∣ 2 * n := by
      rw [← L1 n hn]
      exact dvd_trans hpair hprod
    obtain ⟨k, hk⟩ := hfour
    have hd : 2 ∣ n := ⟨k, by omega⟩
    exact hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
  refine ⟨hmem, ?_⟩
  have hd : 2 ∣ n := (Nat.mem_primeFactors.mp hmem).2.1
  have hiff : (2 : ℕ) ^ 1 ∣ n ↔ 1 ≤ n.factorization 2 := by
    apply Nat.Prime.pow_dvd_iff_le_factorization <;>
      first | exact Nat.prime_two | exact hn0
  exact hiff.mp (by simpa only [pow_one] using hd)

theorem L4 : ∀ (a : ℕ) (ha : 0 < a), (¬ (2 : ℕ) ∣ 1 + 2 ^ a) ∧ Nat.Coprime (1 + 2 ^ a) 2 := by
  intro a ha
  have hnd : ¬ (2 : ℕ) ∣ 1 + 2 ^ a := by
    cases a with
    | zero => omega
    | succ b =>
      rintro ⟨k, hk⟩
      rw [pow_succ] at hk
      omega
  exact ⟨hnd, (Nat.prime_two.coprime_iff_not_dvd.mpr hnd).symm⟩

theorem L5 : ∀ (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n), 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  let a := n.factorization 2
  let s := 1 + (2 : ℕ) ^ a
  change s ∣ n / 2 ^ a
  obtain ⟨hmem, ha⟩ := L3 n hn
  have hprod : s ∣ 2 * n := by
    rw [← L1 n hn]
    exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpow : (2 : ℕ) ^ a ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).2 le_rfl
  have heq : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    calc
      2 * n = 2 * ((n / 2 ^ a) * 2 ^ a) :=
        congrArg (fun x : ℕ => 2 * x) (Nat.div_mul_cancel hpow).symm
      _ = 2 ^ (a + 1) * (n / 2 ^ a) := by
        rw [pow_succ]
        ac_rfl
  have hcop : Nat.Coprime s (2 ^ (a + 1)) :=
    (L4 a ha).2.pow_right _
  rw [heq] at hprod
  exact hcop.dvd_of_dvd_mul_left hprod

theorem L6 : ∀ (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n), (1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 ∧ ∀ (r : ℕ), r.Prime → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors.erase 2) := by
  intro n hn
  refine ⟨L5 n hn, ?_⟩
  intro r hr hseed
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpow : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hquot : n / 2 ^ n.factorization 2 ∣ n :=
    ⟨2 ^ n.factorization 2, (Nat.div_mul_cancel hpow).symm⟩
  have hrdvd : r ∣ n := dvd_trans (dvd_trans hseed (L5 n hn)) hquot
  have hrne : r ≠ 2 := by
    intro heq
    subst r
    exact (L4 (n.factorization 2) (L3 n hn).2).1 hseed
  exact Finset.mem_erase.mpr ⟨hrne, Nat.mem_primeFactors.mpr ⟨hr, hrdvd, hn0⟩⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  exact L6
