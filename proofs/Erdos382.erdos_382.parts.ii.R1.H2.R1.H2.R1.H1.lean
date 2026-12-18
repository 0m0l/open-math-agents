import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where auto-params
-- check each factorization

/-- A prime dividing a product of factors that are all at most `B` is at most `B`. -/
lemma f {q m B : ℕ} (hq : q.Prime) (hd : q ∣ m) (fs : List ℕ)
    (hm : m = fs.prod := by norm_num) (hfs : ∀ a ∈ fs, 0 < a ∧ a ≤ B := by decide) : q ≤ B := by
  subst hm
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hfs a ha).1 hqa).trans (hfs a ha).2

/-- The integers `52629641927627, …, 52629641927642` have largest prime factor `7254629`, and
`7254629 ^ 2 = 52629641927641` is one of them. -/
lemma OMA.R382c.witness : Erdos382.LargestPrimeRepeated 52629641927627 52629641927642 := by
  have hP : (∏ m ∈ Finset.Icc 52629641927627 52629641927642, m) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by
      have := (Finset.mem_Icc.1 hm).1
      omega
  have hmem : (52629641927641 : ℕ) ∈ Finset.Icc 52629641927627 52629641927642 :=
    Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  have hsq : 7254629 ^ 2 ∣ ∏ m ∈ Finset.Icc 52629641927627 52629641927642, m :=
    (show 7254629 ^ 2 ∣ 52629641927641 by norm_num).trans (Finset.dvd_prod_of_mem _ hmem)
  have hp : Nat.Prime 7254629 := by norm_num
  have h1 : 7254629 ∣ ∏ m ∈ Finset.Icc 52629641927627 52629641927642, m :=
    (dvd_pow_self 7254629 two_ne_zero).trans hsq
  have hlt : 1 < ∏ m ∈ Finset.Icc 52629641927627 52629641927642, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) h1)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc 52629641927627 52629641927642, m) = 7254629 := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hp h1
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlt
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1 Nat.maxPrimeFac_dvd
    have hb := Finset.mem_Icc.1 hm
    obtain ⟨hlo, hhi⟩ := hb
    interval_cases m
    exacts [f hq hqm [29951, 4591, 382747], f hq hqm [9948, 17573, 301057],
      f hq hqm [13, 997609, 4058137], f hq hqm [9190, 1609, 3559253],
      f hq hqm [145053, 439, 826493], f hq hqm [82544, 11777, 54139],
      f hq hqm [41, 234361, 5477233], f hq hqm [283746, 1699, 109171],
      f hq hqm [695, 110161, 687413], f hq hqm [9164, 6569, 874271],
      f hq hqm [1887, 65357, 426743], f hq hqm [118, 99371, 4488371],
      f hq hqm [6041, 29881, 291559], f hq hqm [104760, 27977, 17957], f hq hqm [7254629, 7254629],
      f hq hqm [26, 898409, 2253113]]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hmax]
  exact hsq

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk
  exact ⟨52629641927627, 52629641927642, OMA.R382c.witness, by omega⟩
