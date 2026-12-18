import OMAStatements.S_mo_232399

-- Problem: mo-232399 (statement written in this run, statements/mo-232399.lean)
-- Credit: @julianibarz

open OMA.S_mo_232399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232399.main) := by
  classical
  rintro ⟨M, hM⟩
  let k := 2 * M + 1
  let D := (k + 3).factorial
  let L := D * k
  let A := max L (k + 3)
  have hD : 0 < D := Nat.factorial_pos _
  let q (i : ℕ) := Nat.nth Nat.Prime (A + i + 1)
  have hqprime (i : ℕ) : (q i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hqbig (i : ℕ) : A < q i := by
    have hle : A + i + 1 ≤ q i :=
      Nat.le_nth (fun h => (Nat.infinite_setOfPred_prime h).elim)
    omega
  have hqmono : StrictMono q := by
    intro i j hij
    apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
    omega
  obtain ⟨y, hy, hyq, hyM⟩ := hM (q L)
  let P := (Finset.range (y + 1)).filter Nat.Prime
  have hP (p : ℕ) : p ∈ P ↔ p.Prime ∧ p ≤ y := by
    simp only [P, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  have hqP (i : ℕ) (hi : i ≤ L) : q i ∈ P :=
    (hP _).mpr ⟨hqprime i, (hqmono.monotone hi).trans hyq⟩
  have h3P : 3 ∈ P := by
    have h3 : 3 ≤ A := le_trans (Nat.le_add_left 3 k) (le_max_right _ _)
    exact (hP 3).mpr ⟨Nat.prime_three, h3.trans ((hqbig L).le.trans hyq)⟩
  have hLQ : L ≤ primeProduct y := by
    have hpos : 0 < primeProduct y := by
      unfold primeProduct
      exact Finset.prod_pos fun p hp => ((hP p).mp hp).1.pos
    have hydvd : y ∣ primeProduct y := Finset.dvd_prod_of_mem id ((hP y).mpr ⟨hy, le_rfl⟩)
    exact (le_max_left _ _).trans ((hqbig L).le.trans (hyq.trans (Nat.le_of_dvd hpos hydvd)))

  -- Give each unwanted offset a distinct prime larger than the whole interval.
  let S := (Finset.Icc 1 k).image (fun j => D * j)
  let assigned (p : ℕ) := ∃ i ∈ Finset.Icc 1 L, i ∉ S ∧ q i = p
  let residue (p : ℕ) := if h : assigned p then p - h.choose else if p ≤ k + 3 then 1 else 0
  have hnonzero (p : ℕ) (hp : p ∈ P) : id p ≠ 0 := ((hP p).mp hp).1.ne_zero
  have hpair : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp p' hp' hne
    exact (Nat.coprime_primes ((hP p).mp hp).1 ((hP p').mp hp').1).mpr hne
  let crt := Nat.chineseRemainderOfFinset residue id P hnonzero hpair
  let n : ℕ := crt
  have hn : n < primeProduct y := Nat.chineseRemainderOfFinset_lt_prod residue id hnonzero hpair
  have hres (p : ℕ) (hp : p ∈ P) : n ≡ residue p [MOD p] := crt.prop p hp
  have hkill (i : ℕ) (hi : i ∈ Finset.Icc 1 L) (hbad : i ∉ S) : q i ∣ n + i := by
    have hle := (Finset.mem_Icc.mp hi).2
    have hassigned : assigned (q i) := ⟨i, hi, hbad, rfl⟩
    have hindex : hassigned.choose = i := hqmono.injective hassigned.choose_spec.2.2
    have hr : residue (q i) = q i - i := by
      simp only [residue, dif_pos hassigned, hindex]
    have hlt := (hle.trans (le_max_left L (k + 3))).trans_lt (hqbig i)
    have heq := (hres (q i) (hqP i hle)).add_right i
    rw [hr, Nat.sub_add_cancel hlt.le] at heq
    exact Nat.modEq_zero_iff_dvd.mp (heq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

  -- Small primes see every protected offset as zero and the shift as one.
  have hsmall (p : ℕ) (hp : p ∈ P) (hpsmall : p ≤ k + 3) (j : ℕ) :
      (n + D * j) % p = 1 := by
    have hpprime := ((hP p).mp hp).1
    have hna : ¬ assigned p := by
      rintro ⟨i, _, _, hi⟩
      exact (not_lt_of_ge (hpsmall.trans (le_max_right L (k + 3)))) (hi ▸ hqbig i)
    have hr : residue p = 1 := by simp [residue, hna, hpsmall]
    have hd : p ∣ D * j := dvd_mul_of_dvd_left (Nat.dvd_factorial hpprime.pos hpsmall) j
    have heq := (hres p hp).add (Nat.modEq_zero_iff_dvd.mpr hd)
    rw [hr, add_zero] at heq
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hpprime.one_lt] using heq
  have hgood (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : chi y (n + D * j) = 1 := by
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
    have hs : D * j ∈ S := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have hnD : Nat.Coprime (n + D * j) (primeProduct y) := by
      unfold primeProduct
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      have hpprime := ((hP p).mp hp).1
      apply Nat.Coprime.symm
      apply hpprime.coprime_iff_not_dvd.mpr
      intro hdvd
      by_cases hpsmall : p ≤ k + 3
      · have hmod := hsmall p hp hpsmall j
        rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod
        omega
      · by_cases hassigned : assigned p
        · obtain ⟨i, hi, hbad, hqi⟩ := hassigned
          have hdi : p ∣ n + i := by simpa only [hqi] using hkill i hi hbad
          have heq := Nat.ModEq.add_left_cancel' n
            ((Nat.modEq_zero_iff_dvd.mpr hdvd).trans (Nat.modEq_zero_iff_dvd.mpr hdi).symm)
          have hpL : L < p := hqi ▸ (le_max_left L (k + 3)).trans_lt (hqbig i)
          have hjlt := (Nat.mul_le_mul_left D hjle).trans_lt hpL
          have hilt := (Finset.mem_Icc.mp hi).2.trans_lt hpL
          have hei : D * j = i := by
            simpa only [Nat.ModEq, Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hilt] using heq
          exact hbad (hei ▸ hs)
        · have hr : residue p = 0 := by simp [residue, hassigned, hpsmall]
          have heq := (hres p hp).add_right (D * j)
          rw [hr, zero_add] at heq
          have hd : p ∣ D * j := Nat.modEq_zero_iff_dvd.mp
            (heq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
          rcases hpprime.dvd_mul.mp hd with hdD | hdj
          · exact hpsmall (hpprime.dvd_factorial.mp hdD)
          · have := Nat.le_of_dvd (by omega : 0 < j) hdj
            omega
    exact if_pos hnD |>.trans (if_pos (hsmall 3 h3P (by omega) j))

  let good := (Finset.Icc 1 k).image (fun j => n + D * j)
  have hgoodsub : good ⊆ Finset.Ioc n (n + L) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Ioc.mpr ⟨by have := Nat.mul_pos hD (by omega : 0 < j); omega,
      Nat.add_le_add_left (Nat.mul_le_mul_left D hjle) n⟩
  have hsum : (∑ x ∈ Finset.Ioc n (n + L), chi y x) = (k : ℤ) := by
    calc
      _ = ∑ x ∈ good, chi y x := by
        symm
        apply Finset.sum_subset hgoodsub
        intro x hx hxgood
        obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ioc.mp hx
        let i := x - n
        have hni : n + i = x := by dsimp [i]; omega
        have hi : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr (by dsimp [i]; omega)
        have hibad : i ∉ S := by
          intro his
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp his
          exact hxgood (Finset.mem_image.mpr ⟨j, hj, by rw [heq, hni]⟩)
        have hdiv : q i ∣ x := hni ▸ hkill i hi hibad
        have hcop : ¬ Nat.Coprime x (primeProduct y) := by
          intro hc
          have hp := hqP i (Finset.mem_Icc.mp hi).2
          have hpx := (Nat.coprime_prod_right_iff.mp hc) (q i) hp
          exact ((hqprime i).coprime_iff_not_dvd.mp hpx.symm) hdiv
        exact if_neg hcop
      _ = ∑ _ ∈ good, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact hgood j hj
      _ = (k : ℤ) := by
        have hinj : Function.Injective (fun j => n + D * j) := by
          intro i j h
          exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
        simp [good, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  have hsplit : Finset.Icc 1 (n + L) = Finset.Icc 1 n ∪ Finset.Ioc n (n + L) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisjoint : Disjoint (Finset.Icc 1 n) (Finset.Ioc n (n + L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (not_lt_of_ge (Finset.mem_Icc.mp hx).2) (Finset.mem_Ioc.mp hx').1
  have hdiff : characterSum y (n + L) = characterSum y n + (k : ℤ) := by
    unfold characterSum
    rw [hsplit, Finset.sum_union hdisjoint, hsum]
  have hbound (x : ℕ) (hx : x ≤ 3 * primeProduct y) : (characterSum y x).natAbs < M := by
    have hsup : (characterSum y x).natAbs ≤ maxAbsSum y :=
      Finset.le_sup (s := Finset.range (3 * primeProduct y + 1))
        (f := fun t => (characterSum y t).natAbs) (Finset.mem_range.mpr (by omega))
    exact hsup.trans_lt hyM
  have hleft : (characterSum y n).natAbs < M := hbound n (by omega)
  have hright : (characterSum y (n + L)).natAbs < M := hbound (n + L) (by omega)
  have hlo : -characterSum y n ≤ (characterSum y n).natAbs := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -characterSum y n))
  have hhi : characterSum y (n + L) ≤ (characterSum y (n + L)).natAbs := Int.le_natAbs
  have hk : (k : ℤ) = 2 * (M : ℤ) + 1 := by simp [k]
  omega
