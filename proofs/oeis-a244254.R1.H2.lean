import OMAReductions.R_oeis_a244254_R1

-- Step oeis-a244254.R1.H2: hypothesis H2 of reduction oeis-a244254.R1

theorem OMA.solution : OMA.R_oeis_a244254_R1.H2 := by
  classical
  intro m hm
  set N := (m + 1).factorial with hN
  have hNpos : 0 < N := Nat.factorial_pos _
  set d := N * (2 * N + 1) with hd
  have hdpos : 0 < d := by positivity
  -- the primes
  let pr : ℕ → ℕ := fun j => Nat.nth Nat.Prime (m * d + 1 + j)
  have prp : ∀ j, (pr j).Prime := fun j => Nat.prime_nth_prime _
  have prbig : ∀ j, m * d + 1 + j + 2 ≤ pr j := fun j => Nat.add_two_le_nth_prime _
  have prinj : Function.Injective pr := by
    intro a b h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  let J := (Finset.range (m * d + 1)).filter (fun j => ¬ d ∣ j)
  have hs : ∀ j ∈ J, pr j ≠ 0 := fun j _ => (prp j).ne_zero
  have pp : Set.Pairwise (J : Set ℕ) (Function.onFun Nat.Coprime pr) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (prp a) (prp b)).mpr (fun h => hab (prinj h))
  let r0 := Nat.chineseRemainderOfFinset (fun j => pr j - j) pr J hs pp
  set r := r0.val with hr
  have hrmod : ∀ j ∈ J, r ≡ pr j - j [MOD pr j] := r0.property
  set Q := ∏ j ∈ J, pr j with hQ
  have hQpos : 0 < Q := Finset.prod_pos (fun j _ => (prp j).pos)
  have hcover : ∀ j ∈ J, pr j ∣ r + j := by
    intro j hj
    have h1 := (hrmod j hj).add_right j
    have hlt : j < pr j := by have := prbig j; omega
    rw [Nat.sub_add_cancel hlt.le] at h1
    exact (Nat.modEq_zero_iff_dvd).mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨d, 2 * N, Q, r, hdpos, ?_, hQpos, rfl, ?_, ?_⟩
  · rw [show 2 * N * (2 * N + 1) = 2 * d by rw [hd]; ring]
    omega
  · intro p hp
    by_cases hpQ : p ∣ Q
    · obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpQ
      have hpe : p = pr j := (Nat.prime_dvd_prime_iff_eq hp (prp j)).mp hpj
      have hjm := Finset.mem_filter.mp hj
      have hjle : j ≤ m * d := by have := Finset.mem_range.mp hjm.1; omega
      refine ⟨0, fun i hi hdiv => ?_⟩
      rw [mul_zero, zero_add] at hdiv
      have h1 : r + i * d ≡ r + j [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hdiv).trans
          (Nat.modEq_zero_iff_dvd.mpr (hpe ▸ hcover j hj)).symm
      have h2 := Nat.ModEq.add_left_cancel' r h1
      have hpb := prbig j
      have hid : i * d ≤ m * d := Nat.mul_le_mul_right d hi
      have h3 := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
      exact hjm.2 ⟨i, by rw [h3.symm, mul_comm]⟩
    · by_cases hpd : p ∣ d
      · by_cases hpr : p ∣ r
        · refine ⟨1, fun i _ hdiv => hpQ ?_⟩
          rw [mul_one, add_assoc] at hdiv
          exact (Nat.dvd_add_left (dvd_add hpr (dvd_mul_of_dvd_right hpd i))).mp hdiv
        · refine ⟨0, fun i _ hdiv => hpr ?_⟩
          rw [mul_zero, zero_add] at hdiv
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).mp hdiv
      · have hpbig : m + 1 < p := by
          by_contra hle
          exact hpd (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega)) _)
        by_contra hall
        push Not at hall
        choose f hf using hall
        obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (m + 2))
            (t := Finset.range (m + 1)) (by simp) (f := f)
            (fun t _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := (hf t).1; omega)))
        have e1 := (hf t1).2
        have e2 := (hf t2).2
        rw [heq] at e1
        have h1 : Q * t1 + r + f t2 * d ≡ Q * t2 + r + f t2 * d [MOD p] :=
          (Nat.modEq_zero_iff_dvd.mpr e1).trans (Nat.modEq_zero_iff_dvd.mpr e2).symm
        have h2 : Q * t1 ≡ Q * t2 [MOD p] :=
          Nat.ModEq.add_right_cancel' r (Nat.ModEq.add_right_cancel' _ h1)
        have hcop : Nat.gcd p Q = 1 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpQ).symm)
        have h3 := Nat.ModEq.cancel_left_of_coprime hcop h2
        have := Nat.ModEq.eq_of_lt_of_lt h3 (by have := Finset.mem_range.mp ht1; omega)
          (by have := Finset.mem_range.mp ht2; omega)
        exact hne this
  · intro j hj hdj
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdj⟩
    exact ⟨pr j, prp j, Finset.dvd_prod_of_mem _ hjJ, hcover j hjJ⟩
