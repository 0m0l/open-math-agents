import OMAReductions.R_oeis_a375345_R2_H2_R1

-- Step oeis-a375345.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a375345.R2.H2.R1
-- Credit: @survexman

private theorem gcd_one_above (t m p c : ℕ) (hm : t.minFac = m) (_ht1 : 1 < t) (htOdd : Odd t)
    (hp : p.Prime) (hpt : p ∣ t) (hpc : p ∣ c) (hlo : t - m < 2 * c) (hhi : 2 * c < t) :
    False := by
  have hmp : m ≤ p := by rw [← hm]; exact Nat.minFac_le_of_dvd hp.two_le hpt
  obtain ⟨v, hv⟩ := hpt
  obtain ⟨w, hw⟩ := hpc
  have hvOdd : Odd v := by
    rw [hv] at htOdd; exact (Nat.odd_mul.mp htOdd).2
  obtain ⟨a, ha⟩ := hvOdd
  have hp0 : 0 < p := hp.pos
  -- t = p*(2a+1), c = p*w
  have h1 : p * (2 * a) < p * (2 * w) := by
    have : t - m = p * (2 * a) + p - m := by rw [hv, ha]; ring_nf
    have e1 : p * (2 * a) ≤ t - m := by
      rw [this]; omega
    have e2 : 2 * c = p * (2 * w) := by rw [hw]; ring
    omega
  have h2 : 2 * a < 2 * w := Nat.lt_of_mul_lt_mul_left h1
  have h3 : p * (2 * a + 2) ≤ p * (2 * w) := Nat.mul_le_mul_left p (by omega)
  have e3 : 2 * c = p * (2 * w) := by rw [hw]; ring
  have e4 : t + p = p * (2 * a + 2) := by rw [hv, ha]; ring
  omega

theorem OMA.solution : OMA.R_oeis_a375345_R2_H2_R1.H1 := by
  intro t r htOdd ht1 htComp h2r hmin
  dsimp only
  set m := t.minFac with hm
  have hmPrime : m.Prime := Nat.minFac_prime (by omega)
  have hmt : m ∣ t := Nat.minFac_dvd t
  obtain ⟨u, hu⟩ := hmt
  have hmOdd : Odd m := by
    have := htOdd; rw [hu] at this; exact (Nat.odd_mul.mp this).1
  have huOdd : Odd u := by
    have := htOdd; rw [hu] at this; exact (Nat.odd_mul.mp this).2
  have hm2 : 2 ≤ m := hmPrime.two_le
  have hu1 : 1 < u := by
    rcases Nat.lt_or_ge 1 u with h | h
    · exact h
    · exfalso
      interval_cases u
      · omega
      · apply htComp; rw [hu, Nat.mul_one]; exact hmPrime
  obtain ⟨b, hb⟩ := huOdd
  obtain ⟨c0, hc0⟩ := hmOdd
  set s := (t - m) / 2 with hs
  have htmb : t = 2 * (m * b) + m := by rw [hu, hb]; ring
  have hs' : s = m * b := by rw [hs]; omega
  have hb1 : 1 ≤ b := by omega
  have hmb : m ≤ m * b := by simpa using Nat.mul_le_mul_left m hb1
  have htsm : t = 2 * s + m := by rw [hs']; exact htmb
  have hsr : s ≤ r := by omega
  have hrt : r < t := by omega
  -- unit phase
  set k := r - s with hk
  have hunit : ∀ j, j ≤ k →
      (List.range j).foldl (fun z i => z + Nat.gcd z (r - i)) (t - r) = t - r + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      change t - r + j + Nat.gcd (t - r + j) (r - j) = t - r + (j + 1)
      have hg : Nat.gcd (t - r + j) (r - j) = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hsum : (t - r + j) + (r - j) = t := by omega
        have hpt : p ∣ t := by
          rw [← hsum]
          exact Nat.dvd_add (hpd.trans (Nat.gcd_dvd_left _ _))
            (hpd.trans (Nat.gcd_dvd_right _ _))
        exact gcd_one_above t m p (r - j) rfl ht1 htOdd hp hpt
          (hpd.trans (Nat.gcd_dvd_right _ _)) (by omega) (by omega)
      rw [hg]
      omega
  have hsplit : r = (k + 1) + (s - 1) := by omega
  have hjump : Nat.gcd (t - s) s = m := by
    have : t - s = s + m := by omega
    rw [this, Nat.gcd_comm, Nat.gcd_self_add_right, hs']
    exact Nat.gcd_eq_right (Nat.dvd_mul_right m b)
  have hR : List.range r =
      (List.range k ++ [k]) ++ (List.range (s - 1)).map (fun x => k + 1 + x) := by
    rw [← List.range_succ, ← List.range_add, ← hsplit]
  rw [hR, List.foldl_append, List.foldl_append, hunit k le_rfl, List.foldl_map]
  have e1 : r - k = s := by omega
  have e2 : t - r + k = t - s := by omega
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, hjump]
  have e3 : (t + m) / 2 + m = t - s + m := by omega
  rw [e3]
  congr 1
  funext z i
  congr 2
  omega
