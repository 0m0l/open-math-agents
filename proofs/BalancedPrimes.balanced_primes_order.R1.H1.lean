import OMAReductions.R_BalancedPrimes_balanced_primes_order_R1

namespace A5Bal

lemma big_factor (N p c : ℕ) (hp : p.Prime) (hpN : p ≤ N) (hdiv : p ∣ c * N.factorial + 1) :
    False := by
  have h1 : p ∣ N.factorial := Nat.dvd_factorial hp.pos hpN
  have h2 : p ∣ c * N.factorial := Dvd.dvd.mul_left h1 c
  have h3 := (Nat.dvd_add_right h2).mp hdiv
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

end A5Bal

open A5Bal in
theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_order_R1.H1 := by
  intro s
  obtain ⟨D, hD⟩ : ∃ D, D = s + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = D.factorial := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = s * d + D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = N.factorial ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = N.factorial ^ 2 * A := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact Nat.factorial_pos D
  have hNf : 0 < N.factorial := Nat.factorial_pos N
  have hA2 : 2 ≤ A := by omega
  have hr2 : 2 ≤ r := by
    rw [hr]
    have : 1 ≤ N.factorial ^ 2 := Nat.one_le_pow _ _ hNf
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = (Finset.range (s * d + 1)).filter (fun h => ¬ d ∣ h) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun h => Nat.minFac (r / h + 1) := ⟨_, rfl⟩
  have facts : ∀ h ∈ F, (Q h).Prime ∧ N < Q h ∧ Q h ∣ r + h ∧ Q h ≤ r := by
    intro h hmem
    rw [hF, Finset.mem_filter, Finset.mem_range] at hmem
    obtain ⟨hlt, hnd⟩ := hmem
    have h1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with e | hp
      · exact absurd (e ▸ dvd_zero d) hnd
      · exact hp
    have hhN : h ≤ N := by omega
    obtain ⟨g, hg⟩ := Nat.dvd_factorial h1 hhN
    have hrh : r = h * (g * N.factorial * A) := by
      calc r = N.factorial * N.factorial * A := by rw [hr]; ring
        _ = (h * g) * N.factorial * A := by rw [← hg]
        _ = h * (g * N.factorial * A) := by ring
    have hdiv : r / h = g * N.factorial * A := by rw [hrh, Nat.mul_div_cancel_left _ h1]
    have hg0 : 0 < g := by
      rcases Nat.eq_zero_or_pos g with e | hp
      · rw [e, mul_zero] at hg; omega
      · exact hp
    have hu2 : 2 ≤ r / h + 1 := by
      rw [hdiv]
      have : 1 ≤ g * N.factorial * A := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hQh : Q h = Nat.minFac (r / h + 1) := by rw [hQ]
    have hprime : (Q h).Prime := by rw [hQh]; exact Nat.minFac_prime (by omega)
    refine ⟨hprime, ?_, ?_, ?_⟩
    · by_contra hle
      push_neg at hle
      apply big_factor N (Q h) (g * A) hprime hle
      rw [hQh]
      have e : g * A * N.factorial + 1 = r / h + 1 := by rw [hdiv]; ring
      rw [e]
      exact Nat.minFac_dvd _
    · rw [hQh]
      exact (Nat.minFac_dvd _).trans (Dvd.intro h (by rw [hdiv, hrh]; ring))
    · rcases Nat.eq_or_lt_of_le h1 with e | h2
      · have hx : r + 1 = (N.factorial ^ 2 + 1) ^ 2 := by rw [hr, hA]; ring
        have hx2 : 2 ≤ N.factorial ^ 2 + 1 := by
          have : 1 ≤ N.factorial ^ 2 := Nat.one_le_pow _ _ hNf
          omega
        calc Q h = Nat.minFac (r + 1) := by rw [hQh, ← e, Nat.div_one]
          _ ≤ N.factorial ^ 2 + 1 :=
              Nat.minFac_le_of_dvd hx2 ⟨N.factorial ^ 2 + 1, by rw [hx]; ring⟩
          _ ≤ r := by
              rw [hr, hA]
              have : 1 ≤ N.factorial ^ 2 := Nat.one_le_pow _ _ hNf
              nlinarith
      · calc Q h ≤ r / h + 1 := by rw [hQh]; exact Nat.minFac_le (by omega)
          _ ≤ r := by
              have : r / h ≤ r / 2 := Nat.div_le_div_left h2 (by norm_num)
              omega
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ h ∈ F, Q h := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact Finset.prod_pos (fun h hmem => (facts h hmem).1.pos)
  refine ⟨d, M, r, hd0, hM0, ?_, ?_⟩
  · intro h hh hnd
    have hmem : h ∈ F := by
      rw [hF, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hnd⟩
    obtain ⟨hp, -, hdvd, hle⟩ := facts h hmem
    exact ⟨Q h, hp, hM ▸ Finset.dvd_prod_of_mem Q hmem, hdvd, hle⟩
  · intro q hq
    by_cases hqM : q ∣ M
    · rw [hM] at hqM
      obtain ⟨h, hmem, hqh⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqM
      obtain ⟨hQp, hQN, hQd, -⟩ := facts h hmem
      have hqeq : q = Q h := (Nat.prime_dvd_prime_iff_eq hq hQp).mp hqh
      have hmem' := hmem
      rw [hF, Finset.mem_filter, Finset.mem_range] at hmem'
      obtain ⟨hlt, hnd⟩ := hmem'
      refine ⟨0, fun j hj hdvd => ?_⟩
      rw [mul_zero, zero_add] at hdvd
      rw [← hqeq] at hQd hQN
      have hjd : j * d ≤ s * d := Nat.mul_le_mul_right d hj
      have hne : j * d ≠ h := fun e => hnd (e ▸ dvd_mul_left d j)
      rcases lt_or_gt_of_ne hne with hlt' | hgt
      · have h3 : q ∣ (r + h) - (r + j * d) := Nat.dvd_sub hQd hdvd
        have e : (r + h) - (r + j * d) = h - j * d := by omega
        rw [e] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      · have h3 : q ∣ (r + j * d) - (r + h) := Nat.dvd_sub hdvd hQd
        have e : (r + j * d) - (r + h) = j * d - h := by omega
        rw [e] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
    · by_cases hqD : q ≤ D
      · refine ⟨1, fun j hj hdvd => hqM ?_⟩
        have h1 : q ∣ d := by rw [hd]; exact Nat.dvd_factorial hq.pos hqD
        have h2 : q ∣ r := by
          have : q ∣ N.factorial := Nat.dvd_factorial hq.pos (by omega)
          rw [hr]
          exact Dvd.dvd.mul_right (Dvd.dvd.pow this (by norm_num)) A
        have h3 : q ∣ r + j * d := dvd_add h2 (Dvd.dvd.mul_left h1 j)
        have e : M * 1 + r + j * d = M + (r + j * d) := by ring
        rw [e] at hdvd
        exact (Nat.dvd_add_left h3).mp hdvd
      · push_neg at hqD
        have := Fact.mk hq
        have hMq : (M : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hqM
        obtain ⟨bad, hbad⟩ : ∃ bad : Finset ℕ, bad = (Finset.range (s + 1)).image
            (fun j : ℕ => ((-((r : ZMod q) + (j : ZMod q) * (d : ZMod q))) * (M : ZMod q)⁻¹).val) :=
          ⟨_, rfl⟩
        have hcard : bad.card < (Finset.range q).card := by
          rw [Finset.card_range]
          calc bad.card ≤ (Finset.range (s + 1)).card := by rw [hbad]; exact Finset.card_image_le
            _ = s + 1 := Finset.card_range _
            _ < q := by omega
        obtain ⟨t, ht, htb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        refine ⟨t, fun j hj hdvd => htb ?_⟩
        rw [hbad, Finset.mem_image]
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        have h0 : ((M * t + r + j * d : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        push_cast at h0
        have key : (t : ZMod q) = (-((r : ZMod q) + (j : ZMod q) * (d : ZMod q))) * (M : ZMod q)⁻¹ := by
          field_simp
          linear_combination h0
        rw [← key, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
