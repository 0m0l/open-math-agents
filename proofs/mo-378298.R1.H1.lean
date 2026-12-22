import OMAReductions.R_mo_378298_R1

-- Step mo-378298.R1.H1: hypothesis H1 of reduction mo-378298.R1
-- Credit: @shanyao114

private def P : ℕ :=
  198962376391690981640415251545285153602734402721821058212203976095413910572270

private def primes193 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193]

private lemma P_eq_prod : P = primes193.prod := by decide +kernel

private lemma primes193_bounds : ∀ x ∈ primes193, 0 < x ∧ x ≤ 193 := by decide +kernel

private lemma coprime_list_prod {m : ℕ} (hm : m.Prime) :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x < m) → m.Coprime l.prod
  | [], _ => Nat.coprime_one_right m
  | x :: xs, h =>
    have ⟨h1, h2⟩ := h x (by simp)
    (hm.coprime_iff_not_dvd.mpr fun hd => Nat.not_lt.mpr (Nat.le_of_dvd h1 hd) h2).mul_right
      (coprime_list_prod hm xs fun y hy => h y (by simp [hy]))

private lemma gcd_P_of_prime {m : ℕ} (hm : m.Prime) (h : 193 < m) : Nat.gcd m P = 1 := by
  rw [P_eq_prod]
  exact coprime_list_prod hm primes193 fun x hx =>
    have ⟨h1, h2⟩ := primes193_bounds x hx
    ⟨h1, by omega⟩

private lemma dvd_P_coprime :
    ∀ r : Fin 194, 1 < r.1 → Nat.gcd r.1 30030 = 1 → P % r.1 = 0 := by
  decide +kernel

private lemma prime_dvd_P {r : ℕ} (hr : r.Prime) (hlt : r < 194) : r ∣ P := by
  by_cases hc : Nat.gcd r 30030 = 1
  · exact Nat.dvd_of_mod_eq_zero (dvd_P_coprime ⟨r, hlt⟩ hr.one_lt hc)
  · have hd : r ∣ 30030 := by_contra fun hnd => hc (hr.coprime_iff_not_dvd.mpr hnd)
    exact dvd_trans hd (Nat.dvd_of_mod_eq_zero (by decide +kernel : P % 30030 = 0))

private lemma prime_of_gcd_P {m : ℕ} (h1 : 193 < m) (h2 : m < 194 * 194)
    (hg : Nat.gcd m P = 1) : m.Prime := by
  by_contra hnp
  have hr : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 194 := by
    by_contra hge
    have h194 : 194 ≤ m.minFac := Nat.le_of_not_lt hge
    have : 194 * 194 ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h194 h194
    omega
  have hd : m.minFac ∣ Nat.gcd m P := Nat.dvd_gcd (Nat.minFac_dvd m) (prime_dvd_P hr hlt)
  rw [hg] at hd
  exact hr.not_dvd_one hd

private def findStep (p step d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.beq (Nat.gcd (Nat.add p d) P) 1 && Nat.beq (Nat.gcd (Nat.add p (Nat.mul 2 d)) P) 1
    then true
    else findStep p step (Nat.add d step) fuel

private lemma findStep_spec (p step d : ℕ) :
    ∀ fuel, findStep p step d fuel = true →
      ∃ t < fuel, Nat.gcd (p + (d + step * t)) P = 1 ∧ Nat.gcd (p + 2 * (d + step * t)) P = 1
  | 0, h => by cases h
  | fuel + 1, h => by
    unfold findStep at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      refine ⟨0, Nat.zero_lt_succ fuel, ?_, ?_⟩
      · rw [Nat.mul_zero, Nat.add_zero]; exact hc.1
      · rw [Nat.mul_zero, Nat.add_zero]; exact hc.2
    · obtain ⟨t, ht, h1, h2⟩ := findStep_spec p step (Nat.add d step) fuel h
      have h1' : Nat.gcd (p + (d + step + step * t)) P = 1 := h1
      have h2' : Nat.gcd (p + 2 * (d + step + step * t)) P = 1 := h2
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
      · convert h1' using 2; ring
      · convert h2' using 2; ring

private def checkSmall (p : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => findStep p 1 (Nat.sub 194 p) 70 && checkSmall (Nat.add p 2) n

private lemma checkSmall_spec (a : ℕ) :
    ∀ n, checkSmall a n = true → ∀ i < n, findStep (a + 2 * i) 1 (194 - (a + 2 * i)) 70 = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkSmall, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      have hj := checkSmall_spec (a + 2) n h.2 j (Nat.lt_of_succ_lt_succ hi)
      have heq : a + 2 + 2 * j = a + 2 * (j + 1) := by omega
      rwa [heq] at hj

private def checkPair (p : ℕ) : Bool :=
  if Nat.beq (Nat.gcd p P) 1 then findStep p 6 6 95 else true

private def check6 (p : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkPair p && checkPair (Nat.add p 2) && check6 (Nat.add p 6) n

private lemma check6_spec (a : ℕ) :
    ∀ n, check6 a n = true →
      ∀ i < n, checkPair (a + 6 * i) = true ∧ checkPair (a + 6 * i + 2) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [check6, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      have hj := check6_spec (a + 6) n h.2 j (Nat.lt_of_succ_lt_succ hi)
      have heq : a + 6 + 6 * j = a + 6 * (j + 1) := by omega
      rwa [heq] at hj

private lemma check6_append (a m n : ℕ) (h1 : check6 a m = true)
    (h2 : check6 (a + 6 * m) n = true) : check6 a (m + n) = true := by
  induction m generalizing a with
  | zero => simpa using h2
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [check6, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (a + 6) h1.2 ?_⟩
    rw [show a + 6 + 6 * m = a + 6 * (m + 1) by omega]
    exact h2

private lemma hSmall : checkSmall 3 96 = true := by decide +kernel
private lemma hc1 : check6 197 1000 = true := by decide +kernel
private lemma hc2 : check6 6197 1000 = true := by decide +kernel
private lemma hc3 : check6 12197 1000 = true := by decide +kernel
private lemma hc4 : check6 18197 1000 = true := by decide +kernel
private lemma hc5 : check6 24197 1000 = true := by decide +kernel
private lemma hc6 : check6 30197 968 = true := by decide +kernel

private lemma hcAll : check6 197 5968 = true :=
  check6_append 197 5000 968
    (check6_append 197 4000 1000
      (check6_append 197 3000 1000
        (check6_append 197 2000 1000
          (check6_append 197 1000 1000 hc1 hc2) hc3) hc4) hc5) hc6

theorem OMA.solution : OMA.R_mo_378298_R1.H1 := by
  intro p hp hp2 hle
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  have hp2le : 2 ≤ p := hp.two_le
  by_cases hsmall : p ≤ 193
  · have hf := checkSmall_spec 3 96 hSmall ((p - 3) / 2) (by omega)
    rw [show 3 + 2 * ((p - 3) / 2) = p by omega] at hf
    obtain ⟨t, ht, h1, h2⟩ := findStep_spec p 1 (194 - p) 70 hf
    refine ⟨p + 2 * (194 - p + 1 * t), ?_, by omega, ?_⟩
    · exact prime_of_gcd_P (by omega) (by omega) h2
    · rw [show (p + (p + 2 * (194 - p + 1 * t))) / 2 = p + (194 - p + 1 * t) by omega]
      exact prime_of_gcd_P (by omega) (by omega) h1
  · have hmod3 : p % 3 ≠ 0 := fun h3 => by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
    have hmod6 : p % 6 = 5 ∨ p % 6 = 1 := by
      have h2 : (p % 6) % 2 = 1 := by rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
      have h3 : (p % 6) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
      omega
    have hcp : checkPair p = true := by
      have hi := check6_spec 197 5968 hcAll ((p - 197) / 6) (by omega)
      rcases hmod6 with hm | hm
      · rw [show 197 + 6 * ((p - 197) / 6) = p by omega] at hi
        exact hi.1
      · rw [show 197 + 6 * ((p - 197) / 6) + 2 = p by omega] at hi
        exact hi.2
    have hgp : Nat.gcd p P = 1 := gcd_P_of_prime hp (by omega)
    rw [checkPair, hgp] at hcp
    simp only [Nat.beq_refl, ↓reduceIte] at hcp
    obtain ⟨t, ht, h1, h2⟩ := findStep_spec p 6 6 95 hcp
    refine ⟨p + 2 * (6 + 6 * t), ?_, by omega, ?_⟩
    · exact prime_of_gcd_P (by omega) (by omega) h2
    · rw [show (p + (p + 2 * (6 + 6 * t))) / 2 = p + (6 + 6 * t) by omega]
      exact prime_of_gcd_P (by omega) (by omega) h1
