import OMAReductions.R_oeis_a131939_R1

-- Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1
-- Credit: @shanyao114

open OMA.S_oeis_a131939

private def countPF (acc : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, d, n =>
    if n = 1 then acc
    else if n < d * d then acc + 1
    else if n % d = 0 then countPF (acc + 1) fuel d (n / d)
    else countPF acc fuel (d + 1) n

private lemma countPF_sound : ∀ {fuel acc d n k : ℕ}, 2 ≤ d → 0 < n →
    (1 < n → d ≤ n.minFac) → k ≠ 0 → countPF acc fuel d n = k →
    acc + (Nat.primeFactorsList n).length = k
  | 0, _, _, _, _, _, _, _, hk, h => absurd h.symm hk
  | fuel + 1, acc, d, n, k, hd, hn, hm, hk, h => by
    simp only [countPF] at h
    split_ifs at h with h1 h2 h3
    · subst h1; simpa using h
    · have hmin : d ≤ n.minFac := hm (by omega)
      have hp : n.Prime := by
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self hn hnp
        have hmul := Nat.mul_le_mul hmin hmin
        rw [sq] at hsq
        omega
      rw [Nat.primeFactorsList_prime hp]
      simpa using h
    · have hmin : d ≤ n.minFac := hm (by omega)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hdeq : d = n.minFac := le_antisymm hmin (Nat.minFac_le_of_dvd hd hdvd)
      have hdp : d.Prime := hdeq ▸ Nat.minFac_prime (by omega)
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hqm : 1 < n / d → d ≤ (n / d).minFac := fun hq1 => by
        have hqp := Nat.minFac_prime (by omega : n / d ≠ 1)
        have hqd : (n / d).minFac ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hdvd)
        exact hdeq.le.trans (Nat.minFac_le_of_dvd hqp.two_le hqd)
      have ih := countPF_sound hd hqpos hqm hk h
      have hperm := Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : n / d ≠ 0)
      rw [Nat.mul_div_cancel' hdvd] at hperm
      have hlen := hperm.length_eq
      rw [List.length_append, Nat.primeFactorsList_prime hdp] at hlen
      simp at hlen
      omega
    · have hmin : d ≤ n.minFac := hm (by omega)
      have hne : d ≠ n.minFac := fun heq => h3 (Nat.mod_eq_zero_of_dvd (heq ▸ Nat.minFac_dvd n))
      exact countPF_sound (by omega) hn (fun _ => by omega) hk h

private def is3 (m : ℕ) : Bool := countPF 0 170 2 m == 3

private def not3 (m : ℕ) : Bool :=
  let k := countPF 0 170 2 m
  k != 0 && k != 3

private def allNot3 (base : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => not3 (base + len) && allNot3 base len

private def checkGap (n m : ℕ) : Bool :=
  m != 0 && is3 m && is3 (m + n) && allNot3 (m + 1) (n - 1)

private def checkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: ms => checkGap n m && checkAll (n + 1) ms

private def witnesses : List ℕ :=
  [27, 18, 63, 8, 45, 12, 20, 130, 138, 154, 52, 30, 561, 78, 1194, 1930, 4277, 292, 5343, 26353]

private lemma countPF_top {m k : ℕ} (hm : 0 < m) (hk : k ≠ 0) (h : countPF 0 170 2 m = k) :
    (Nat.primeFactorsList m).length = k := by
  have := countPF_sound le_rfl hm (fun h1 => (Nat.minFac_prime (by omega)).two_le) hk h
  simpa using this

private lemma allNot3_sound {base len : ℕ} (hb : 0 < base) (h : allNot3 base len = true) :
    ∀ k < len, ¬ IsThreeAlmostPrime (base + k) := by
  induction len with
  | zero => intro k hk; omega
  | succ len ih =>
    simp only [allNot3, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · have h1 := h.1
      simp only [not3, Bool.and_eq_true, bne_iff_ne] at h1
      have hlen := countPF_top (by omega : 0 < base + k) h1.1 rfl
      unfold IsThreeAlmostPrime
      omega

private lemma checkGap_sound {n m : ℕ} (h : checkGap n m = true) :
    IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧
      ∀ j, m < j → j < m + n → ¬ IsThreeAlmostPrime j := by
  simp only [checkGap, is3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc] at h
  obtain ⟨hm0, hm3, hmn3, hall⟩ := h
  refine ⟨countPF_top (by omega) (by omega) hm3,
    countPF_top (by omega) (by omega) hmn3, ?_⟩
  intro j hjm hjmn
  have hk := allNot3_sound (by omega : 0 < m + 1) hall (j - (m + 1)) (by omega)
  rwa [show m + 1 + (j - (m + 1)) = j by omega] at hk

private lemma checkAll_sound : ∀ {start : ℕ} {ms : List ℕ}, checkAll start ms = true →
    ∀ n, start ≤ n → n < start + ms.length →
      ∃ m, IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧
        ∀ j, m < j → j < m + n → ¬ IsThreeAlmostPrime j
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | start, m :: ms, h, n, h1, h2 => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨m, checkGap_sound h.1⟩
    · exact checkAll_sound h.2 n hlt (by simp at h2 ⊢; omega)

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  have h : checkAll 1 witnesses = true := by decide +kernel
  intro n h1 h20
  exact checkAll_sound h n h1 (by simp [witnesses]; omega)
