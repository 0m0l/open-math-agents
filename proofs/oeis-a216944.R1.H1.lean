import OMAReductions.R_oeis_a216944_R1

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def tinyP : List ℕ := [2, 3, 5, 7, 11, 13]

private lemma tinyP_iff (m : ℕ) (hm : m ≤ 16) : tinyP.contains m = true ↔ m.Prime := by
  have : ∀ x : Fin 17, tinyP.contains x.1 = true ↔ x.1.Prime := by decide
  exact this ⟨m, by omega⟩

private def isPrime16 (m : ℕ) : Bool :=
  if m ≤ 16 then tinyP.contains m else tinyP.all (fun q => m % q != 0)

private lemma isPrime16_iff (m : ℕ) (hm : m ≤ 158) : isPrime16 m = true ↔ m.Prime := by
  unfold isPrime16
  split_ifs with hle
  · exact tinyP_iff m hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : m.minFac ≤ 16 := by nlinarith
      have hmem : m.minFac ∈ tinyP := by
        simpa [List.contains_eq_mem] using (tinyP_iff m.minFac hmin_le).mpr hmin_p
      exact h m.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd m))
    · intro hp q hqm hmod
      have hqle : q ≤ 16 := by
        have : ∀ x ∈ tinyP, x ≤ 16 := by decide
        exact this q hqm
      have hqp : q.Prime := (tinyP_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkPrimIff (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB.contains (start + k) == isPrime16 (start + k)) && checkPrimIff start k

private lemma checkPrimIff_sound (start : ℕ) :
    ∀ k : ℕ, checkPrimIff start k = true → ∀ m : ℕ, start ≤ m → m < start + k → primesLeB.contains m = isPrime16 m
  | 0, _, m, h1, h2 => by omega
  | k + 1, h, m, h1, h2 => by
    simp only [checkPrimIff, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : m = start + k
    · subst heq; exact h.1
    · exact checkPrimIff_sound start k h.2 m h1 (by omega)

private lemma primesLeB_iff (m : ℕ) (hm : m ≤ 158) : primesLeB.contains m = true ↔ m.Prime := by
  rw [← isPrime16_iff m hm]
  suffices h : primesLeB.contains m = isPrime16 m by rw [h]

  if hc0 : m < 50 then exact checkPrimIff_sound 0 50 rfl m (by omega) hc0
  else
  if hc1 : m < 100 then exact checkPrimIff_sound 50 50 rfl m (by omega) hc1
  else
  if hc2 : m < 150 then exact checkPrimIff_sound 100 50 rfl m (by omega) hc2
  else
  exact checkPrimIff_sound 150 9 rfl m (by omega) (by omega)

private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 158 then primesLeB.contains n else primesLeB.all (fun q => n % q != 0)

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 25281) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hle
  · exact primesLeB_iff n hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : n.minFac ≤ 158 := by nlinarith
      have hmem : n.minFac ∈ primesLeB := by
        simpa [List.contains_eq_mem] using (primesLeB_iff n.minFac hmin_le).mpr hmin_p
      exact h n.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
    · intro hp q hqm hmod
      have hqle : q ≤ 158 := by
        have : ∀ x ∈ primesLeB, x ≤ 158 := by decide
        exact this q hqm
      have hqp : q.Prime := (primesLeB_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let ok := if p == 0 then !isPrimeFast start
      else
        let q := start + 3 - 3 * p
        (3 ≤ p) && (p < 25281) && (3 * p ≤ start) && (3 ≤ q) && (q < 25281) && isPrimeFast p && isPrimeFast q
    ok && checkOddWits (start + 2) ps

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → start + 2 * ws.length ≤ 25281 → checkOddWits start ws = true →
      ∀ r : ℕ, r.Prime → r % 2 = 1 → start ≤ r → r < start + 2 * ws.length →
        ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r
  | _, [], _, _, _, r, _, _, h1, h2 => by simp at h2; omega
  | start, p :: ps, hst, hbd, h, r, hr_prime, hr, h1, h2 => by
    simp only [checkOddWits, Bool.and_eq_true] at h
    by_cases heq : r = start
    · subst heq
      have hok := h.1
      by_cases hp0 : p = 0
      · subst hp0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hok
        have hr_t : isPrimeFast r = true := (isPrimeFast_iff r (by simp at hbd; omega)).mpr hr_prime
        rw [hr_t] at hok; cases hok
      · have hp0b : (p == 0) = false := beq_false_of_ne hp0
        simp only [hp0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨⟨hp3, hpb⟩, h3p⟩, hq3⟩, hqb⟩, hpp⟩, hqp⟩
        exact ⟨p, r + 3 - 3 * p, (isPrimeFast_iff p hpb).mp hpp, by omega, (isPrimeFast_iff _ hqb).mp hqp, by omega, by omega⟩
    · exact checkOddWits_sound (start + 2) ps (by omega) (by simp at hbd ⊢; omega) h.2 r hr_prime hr (by omega) (by simp at h2; omega)

private def w0 : List ℕ := [3, 3, 0, 3, 3, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 5, 3, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 3, 3]
private lemma ch0 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11 ≤ r → r < 111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11 w0 (by omega) (by decide) rfl
private def w1 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 0]
private lemma ch1 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 111 ≤ r → r < 211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 111 w1 (by omega) (by decide) rfl
private def w2 : List ℕ := [5, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0]
private lemma ch2 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 211 ≤ r → r < 311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 211 w2 (by omega) (by decide) rfl
private def w3 : List ℕ := [7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5]
private lemma ch3 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 311 ≤ r → r < 411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 311 w3 (by omega) (by decide) rfl
private def w4 : List ℕ := [0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 3]
private lemma ch4 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 411 ≤ r → r < 511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 411 w4 (by omega) (by decide) rfl
private def w5 : List ℕ := [0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0]
private lemma ch5 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 511 ≤ r → r < 611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 511 w5 (by omega) (by decide) rfl
private def w6 : List ℕ := [0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 3, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7]
private lemma ch6 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 611 ≤ r → r < 711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 611 w6 (by omega) (by decide) rfl
private def w7 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 23, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5]
private lemma ch7 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 711 ≤ r → r < 811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 711 w7 (by omega) (by decide) rfl
private def w8 : List ℕ := [19, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0]
private lemma ch8 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 811 ≤ r → r < 911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 811 w8 (by omega) (by decide) rfl
private def w9 : List ℕ := [11, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch9 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 911 ≤ r → r < 1011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 911 w9 (by omega) (by decide) rfl
private def w10 : List ℕ := [0, 11, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 3]
private lemma ch10 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1011 ≤ r → r < 1111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1011 w10 (by omega) (by decide) rfl
private def w11 : List ℕ := [0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0]
private lemma ch11 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1111 ≤ r → r < 1211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1111 w11 (by omega) (by decide) rfl
private def w12 : List ℕ := [0, 5, 0, 11, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0]
private lemma ch12 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1211 ≤ r → r < 1311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1211 w12 (by omega) (by decide) rfl
private def w13 : List ℕ := [0, 0, 0, 0, 5, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13]
private lemma ch13 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1311 ≤ r → r < 1411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1311 w13 (by omega) (by decide) rfl
private def w14 : List ℕ := [0, 0, 0, 0, 0, 0, 41, 0, 7, 3, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 5, 0, 3, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch14 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1411 ≤ r → r < 1511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1411 w14 (by omega) (by decide) rfl
private def w15 : List ℕ := [5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5]
private lemma ch15 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1511 ≤ r → r < 1611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1511 w15 (by omega) (by decide) rfl
private def w16 : List ℕ := [0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 0, 0, 5]
private lemma ch16 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1611 ≤ r → r < 1711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1611 w16 (by omega) (by decide) rfl
private def w17 : List ℕ := [0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 19, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch17 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1711 ≤ r → r < 1811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1711 w17 (by omega) (by decide) rfl
private def w18 : List ℕ := [31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 17, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch18 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1811 ≤ r → r < 1911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1811 w18 (by omega) (by decide) rfl
private def w19 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 13, 0, 0, 3, 0, 7, 3, 0, 3, 0, 0, 0]
private lemma ch19 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 1911 ≤ r → r < 2011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 1911 w19 (by omega) (by decide) rfl
private def w20 : List ℕ := [5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private lemma ch20 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2011 ≤ r → r < 2111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2011 w20 (by omega) (by decide) rfl
private def w21 : List ℕ := [5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 0]
private lemma ch21 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2111 ≤ r → r < 2211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2111 w21 (by omega) (by decide) rfl
private def w22 : List ℕ := [0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 5]
private lemma ch22 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2211 ≤ r → r < 2311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2211 w22 (by omega) (by decide) rfl
private def w23 : List ℕ := [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 3, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch23 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2311 ≤ r → r < 2411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2311 w23 (by omega) (by decide) rfl
private def w24 : List ℕ := [5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0]
private lemma ch24 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2411 ≤ r → r < 2511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2411 w24 (by omega) (by decide) rfl
private def w25 : List ℕ := [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 5, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 7]
private lemma ch25 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2511 ≤ r → r < 2611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2511 w25 (by omega) (by decide) rfl
private def w26 : List ℕ := [0, 0, 0, 23, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0]
private lemma ch26 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2611 ≤ r → r < 2711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2611 w26 (by omega) (by decide) rfl
private def w27 : List ℕ := [5, 3, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 29, 0, 0, 3, 0, 5, 3, 0, 0, 0]
private lemma ch27 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2711 ≤ r → r < 2811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2711 w27 (by omega) (by decide) rfl
private def w28 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3]
private lemma ch28 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2811 ≤ r → r < 2911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2811 w28 (by omega) (by decide) rfl
private def w29 : List ℕ := [0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0]
private lemma ch29 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 2911 ≤ r → r < 3011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 2911 w29 (by omega) (by decide) rfl
private def w30 : List ℕ := [5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 29, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]
private lemma ch30 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3011 ≤ r → r < 3111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3011 w30 (by omega) (by decide) rfl
private def w31 : List ℕ := [0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3]
private lemma ch31 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3111 ≤ r → r < 3211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3111 w31 (by omega) (by decide) rfl
private def w32 : List ℕ := [0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 3, 0]
private lemma ch32 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3211 ≤ r → r < 3311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3211 w32 (by omega) (by decide) rfl
private def w33 : List ℕ := [0, 3, 0, 0, 3, 0, 23, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0]
private lemma ch33 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3311 ≤ r → r < 3411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3311 w33 (by omega) (by decide) rfl
private def w34 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 23, 0, 5, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0]
private lemma ch34 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3411 ≤ r → r < 3511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3411 w34 (by omega) (by decide) rfl
private def w35 : List ℕ := [5, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0]
private lemma ch35 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3511 ≤ r → r < 3611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3511 w35 (by omega) (by decide) rfl
private def w36 : List ℕ := [0, 3, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 0, 5]
private lemma ch36 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3611 ≤ r → r < 3711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3611 w36 (by omega) (by decide) rfl
private def w37 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 3, 0, 0, 0]
private lemma ch37 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3711 ≤ r → r < 3811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3711 w37 (by omega) (by decide) rfl
private def w38 : List ℕ := [0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0]
private lemma ch38 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3811 ≤ r → r < 3911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3811 w38 (by omega) (by decide) rfl
private def w39 : List ℕ := [11, 0, 0, 3, 5, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5, 13, 0, 3, 0]
private lemma ch39 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 3911 ≤ r → r < 4011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 3911 w39 (by omega) (by decide) rfl
private def w40 : List ℕ := [0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch40 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4011 ≤ r → r < 4111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4011 w40 (by omega) (by decide) rfl
private def w41 : List ℕ := [5, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0]
private lemma ch41 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4111 ≤ r → r < 4211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4111 w41 (by omega) (by decide) rfl
private def w42 : List ℕ := [19, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0]
private lemma ch42 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4211 ≤ r → r < 4311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4211 w42 (by omega) (by decide) rfl
private def w43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch43 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4311 ≤ r → r < 4411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4311 w43 (by omega) (by decide) rfl
private def w44 : List ℕ := [0, 0, 0, 0, 0, 5, 23, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 23, 0]
private lemma ch44 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4411 ≤ r → r < 4511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4411 w44 (by omega) (by decide) rfl
private def w45 : List ℕ := [0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch45 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4511 ≤ r → r < 4611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4511 w45 (by omega) (by decide) rfl
private def w46 : List ℕ := [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 7, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0]
private lemma ch46 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4611 ≤ r → r < 4711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4611 w46 (by omega) (by decide) rfl
private def w47 : List ℕ := [0, 0, 0, 0, 0, 7, 23, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 13, 3, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0]
private lemma ch47 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4711 ≤ r → r < 4811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4711 w47 (by omega) (by decide) rfl
private def w48 : List ℕ := [0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 31, 0, 0, 3]
private lemma ch48 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4811 ≤ r → r < 4911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4811 w48 (by omega) (by decide) rfl
private def w49 : List ℕ := [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 3]
private lemma ch49 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 4911 ≤ r → r < 5011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 4911 w49 (by omega) (by decide) rfl
private def w50 : List ℕ := [5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 31, 0, 0, 3, 0]
private lemma ch50 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5011 ≤ r → r < 5111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5011 w50 (by omega) (by decide) rfl
private def w51 : List ℕ := [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5]
private lemma ch51 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5111 ≤ r → r < 5211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5111 w51 (by omega) (by decide) rfl
private def w52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3]
private lemma ch52 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5211 ≤ r → r < 5311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5211 w52 (by omega) (by decide) rfl
private def w53 : List ℕ := [0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 23, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 29, 0]
private lemma ch53 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5311 ≤ r → r < 5411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5311 w53 (by omega) (by decide) rfl
private def w54 : List ℕ := [0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 3, 0]
private lemma ch54 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5411 ≤ r → r < 5511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5411 w54 (by omega) (by decide) rfl
private def w55 : List ℕ := [0, 0, 0, 0, 5, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 19, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch55 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5511 ≤ r → r < 5611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5511 w55 (by omega) (by decide) rfl
private def w56 : List ℕ := [0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 3, 0, 5, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 13, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch56 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5611 ≤ r → r < 5711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5611 w56 (by omega) (by decide) rfl
private def w57 : List ℕ := [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 23, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0]
private lemma ch57 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5711 ≤ r → r < 5811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5711 w57 (by omega) (by decide) rfl
private def w58 : List ℕ := [0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 5, 0, 0, 3, 0, 5, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0]
private lemma ch58 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5811 ≤ r → r < 5911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5811 w58 (by omega) (by decide) rfl
private def w59 : List ℕ := [0, 0, 0, 0, 0, 0, 19, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0]
private lemma ch59 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 5911 ≤ r → r < 6011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 5911 w59 (by omega) (by decide) rfl
private def w60 : List ℕ := [11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch60 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6011 ≤ r → r < 6111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6011 w60 (by omega) (by decide) rfl
private def w61 : List ℕ := [0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 13, 0, 3, 0, 0, 0]
private lemma ch61 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6111 ≤ r → r < 6211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6111 w61 (by omega) (by decide) rfl
private def w62 : List ℕ := [5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 3, 19, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0]
private lemma ch62 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6211 ≤ r → r < 6311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6211 w62 (by omega) (by decide) rfl
private def w63 : List ℕ := [5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]
private lemma ch63 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6311 ≤ r → r < 6411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6311 w63 (by omega) (by decide) rfl
private def w64 : List ℕ := [0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch64 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6411 ≤ r → r < 6511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6411 w64 (by omega) (by decide) rfl
private def w65 : List ℕ := [0, 0, 0, 0, 0, 11, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0]
private lemma ch65 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6511 ≤ r → r < 6611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6511 w65 (by omega) (by decide) rfl
private def w66 : List ℕ := [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3]
private lemma ch66 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6611 ≤ r → r < 6711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6611 w66 (by omega) (by decide) rfl
private def w67 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 0]
private lemma ch67 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6711 ≤ r → r < 6811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6711 w67 (by omega) (by decide) rfl
private def w68 : List ℕ := [0, 0, 0, 0, 0, 0, 11, 0, 13, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0]
private lemma ch68 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6811 ≤ r → r < 6911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6811 w68 (by omega) (by decide) rfl
private def w69 : List ℕ := [5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 23, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 0, 0]
private lemma ch69 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 6911 ≤ r → r < 7011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 6911 w69 (by omega) (by decide) rfl
private def w70 : List ℕ := [0, 5, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3]
private lemma ch70 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7011 ≤ r → r < 7111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7011 w70 (by omega) (by decide) rfl
private def w71 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 3, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0]
private lemma ch71 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7111 ≤ r → r < 7211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7111 w71 (by omega) (by decide) rfl
private def w72 : List ℕ := [7, 3, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 19, 5]
private lemma ch72 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7211 ≤ r → r < 7311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7211 w72 (by omega) (by decide) rfl
private def w73 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch73 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7311 ≤ r → r < 7411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7311 w73 (by omega) (by decide) rfl
private def w74 : List ℕ := [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0]
private lemma ch74 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7411 ≤ r → r < 7511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7411 w74 (by omega) (by decide) rfl
private def w75 : List ℕ := [0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 7, 0]
private lemma ch75 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7511 ≤ r → r < 7611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7511 w75 (by omega) (by decide) rfl
private def w76 : List ℕ := [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 5, 0, 0, 0]
private lemma ch76 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7611 ≤ r → r < 7711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7611 w76 (by omega) (by decide) rfl
private def w77 : List ℕ := [0, 0, 0, 7, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch77 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7711 ≤ r → r < 7811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7711 w77 (by omega) (by decide) rfl
private def w78 : List ℕ := [0, 0, 0, 31, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0]
private lemma ch78 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7811 ≤ r → r < 7911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7811 w78 (by omega) (by decide) rfl
private def w79 : List ℕ := [0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 31]
private lemma ch79 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 7911 ≤ r → r < 8011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 7911 w79 (by omega) (by decide) rfl
private def w80 : List ℕ := [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch80 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8011 ≤ r → r < 8111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8011 w80 (by omega) (by decide) rfl
private def w81 : List ℕ := [7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7]
private lemma ch81 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8111 ≤ r → r < 8211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8111 w81 (by omega) (by decide) rfl
private def w82 : List ℕ := [0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 5, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch82 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8211 ≤ r → r < 8311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8211 w82 (by omega) (by decide) rfl
private def w83 : List ℕ := [7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch83 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8311 ≤ r → r < 8411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8311 w83 (by omega) (by decide) rfl
private def w84 : List ℕ := [0, 0, 0, 0, 11, 0, 13, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0]
private lemma ch84 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8411 ≤ r → r < 8511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8411 w84 (by omega) (by decide) rfl
private def w85 : List ℕ := [0, 5, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 7, 0, 0, 0, 0, 5]
private lemma ch85 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8511 ≤ r → r < 8611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8511 w85 (by omega) (by decide) rfl
private def w86 : List ℕ := [0, 0, 0, 0, 0, 0, 29, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0]
private lemma ch86 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8611 ≤ r → r < 8711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8611 w86 (by omega) (by decide) rfl
private def w87 : List ℕ := [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 0]
private lemma ch87 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8711 ≤ r → r < 8811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8711 w87 (by omega) (by decide) rfl
private def w88 : List ℕ := [0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch88 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8811 ≤ r → r < 8911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8811 w88 (by omega) (by decide) rfl
private def w89 : List ℕ := [0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 23, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 3, 0]
private lemma ch89 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 8911 ≤ r → r < 9011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 8911 w89 (by omega) (by decide) rfl
private def w90 : List ℕ := [5, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3]
private lemma ch90 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9011 ≤ r → r < 9111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9011 w90 (by omega) (by decide) rfl
private def w91 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 37, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 41, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3]
private lemma ch91 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9111 ≤ r → r < 9211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9111 w91 (by omega) (by decide) rfl
private def w92 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 19, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 19, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch92 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9211 ≤ r → r < 9311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9211 w92 (by omega) (by decide) rfl
private def w93 : List ℕ := [7, 0, 0, 0, 13, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch93 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9311 ≤ r → r < 9411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9311 w93 (by omega) (by decide) rfl
private def w94 : List ℕ := [0, 13, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch94 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9411 ≤ r → r < 9511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9411 w94 (by omega) (by decide) rfl
private def w95 : List ℕ := [17, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0]
private lemma ch95 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9511 ≤ r → r < 9611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9511 w95 (by omega) (by decide) rfl
private def w96 : List ℕ := [0, 5, 0, 0, 3, 0, 13, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]
private lemma ch96 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9611 ≤ r → r < 9711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9611 w96 (by omega) (by decide) rfl
private def w97 : List ℕ := [0, 0, 0, 0, 11, 31, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 0]
private lemma ch97 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9711 ≤ r → r < 9811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9711 w97 (by omega) (by decide) rfl
private def w98 : List ℕ := [11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0]
private lemma ch98 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9811 ≤ r → r < 9911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9811 w98 (by omega) (by decide) rfl
private def w99 : List ℕ := [0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 13]
private lemma ch99 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 9911 ≤ r → r < 10011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 9911 w99 (by omega) (by decide) rfl
private def w100 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 19, 0, 0, 3, 0, 5, 0, 0, 0]
private lemma ch100 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10011 ≤ r → r < 10111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10011 w100 (by omega) (by decide) rfl
private def w101 : List ℕ := [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch101 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10111 ≤ r → r < 10211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10111 w101 (by omega) (by decide) rfl
private def w102 : List ℕ := [7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 13, 0, 0, 3, 0, 0, 3, 0, 0, 0, 31, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0]
private lemma ch102 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10211 ≤ r → r < 10311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10211 w102 (by omega) (by decide) rfl
private def w103 : List ℕ := [0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 0]
private lemma ch103 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10311 ≤ r → r < 10411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10311 w103 (by omega) (by decide) rfl
private def w104 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 17, 0, 0, 0, 0]
private lemma ch104 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10411 ≤ r → r < 10511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10411 w104 (by omega) (by decide) rfl
private def w105 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 5, 0, 0, 3, 0]
private lemma ch105 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10511 ≤ r → r < 10611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10511 w105 (by omega) (by decide) rfl
private def w106 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7]
private lemma ch106 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10611 ≤ r → r < 10711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10611 w106 (by omega) (by decide) rfl
private def w107 : List ℕ := [17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0]
private lemma ch107 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10711 ≤ r → r < 10811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10711 w107 (by omega) (by decide) rfl
private def w108 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3]
private lemma ch108 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10811 ≤ r → r < 10911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10811 w108 (by omega) (by decide) rfl
private def w109 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0]
private lemma ch109 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 10911 ≤ r → r < 11011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 10911 w109 (by omega) (by decide) rfl
private def w110 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch110 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11011 ≤ r → r < 11111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11011 w110 (by omega) (by decide) rfl
private def w111 : List ℕ := [0, 11, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 5, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0]
private lemma ch111 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11111 ≤ r → r < 11211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11111 w111 (by omega) (by decide) rfl
private def w112 : List ℕ := [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private lemma ch112 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11211 ≤ r → r < 11311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11211 w112 (by omega) (by decide) rfl
private def w113 : List ℕ := [5, 0, 0, 3, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 41, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch113 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11311 ≤ r → r < 11411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11311 w113 (by omega) (by decide) rfl
private def w114 : List ℕ := [5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch114 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11411 ≤ r → r < 11511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11411 w114 (by omega) (by decide) rfl
private def w115 : List ℕ := [0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0]
private lemma ch115 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11511 ≤ r → r < 11611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11511 w115 (by omega) (by decide) rfl
private def w116 : List ℕ := [0, 0, 0, 11, 0, 47, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0]
private lemma ch116 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11611 ≤ r → r < 11711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11611 w116 (by omega) (by decide) rfl
private def w117 : List ℕ := [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 13, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch117 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11711 ≤ r → r < 11811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11711 w117 (by omega) (by decide) rfl
private def w118 : List ℕ := [0, 3, 0, 0, 0, 31, 0, 0, 3, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3]
private lemma ch118 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11811 ≤ r → r < 11911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11811 w118 (by omega) (by decide) rfl
private def w119 : List ℕ := [0, 0, 0, 0, 0, 0, 13, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0]
private lemma ch119 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 11911 ≤ r → r < 12011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 11911 w119 (by omega) (by decide) rfl
private def w120 : List ℕ := [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 11, 0, 0, 3, 5]
private lemma ch120 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12011 ≤ r → r < 12111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12011 w120 (by omega) (by decide) rfl
private def w121 : List ℕ := [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 17, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0]
private lemma ch121 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12111 ≤ r → r < 12211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12111 w121 (by omega) (by decide) rfl
private def w122 : List ℕ := [17, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch122 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12211 ≤ r → r < 12311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12211 w122 (by omega) (by decide) rfl
private def w123 : List ℕ := [0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 19, 0, 0, 0, 7]
private lemma ch123 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12311 ≤ r → r < 12411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12311 w123 (by omega) (by decide) rfl
private def w124 : List ℕ := [0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch124 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12411 ≤ r → r < 12511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12411 w124 (by omega) (by decide) rfl
private def w125 : List ℕ := [19, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch125 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12511 ≤ r → r < 12611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12511 w125 (by omega) (by decide) rfl
private def w126 : List ℕ := [29, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 29, 0, 0, 3, 0, 0, 0]
private lemma ch126 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12611 ≤ r → r < 12711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12611 w126 (by omega) (by decide) rfl
private def w127 : List ℕ := [0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 7]
private lemma ch127 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12711 ≤ r → r < 12811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12711 w127 (by omega) (by decide) rfl
private def w128 : List ℕ := [0, 0, 0, 0, 0, 5, 23, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 29, 0, 0, 3, 0, 0, 0, 7, 0]
private lemma ch128 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12811 ≤ r → r < 12911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12811 w128 (by omega) (by decide) rfl
private def w129 : List ℕ := [5, 0, 0, 3, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 3]
private lemma ch129 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 12911 ≤ r → r < 13011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 12911 w129 (by omega) (by decide) rfl
private def w130 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 19, 0, 0, 3]
private lemma ch130 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13011 ≤ r → r < 13111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13011 w130 (by omega) (by decide) rfl
private def w131 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 11, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch131 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13111 ≤ r → r < 13211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13111 w131 (by omega) (by decide) rfl
private def w132 : List ℕ := [0, 0, 0, 11, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch132 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13211 ≤ r → r < 13311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13211 w132 (by omega) (by decide) rfl
private def w133 : List ℕ := [0, 19, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0]
private lemma ch133 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13311 ≤ r → r < 13411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13311 w133 (by omega) (by decide) rfl
private def w134 : List ℕ := [5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private lemma ch134 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13411 ≤ r → r < 13511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13411 w134 (by omega) (by decide) rfl
private def w135 : List ℕ := [0, 13, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch135 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13511 ≤ r → r < 13611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13511 w135 (by omega) (by decide) rfl
private def w136 : List ℕ := [0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch136 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13611 ≤ r → r < 13711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13611 w136 (by omega) (by decide) rfl
private def w137 : List ℕ := [7, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0]
private lemma ch137 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13711 ≤ r → r < 13811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13711 w137 (by omega) (by decide) rfl
private def w138 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 37, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0]
private lemma ch138 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13811 ≤ r → r < 13911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13811 w138 (by omega) (by decide) rfl
private def w139 : List ℕ := [0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 5]
private lemma ch139 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 13911 ≤ r → r < 14011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 13911 w139 (by omega) (by decide) rfl
private def w140 : List ℕ := [5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0]
private lemma ch140 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14011 ≤ r → r < 14111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14011 w140 (by omega) (by decide) rfl
private def w141 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 11, 0]
private lemma ch141 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14111 ≤ r → r < 14211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14111 w141 (by omega) (by decide) rfl
private def w142 : List ℕ := [0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 19, 0, 0, 0]
private lemma ch142 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14211 ≤ r → r < 14311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14211 w142 (by omega) (by decide) rfl
private def w143 : List ℕ := [0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch143 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14311 ≤ r → r < 14411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14311 w143 (by omega) (by decide) rfl
private def w144 : List ℕ := [29, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0]
private lemma ch144 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14411 ≤ r → r < 14511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14411 w144 (by omega) (by decide) rfl
private def w145 : List ℕ := [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch145 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14511 ≤ r → r < 14611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14511 w145 (by omega) (by decide) rfl
private def w146 : List ℕ := [0, 0, 0, 0, 0, 11, 0, 0, 3, 13, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 31, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]
private lemma ch146 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14611 ≤ r → r < 14711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14611 w146 (by omega) (by decide) rfl
private def w147 : List ℕ := [0, 11, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0]
private lemma ch147 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14711 ≤ r → r < 14811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14711 w147 (by omega) (by decide) rfl
private def w148 : List ℕ := [0, 11, 0, 0, 0, 19, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch148 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14811 ≤ r → r < 14911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14811 w148 (by omega) (by decide) rfl
private def w149 : List ℕ := [0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch149 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 14911 ≤ r → r < 15011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 14911 w149 (by omega) (by decide) rfl
private def w150 : List ℕ := [0, 11, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 37, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0]
private lemma ch150 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15011 ≤ r → r < 15111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15011 w150 (by omega) (by decide) rfl
private def w151 : List ℕ := [0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 3, 7, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch151 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15111 ≤ r → r < 15211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15111 w151 (by omega) (by decide) rfl
private def w152 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0]
private lemma ch152 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15211 ≤ r → r < 15311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15211 w152 (by omega) (by decide) rfl
private def w153 : List ℕ := [0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0]
private lemma ch153 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15311 ≤ r → r < 15411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15311 w153 (by omega) (by decide) rfl
private def w154 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 0, 0, 0, 0, 0, 0]
private lemma ch154 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15411 ≤ r → r < 15511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15411 w154 (by omega) (by decide) rfl
private def w155 : List ℕ := [7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 31, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0]
private lemma ch155 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15511 ≤ r → r < 15611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15511 w155 (by omega) (by decide) rfl
private def w156 : List ℕ := [0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 13, 0, 3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch156 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15611 ≤ r → r < 15711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15611 w156 (by omega) (by decide) rfl
private def w157 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 17, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3]
private lemma ch157 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15711 ≤ r → r < 15811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15711 w157 (by omega) (by decide) rfl
private def w158 : List ℕ := [0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch158 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15811 ≤ r → r < 15911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15811 w158 (by omega) (by decide) rfl
private def w159 : List ℕ := [0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 0, 0, 3, 0]
private lemma ch159 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 15911 ≤ r → r < 16011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 15911 w159 (by omega) (by decide) rfl
private def w160 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 3, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch160 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16011 ≤ r → r < 16111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16011 w160 (by omega) (by decide) rfl
private def w161 : List ℕ := [17, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 17, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch161 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16111 ≤ r → r < 16211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16111 w161 (by omega) (by decide) rfl
private def w162 : List ℕ := [0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0]
private lemma ch162 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16211 ≤ r → r < 16311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16211 w162 (by omega) (by decide) rfl
private def w163 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch163 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16311 ≤ r → r < 16411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16311 w163 (by omega) (by decide) rfl
private def w164 : List ℕ := [11, 0, 0, 3, 0, 41, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch164 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16411 ≤ r → r < 16511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16411 w164 (by omega) (by decide) rfl
private def w165 : List ℕ := [0, 0, 0, 0, 23, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 29, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 19, 0]
private lemma ch165 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16511 ≤ r → r < 16611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16511 w165 (by omega) (by decide) rfl
private def w166 : List ℕ := [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 3, 0, 5, 0, 0, 0]
private lemma ch166 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16611 ≤ r → r < 16711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16611 w166 (by omega) (by decide) rfl
private def w167 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch167 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16711 ≤ r → r < 16811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16711 w167 (by omega) (by decide) rfl
private def w168 : List ℕ := [17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 29, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 13, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 53, 0, 0, 0]
private lemma ch168 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16811 ≤ r → r < 16911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16811 w168 (by omega) (by decide) rfl
private def w169 : List ℕ := [0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch169 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 16911 ≤ r → r < 17011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 16911 w169 (by omega) (by decide) rfl
private def w170 : List ℕ := [7, 0, 0, 0, 0, 29, 0, 0, 3, 7, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 11, 0]
private lemma ch170 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17011 ≤ r → r < 17111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17011 w170 (by omega) (by decide) rfl
private def w171 : List ℕ := [0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 19, 0, 0, 0, 0, 0, 5, 0, 7, 3]
private lemma ch171 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17111 ≤ r → r < 17211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17111 w171 (by omega) (by decide) rfl
private def w172 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 13, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch172 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17211 ≤ r → r < 17311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17211 w172 (by omega) (by decide) rfl
private def w173 : List ℕ := [0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch173 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17311 ≤ r → r < 17411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17311 w173 (by omega) (by decide) rfl
private def w174 : List ℕ := [0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 3, 17, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch174 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17411 ≤ r → r < 17511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17411 w174 (by omega) (by decide) rfl
private def w175 : List ℕ := [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 19, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 5]
private lemma ch175 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17511 ≤ r → r < 17611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17511 w175 (by omega) (by decide) rfl
private def w176 : List ℕ := [0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0]
private lemma ch176 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17611 ≤ r → r < 17711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17611 w176 (by omega) (by decide) rfl
private def w177 : List ℕ := [0, 3, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 7, 0]
private lemma ch177 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17711 ≤ r → r < 17811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17711 w177 (by omega) (by decide) rfl
private def w178 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3]
private lemma ch178 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17811 ≤ r → r < 17911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17811 w178 (by omega) (by decide) rfl
private def w179 : List ℕ := [11, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 31, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch179 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 17911 ≤ r → r < 18011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 17911 w179 (by omega) (by decide) rfl
private def w180 : List ℕ := [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 11, 0, 3, 3, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0]
private lemma ch180 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18011 ≤ r → r < 18111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18011 w180 (by omega) (by decide) rfl
private def w181 : List ℕ := [0, 0, 0, 0, 11, 37, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 0]
private lemma ch181 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18111 ≤ r → r < 18211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18111 w181 (by omega) (by decide) rfl
private def w182 : List ℕ := [5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch182 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18211 ≤ r → r < 18311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18211 w182 (by omega) (by decide) rfl
private def w183 : List ℕ := [19, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0]
private lemma ch183 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18311 ≤ r → r < 18411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18311 w183 (by omega) (by decide) rfl
private def w184 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 31, 0, 0, 0]
private lemma ch184 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18411 ≤ r → r < 18511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18411 w184 (by omega) (by decide) rfl
private def w185 : List ℕ := [0, 0, 0, 13, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch185 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18511 ≤ r → r < 18611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18511 w185 (by omega) (by decide) rfl
private def w186 : List ℕ := [0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0]
private lemma ch186 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18611 ≤ r → r < 18711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18611 w186 (by omega) (by decide) rfl
private def w187 : List ℕ := [0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 17, 0, 0, 3, 0, 0, 0]
private lemma ch187 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18711 ≤ r → r < 18811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18711 w187 (by omega) (by decide) rfl
private def w188 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]
private lemma ch188 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18811 ≤ r → r < 18911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18811 w188 (by omega) (by decide) rfl
private def w189 : List ℕ := [5, 19, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 11]
private lemma ch189 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 18911 ≤ r → r < 19011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 18911 w189 (by omega) (by decide) rfl
private def w190 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch190 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19011 ≤ r → r < 19111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19011 w190 (by omega) (by decide) rfl
private def w191 : List ℕ := [0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0]
private lemma ch191 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19111 ≤ r → r < 19211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19111 w191 (by omega) (by decide) rfl
private def w192 : List ℕ := [11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13]
private lemma ch192 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19211 ≤ r → r < 19311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19211 w192 (by omega) (by decide) rfl
private def w193 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 17, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0]
private lemma ch193 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19311 ≤ r → r < 19411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19311 w193 (by omega) (by decide) rfl
private def w194 : List ℕ := [0, 0, 0, 11, 0, 7, 3, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch194 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19411 ≤ r → r < 19511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19411 w194 (by omega) (by decide) rfl
private def w195 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 29, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 3]
private lemma ch195 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19511 ≤ r → r < 19611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19511 w195 (by omega) (by decide) rfl
private def w196 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 5]
private lemma ch196 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19611 ≤ r → r < 19711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19611 w196 (by omega) (by decide) rfl
private def w197 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 17, 0, 0, 0, 0]
private lemma ch197 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19711 ≤ r → r < 19811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19711 w197 (by omega) (by decide) rfl
private def w198 : List ℕ := [0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch198 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19811 ≤ r → r < 19911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19811 w198 (by omega) (by decide) rfl
private def w199 : List ℕ := [0, 41, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch199 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 19911 ≤ r → r < 20011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 19911 w199 (by omega) (by decide) rfl
private def w200 : List ℕ := [7, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch200 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20011 ≤ r → r < 20111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20011 w200 (by omega) (by decide) rfl
private def w201 : List ℕ := [0, 3, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]
private lemma ch201 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20111 ≤ r → r < 20211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20111 w201 (by omega) (by decide) rfl
private def w202 : List ℕ := [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 29, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0]
private lemma ch202 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20211 ≤ r → r < 20311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20211 w202 (by omega) (by decide) rfl
private def w203 : List ℕ := [0, 0, 0, 0, 0, 0, 13, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0]
private lemma ch203 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20311 ≤ r → r < 20411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20311 w203 (by omega) (by decide) rfl
private def w204 : List ℕ := [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11]
private lemma ch204 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20411 ≤ r → r < 20511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20411 w204 (by omega) (by decide) rfl
private def w205 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0]
private lemma ch205 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20511 ≤ r → r < 20611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20511 w205 (by omega) (by decide) rfl
private def w206 : List ℕ := [5, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 23, 0]
private lemma ch206 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20611 ≤ r → r < 20711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20611 w206 (by omega) (by decide) rfl
private def w207 : List ℕ := [0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13]
private lemma ch207 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20711 ≤ r → r < 20811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20711 w207 (by omega) (by decide) rfl
private def w208 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 3, 0, 0, 0]
private lemma ch208 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20811 ≤ r → r < 20911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20811 w208 (by omega) (by decide) rfl
private def w209 : List ℕ := [0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]
private lemma ch209 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 20911 ≤ r → r < 21011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 20911 w209 (by omega) (by decide) rfl
private def w210 : List ℕ := [11, 5, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0]
private lemma ch210 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21011 ≤ r → r < 21111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21011 w210 (by omega) (by decide) rfl
private def w211 : List ℕ := [0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch211 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21111 ≤ r → r < 21211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21111 w211 (by omega) (by decide) rfl
private def w212 : List ℕ := [7, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch212 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21211 ≤ r → r < 21311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21211 w212 (by omega) (by decide) rfl
private def w213 : List ℕ := [0, 11, 0, 17, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 23, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 3, 0]
private lemma ch213 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21311 ≤ r → r < 21411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21311 w213 (by omega) (by decide) rfl
private def w214 : List ℕ := [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 29, 3, 0, 0, 3, 0, 5, 0, 0, 0]
private lemma ch214 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21411 ≤ r → r < 21511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21411 w214 (by omega) (by decide) rfl
private def w215 : List ℕ := [0, 0, 0, 7, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0]
private lemma ch215 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21511 ≤ r → r < 21611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21511 w215 (by omega) (by decide) rfl
private def w216 : List ℕ := [5, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]
private lemma ch216 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21611 ≤ r → r < 21711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21611 w216 (by omega) (by decide) rfl
private def w217 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0]
private lemma ch217 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21711 ≤ r → r < 21811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21711 w217 (by omega) (by decide) rfl
private def w218 : List ℕ := [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch218 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21811 ≤ r → r < 21911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21811 w218 (by omega) (by decide) rfl
private def w219 : List ℕ := [7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0]
private lemma ch219 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 21911 ≤ r → r < 22011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 21911 w219 (by omega) (by decide) rfl
private def w220 : List ℕ := [0, 13, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7]
private lemma ch220 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22011 ≤ r → r < 22111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22011 w220 (by omega) (by decide) rfl
private def w221 : List ℕ := [7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 17, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch221 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22111 ≤ r → r < 22211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22111 w221 (by omega) (by decide) rfl
private def w222 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0]
private lemma ch222 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22211 ≤ r → r < 22311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22211 w222 (by omega) (by decide) rfl
private def w223 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 23, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch223 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22311 ≤ r → r < 22411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22311 w223 (by omega) (by decide) rfl
private def w224 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 47, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0]
private lemma ch224 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22411 ≤ r → r < 22511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22411 w224 (by omega) (by decide) rfl
private def w225 : List ℕ := [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch225 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22511 ≤ r → r < 22611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22511 w225 (by omega) (by decide) rfl
private def w226 : List ℕ := [0, 61, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 5]
private lemma ch226 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22611 ≤ r → r < 22711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22611 w226 (by omega) (by decide) rfl
private def w227 : List ℕ := [0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 31, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 13, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0]
private lemma ch227 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22711 ≤ r → r < 22811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22711 w227 (by omega) (by decide) rfl
private def w228 : List ℕ := [29, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 19, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0]
private lemma ch228 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22811 ≤ r → r < 22911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22811 w228 (by omega) (by decide) rfl
private def w229 : List ℕ := [0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 53, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 0]
private lemma ch229 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 22911 ≤ r → r < 23011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 22911 w229 (by omega) (by decide) rfl
private def w230 : List ℕ := [7, 0, 0, 3, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private lemma ch230 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23011 ≤ r → r < 23111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23011 w230 (by omega) (by decide) rfl
private def w231 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 5, 3, 0, 0, 3]
private lemma ch231 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23111 ≤ r → r < 23211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23111 w231 (by omega) (by decide) rfl
private def w232 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 23, 0, 3, 0, 0, 0, 0, 0, 0]
private lemma ch232 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23211 ≤ r → r < 23311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23211 w232 (by omega) (by decide) rfl
private def w233 : List ℕ := [7, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]
private lemma ch233 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23311 ≤ r → r < 23411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23311 w233 (by omega) (by decide) rfl
private def w234 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5]
private lemma ch234 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23411 ≤ r → r < 23511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23411 w234 (by omega) (by decide) rfl
private def w235 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 13, 0, 0, 3]
private lemma ch235 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23511 ≤ r → r < 23611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23511 w235 (by omega) (by decide) rfl
private def w236 : List ℕ := [0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 17, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch236 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23611 ≤ r → r < 23711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23611 w236 (by omega) (by decide) rfl
private def w237 : List ℕ := [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]
private lemma ch237 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23711 ≤ r → r < 23811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23711 w237 (by omega) (by decide) rfl
private def w238 : List ℕ := [0, 5, 0, 0, 3, 0, 0, 0, 19, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 19, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11]
private lemma ch238 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23811 ≤ r → r < 23911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23811 w238 (by omega) (by decide) rfl
private def w239 : List ℕ := [5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 37, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0]
private lemma ch239 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 23911 ≤ r → r < 24011 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 23911 w239 (by omega) (by decide) rfl
private def w240 : List ℕ := [0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 11, 3]
private lemma ch240 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24011 ≤ r → r < 24111 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24011 w240 (by omega) (by decide) rfl
private def w241 : List ℕ := [0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0]
private lemma ch241 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24111 ≤ r → r < 24211 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24111 w241 (by omega) (by decide) rfl
private def w242 : List ℕ := [0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch242 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24211 ≤ r → r < 24311 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24211 w242 (by omega) (by decide) rfl
private def w243 : List ℕ := [0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 13, 0]
private lemma ch243 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24311 ≤ r → r < 24411 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24311 w243 (by omega) (by decide) rfl
private def w244 : List ℕ := [0, 3, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13]
private lemma ch244 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24411 ≤ r → r < 24511 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24411 w244 (by omega) (by decide) rfl
private def w245 : List ℕ := [0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch245 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24511 ≤ r → r < 24611 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24511 w245 (by omega) (by decide) rfl
private def w246 : List ℕ := [7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 41, 0, 0, 3, 0, 0, 0, 0, 0, 5]
private lemma ch246 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24611 ≤ r → r < 24711 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24611 w246 (by omega) (by decide) rfl
private def w247 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 43]
private lemma ch247 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24711 ≤ r → r < 24811 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24711 w247 (by omega) (by decide) rfl
private def w248 : List ℕ := [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0]
private lemma ch248 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24811 ≤ r → r < 24911 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24811 w248 (by omega) (by decide) rfl
private def w249 : List ℕ := [0, 0, 0, 23, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private lemma ch249 : ∀ r : ℕ, r.Prime → r % 2 = 1 → 24911 ≤ r → r < 25001 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r :=
  checkOddWits_sound 24911 w249 (by omega) (by decide) rfl

theorem OMA.solution : OMA.R_oeis_a216944_R1.H1 := by
  intro r hr h11 h25000
  have hodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
  if hb_12511 : r < 12511 then
    if hb_6211 : r < 6211 then
      if hb_3111 : r < 3111 then
        if hb_1511 : r < 1511 then
          if hb_711 : r < 711 then
            if hb_311 : r < 311 then
              if hb_111 : r < 111 then
                exact ch0 r hr hodd (by omega) (by omega)
              else
                if hb_211 : r < 211 then
                  exact ch1 r hr hodd (by omega) (by omega)
                else
                  exact ch2 r hr hodd (by omega) (by omega)
            else
              if hb_511 : r < 511 then
                if hb_411 : r < 411 then
                  exact ch3 r hr hodd (by omega) (by omega)
                else
                  exact ch4 r hr hodd (by omega) (by omega)
              else
                if hb_611 : r < 611 then
                  exact ch5 r hr hodd (by omega) (by omega)
                else
                  exact ch6 r hr hodd (by omega) (by omega)
          else
            if hb_1111 : r < 1111 then
              if hb_911 : r < 911 then
                if hb_811 : r < 811 then
                  exact ch7 r hr hodd (by omega) (by omega)
                else
                  exact ch8 r hr hodd (by omega) (by omega)
              else
                if hb_1011 : r < 1011 then
                  exact ch9 r hr hodd (by omega) (by omega)
                else
                  exact ch10 r hr hodd (by omega) (by omega)
            else
              if hb_1311 : r < 1311 then
                if hb_1211 : r < 1211 then
                  exact ch11 r hr hodd (by omega) (by omega)
                else
                  exact ch12 r hr hodd (by omega) (by omega)
              else
                if hb_1411 : r < 1411 then
                  exact ch13 r hr hodd (by omega) (by omega)
                else
                  exact ch14 r hr hodd (by omega) (by omega)
        else
          if hb_2311 : r < 2311 then
            if hb_1911 : r < 1911 then
              if hb_1711 : r < 1711 then
                if hb_1611 : r < 1611 then
                  exact ch15 r hr hodd (by omega) (by omega)
                else
                  exact ch16 r hr hodd (by omega) (by omega)
              else
                if hb_1811 : r < 1811 then
                  exact ch17 r hr hodd (by omega) (by omega)
                else
                  exact ch18 r hr hodd (by omega) (by omega)
            else
              if hb_2111 : r < 2111 then
                if hb_2011 : r < 2011 then
                  exact ch19 r hr hodd (by omega) (by omega)
                else
                  exact ch20 r hr hodd (by omega) (by omega)
              else
                if hb_2211 : r < 2211 then
                  exact ch21 r hr hodd (by omega) (by omega)
                else
                  exact ch22 r hr hodd (by omega) (by omega)
          else
            if hb_2711 : r < 2711 then
              if hb_2511 : r < 2511 then
                if hb_2411 : r < 2411 then
                  exact ch23 r hr hodd (by omega) (by omega)
                else
                  exact ch24 r hr hodd (by omega) (by omega)
              else
                if hb_2611 : r < 2611 then
                  exact ch25 r hr hodd (by omega) (by omega)
                else
                  exact ch26 r hr hodd (by omega) (by omega)
            else
              if hb_2911 : r < 2911 then
                if hb_2811 : r < 2811 then
                  exact ch27 r hr hodd (by omega) (by omega)
                else
                  exact ch28 r hr hodd (by omega) (by omega)
              else
                if hb_3011 : r < 3011 then
                  exact ch29 r hr hodd (by omega) (by omega)
                else
                  exact ch30 r hr hodd (by omega) (by omega)
      else
        if hb_4611 : r < 4611 then
          if hb_3811 : r < 3811 then
            if hb_3411 : r < 3411 then
              if hb_3211 : r < 3211 then
                exact ch31 r hr hodd (by omega) (by omega)
              else
                if hb_3311 : r < 3311 then
                  exact ch32 r hr hodd (by omega) (by omega)
                else
                  exact ch33 r hr hodd (by omega) (by omega)
            else
              if hb_3611 : r < 3611 then
                if hb_3511 : r < 3511 then
                  exact ch34 r hr hodd (by omega) (by omega)
                else
                  exact ch35 r hr hodd (by omega) (by omega)
              else
                if hb_3711 : r < 3711 then
                  exact ch36 r hr hodd (by omega) (by omega)
                else
                  exact ch37 r hr hodd (by omega) (by omega)
          else
            if hb_4211 : r < 4211 then
              if hb_4011 : r < 4011 then
                if hb_3911 : r < 3911 then
                  exact ch38 r hr hodd (by omega) (by omega)
                else
                  exact ch39 r hr hodd (by omega) (by omega)
              else
                if hb_4111 : r < 4111 then
                  exact ch40 r hr hodd (by omega) (by omega)
                else
                  exact ch41 r hr hodd (by omega) (by omega)
            else
              if hb_4411 : r < 4411 then
                if hb_4311 : r < 4311 then
                  exact ch42 r hr hodd (by omega) (by omega)
                else
                  exact ch43 r hr hodd (by omega) (by omega)
              else
                if hb_4511 : r < 4511 then
                  exact ch44 r hr hodd (by omega) (by omega)
                else
                  exact ch45 r hr hodd (by omega) (by omega)
        else
          if hb_5411 : r < 5411 then
            if hb_5011 : r < 5011 then
              if hb_4811 : r < 4811 then
                if hb_4711 : r < 4711 then
                  exact ch46 r hr hodd (by omega) (by omega)
                else
                  exact ch47 r hr hodd (by omega) (by omega)
              else
                if hb_4911 : r < 4911 then
                  exact ch48 r hr hodd (by omega) (by omega)
                else
                  exact ch49 r hr hodd (by omega) (by omega)
            else
              if hb_5211 : r < 5211 then
                if hb_5111 : r < 5111 then
                  exact ch50 r hr hodd (by omega) (by omega)
                else
                  exact ch51 r hr hodd (by omega) (by omega)
              else
                if hb_5311 : r < 5311 then
                  exact ch52 r hr hodd (by omega) (by omega)
                else
                  exact ch53 r hr hodd (by omega) (by omega)
          else
            if hb_5811 : r < 5811 then
              if hb_5611 : r < 5611 then
                if hb_5511 : r < 5511 then
                  exact ch54 r hr hodd (by omega) (by omega)
                else
                  exact ch55 r hr hodd (by omega) (by omega)
              else
                if hb_5711 : r < 5711 then
                  exact ch56 r hr hodd (by omega) (by omega)
                else
                  exact ch57 r hr hodd (by omega) (by omega)
            else
              if hb_6011 : r < 6011 then
                if hb_5911 : r < 5911 then
                  exact ch58 r hr hodd (by omega) (by omega)
                else
                  exact ch59 r hr hodd (by omega) (by omega)
              else
                if hb_6111 : r < 6111 then
                  exact ch60 r hr hodd (by omega) (by omega)
                else
                  exact ch61 r hr hodd (by omega) (by omega)
    else
      if hb_9311 : r < 9311 then
        if hb_7711 : r < 7711 then
          if hb_6911 : r < 6911 then
            if hb_6511 : r < 6511 then
              if hb_6311 : r < 6311 then
                exact ch62 r hr hodd (by omega) (by omega)
              else
                if hb_6411 : r < 6411 then
                  exact ch63 r hr hodd (by omega) (by omega)
                else
                  exact ch64 r hr hodd (by omega) (by omega)
            else
              if hb_6711 : r < 6711 then
                if hb_6611 : r < 6611 then
                  exact ch65 r hr hodd (by omega) (by omega)
                else
                  exact ch66 r hr hodd (by omega) (by omega)
              else
                if hb_6811 : r < 6811 then
                  exact ch67 r hr hodd (by omega) (by omega)
                else
                  exact ch68 r hr hodd (by omega) (by omega)
          else
            if hb_7311 : r < 7311 then
              if hb_7111 : r < 7111 then
                if hb_7011 : r < 7011 then
                  exact ch69 r hr hodd (by omega) (by omega)
                else
                  exact ch70 r hr hodd (by omega) (by omega)
              else
                if hb_7211 : r < 7211 then
                  exact ch71 r hr hodd (by omega) (by omega)
                else
                  exact ch72 r hr hodd (by omega) (by omega)
            else
              if hb_7511 : r < 7511 then
                if hb_7411 : r < 7411 then
                  exact ch73 r hr hodd (by omega) (by omega)
                else
                  exact ch74 r hr hodd (by omega) (by omega)
              else
                if hb_7611 : r < 7611 then
                  exact ch75 r hr hodd (by omega) (by omega)
                else
                  exact ch76 r hr hodd (by omega) (by omega)
        else
          if hb_8511 : r < 8511 then
            if hb_8111 : r < 8111 then
              if hb_7911 : r < 7911 then
                if hb_7811 : r < 7811 then
                  exact ch77 r hr hodd (by omega) (by omega)
                else
                  exact ch78 r hr hodd (by omega) (by omega)
              else
                if hb_8011 : r < 8011 then
                  exact ch79 r hr hodd (by omega) (by omega)
                else
                  exact ch80 r hr hodd (by omega) (by omega)
            else
              if hb_8311 : r < 8311 then
                if hb_8211 : r < 8211 then
                  exact ch81 r hr hodd (by omega) (by omega)
                else
                  exact ch82 r hr hodd (by omega) (by omega)
              else
                if hb_8411 : r < 8411 then
                  exact ch83 r hr hodd (by omega) (by omega)
                else
                  exact ch84 r hr hodd (by omega) (by omega)
          else
            if hb_8911 : r < 8911 then
              if hb_8711 : r < 8711 then
                if hb_8611 : r < 8611 then
                  exact ch85 r hr hodd (by omega) (by omega)
                else
                  exact ch86 r hr hodd (by omega) (by omega)
              else
                if hb_8811 : r < 8811 then
                  exact ch87 r hr hodd (by omega) (by omega)
                else
                  exact ch88 r hr hodd (by omega) (by omega)
            else
              if hb_9111 : r < 9111 then
                if hb_9011 : r < 9011 then
                  exact ch89 r hr hodd (by omega) (by omega)
                else
                  exact ch90 r hr hodd (by omega) (by omega)
              else
                if hb_9211 : r < 9211 then
                  exact ch91 r hr hodd (by omega) (by omega)
                else
                  exact ch92 r hr hodd (by omega) (by omega)
      else
        if hb_10911 : r < 10911 then
          if hb_10111 : r < 10111 then
            if hb_9711 : r < 9711 then
              if hb_9511 : r < 9511 then
                if hb_9411 : r < 9411 then
                  exact ch93 r hr hodd (by omega) (by omega)
                else
                  exact ch94 r hr hodd (by omega) (by omega)
              else
                if hb_9611 : r < 9611 then
                  exact ch95 r hr hodd (by omega) (by omega)
                else
                  exact ch96 r hr hodd (by omega) (by omega)
            else
              if hb_9911 : r < 9911 then
                if hb_9811 : r < 9811 then
                  exact ch97 r hr hodd (by omega) (by omega)
                else
                  exact ch98 r hr hodd (by omega) (by omega)
              else
                if hb_10011 : r < 10011 then
                  exact ch99 r hr hodd (by omega) (by omega)
                else
                  exact ch100 r hr hodd (by omega) (by omega)
          else
            if hb_10511 : r < 10511 then
              if hb_10311 : r < 10311 then
                if hb_10211 : r < 10211 then
                  exact ch101 r hr hodd (by omega) (by omega)
                else
                  exact ch102 r hr hodd (by omega) (by omega)
              else
                if hb_10411 : r < 10411 then
                  exact ch103 r hr hodd (by omega) (by omega)
                else
                  exact ch104 r hr hodd (by omega) (by omega)
            else
              if hb_10711 : r < 10711 then
                if hb_10611 : r < 10611 then
                  exact ch105 r hr hodd (by omega) (by omega)
                else
                  exact ch106 r hr hodd (by omega) (by omega)
              else
                if hb_10811 : r < 10811 then
                  exact ch107 r hr hodd (by omega) (by omega)
                else
                  exact ch108 r hr hodd (by omega) (by omega)
        else
          if hb_11711 : r < 11711 then
            if hb_11311 : r < 11311 then
              if hb_11111 : r < 11111 then
                if hb_11011 : r < 11011 then
                  exact ch109 r hr hodd (by omega) (by omega)
                else
                  exact ch110 r hr hodd (by omega) (by omega)
              else
                if hb_11211 : r < 11211 then
                  exact ch111 r hr hodd (by omega) (by omega)
                else
                  exact ch112 r hr hodd (by omega) (by omega)
            else
              if hb_11511 : r < 11511 then
                if hb_11411 : r < 11411 then
                  exact ch113 r hr hodd (by omega) (by omega)
                else
                  exact ch114 r hr hodd (by omega) (by omega)
              else
                if hb_11611 : r < 11611 then
                  exact ch115 r hr hodd (by omega) (by omega)
                else
                  exact ch116 r hr hodd (by omega) (by omega)
          else
            if hb_12111 : r < 12111 then
              if hb_11911 : r < 11911 then
                if hb_11811 : r < 11811 then
                  exact ch117 r hr hodd (by omega) (by omega)
                else
                  exact ch118 r hr hodd (by omega) (by omega)
              else
                if hb_12011 : r < 12011 then
                  exact ch119 r hr hodd (by omega) (by omega)
                else
                  exact ch120 r hr hodd (by omega) (by omega)
            else
              if hb_12311 : r < 12311 then
                if hb_12211 : r < 12211 then
                  exact ch121 r hr hodd (by omega) (by omega)
                else
                  exact ch122 r hr hodd (by omega) (by omega)
              else
                if hb_12411 : r < 12411 then
                  exact ch123 r hr hodd (by omega) (by omega)
                else
                  exact ch124 r hr hodd (by omega) (by omega)
  else
    if hb_18711 : r < 18711 then
      if hb_15611 : r < 15611 then
        if hb_14011 : r < 14011 then
          if hb_13211 : r < 13211 then
            if hb_12811 : r < 12811 then
              if hb_12611 : r < 12611 then
                exact ch125 r hr hodd (by omega) (by omega)
              else
                if hb_12711 : r < 12711 then
                  exact ch126 r hr hodd (by omega) (by omega)
                else
                  exact ch127 r hr hodd (by omega) (by omega)
            else
              if hb_13011 : r < 13011 then
                if hb_12911 : r < 12911 then
                  exact ch128 r hr hodd (by omega) (by omega)
                else
                  exact ch129 r hr hodd (by omega) (by omega)
              else
                if hb_13111 : r < 13111 then
                  exact ch130 r hr hodd (by omega) (by omega)
                else
                  exact ch131 r hr hodd (by omega) (by omega)
          else
            if hb_13611 : r < 13611 then
              if hb_13411 : r < 13411 then
                if hb_13311 : r < 13311 then
                  exact ch132 r hr hodd (by omega) (by omega)
                else
                  exact ch133 r hr hodd (by omega) (by omega)
              else
                if hb_13511 : r < 13511 then
                  exact ch134 r hr hodd (by omega) (by omega)
                else
                  exact ch135 r hr hodd (by omega) (by omega)
            else
              if hb_13811 : r < 13811 then
                if hb_13711 : r < 13711 then
                  exact ch136 r hr hodd (by omega) (by omega)
                else
                  exact ch137 r hr hodd (by omega) (by omega)
              else
                if hb_13911 : r < 13911 then
                  exact ch138 r hr hodd (by omega) (by omega)
                else
                  exact ch139 r hr hodd (by omega) (by omega)
        else
          if hb_14811 : r < 14811 then
            if hb_14411 : r < 14411 then
              if hb_14211 : r < 14211 then
                if hb_14111 : r < 14111 then
                  exact ch140 r hr hodd (by omega) (by omega)
                else
                  exact ch141 r hr hodd (by omega) (by omega)
              else
                if hb_14311 : r < 14311 then
                  exact ch142 r hr hodd (by omega) (by omega)
                else
                  exact ch143 r hr hodd (by omega) (by omega)
            else
              if hb_14611 : r < 14611 then
                if hb_14511 : r < 14511 then
                  exact ch144 r hr hodd (by omega) (by omega)
                else
                  exact ch145 r hr hodd (by omega) (by omega)
              else
                if hb_14711 : r < 14711 then
                  exact ch146 r hr hodd (by omega) (by omega)
                else
                  exact ch147 r hr hodd (by omega) (by omega)
          else
            if hb_15211 : r < 15211 then
              if hb_15011 : r < 15011 then
                if hb_14911 : r < 14911 then
                  exact ch148 r hr hodd (by omega) (by omega)
                else
                  exact ch149 r hr hodd (by omega) (by omega)
              else
                if hb_15111 : r < 15111 then
                  exact ch150 r hr hodd (by omega) (by omega)
                else
                  exact ch151 r hr hodd (by omega) (by omega)
            else
              if hb_15411 : r < 15411 then
                if hb_15311 : r < 15311 then
                  exact ch152 r hr hodd (by omega) (by omega)
                else
                  exact ch153 r hr hodd (by omega) (by omega)
              else
                if hb_15511 : r < 15511 then
                  exact ch154 r hr hodd (by omega) (by omega)
                else
                  exact ch155 r hr hodd (by omega) (by omega)
      else
        if hb_17111 : r < 17111 then
          if hb_16311 : r < 16311 then
            if hb_15911 : r < 15911 then
              if hb_15711 : r < 15711 then
                exact ch156 r hr hodd (by omega) (by omega)
              else
                if hb_15811 : r < 15811 then
                  exact ch157 r hr hodd (by omega) (by omega)
                else
                  exact ch158 r hr hodd (by omega) (by omega)
            else
              if hb_16111 : r < 16111 then
                if hb_16011 : r < 16011 then
                  exact ch159 r hr hodd (by omega) (by omega)
                else
                  exact ch160 r hr hodd (by omega) (by omega)
              else
                if hb_16211 : r < 16211 then
                  exact ch161 r hr hodd (by omega) (by omega)
                else
                  exact ch162 r hr hodd (by omega) (by omega)
          else
            if hb_16711 : r < 16711 then
              if hb_16511 : r < 16511 then
                if hb_16411 : r < 16411 then
                  exact ch163 r hr hodd (by omega) (by omega)
                else
                  exact ch164 r hr hodd (by omega) (by omega)
              else
                if hb_16611 : r < 16611 then
                  exact ch165 r hr hodd (by omega) (by omega)
                else
                  exact ch166 r hr hodd (by omega) (by omega)
            else
              if hb_16911 : r < 16911 then
                if hb_16811 : r < 16811 then
                  exact ch167 r hr hodd (by omega) (by omega)
                else
                  exact ch168 r hr hodd (by omega) (by omega)
              else
                if hb_17011 : r < 17011 then
                  exact ch169 r hr hodd (by omega) (by omega)
                else
                  exact ch170 r hr hodd (by omega) (by omega)
        else
          if hb_17911 : r < 17911 then
            if hb_17511 : r < 17511 then
              if hb_17311 : r < 17311 then
                if hb_17211 : r < 17211 then
                  exact ch171 r hr hodd (by omega) (by omega)
                else
                  exact ch172 r hr hodd (by omega) (by omega)
              else
                if hb_17411 : r < 17411 then
                  exact ch173 r hr hodd (by omega) (by omega)
                else
                  exact ch174 r hr hodd (by omega) (by omega)
            else
              if hb_17711 : r < 17711 then
                if hb_17611 : r < 17611 then
                  exact ch175 r hr hodd (by omega) (by omega)
                else
                  exact ch176 r hr hodd (by omega) (by omega)
              else
                if hb_17811 : r < 17811 then
                  exact ch177 r hr hodd (by omega) (by omega)
                else
                  exact ch178 r hr hodd (by omega) (by omega)
          else
            if hb_18311 : r < 18311 then
              if hb_18111 : r < 18111 then
                if hb_18011 : r < 18011 then
                  exact ch179 r hr hodd (by omega) (by omega)
                else
                  exact ch180 r hr hodd (by omega) (by omega)
              else
                if hb_18211 : r < 18211 then
                  exact ch181 r hr hodd (by omega) (by omega)
                else
                  exact ch182 r hr hodd (by omega) (by omega)
            else
              if hb_18511 : r < 18511 then
                if hb_18411 : r < 18411 then
                  exact ch183 r hr hodd (by omega) (by omega)
                else
                  exact ch184 r hr hodd (by omega) (by omega)
              else
                if hb_18611 : r < 18611 then
                  exact ch185 r hr hodd (by omega) (by omega)
                else
                  exact ch186 r hr hodd (by omega) (by omega)
    else
      if hb_21811 : r < 21811 then
        if hb_20211 : r < 20211 then
          if hb_19411 : r < 19411 then
            if hb_19011 : r < 19011 then
              if hb_18811 : r < 18811 then
                exact ch187 r hr hodd (by omega) (by omega)
              else
                if hb_18911 : r < 18911 then
                  exact ch188 r hr hodd (by omega) (by omega)
                else
                  exact ch189 r hr hodd (by omega) (by omega)
            else
              if hb_19211 : r < 19211 then
                if hb_19111 : r < 19111 then
                  exact ch190 r hr hodd (by omega) (by omega)
                else
                  exact ch191 r hr hodd (by omega) (by omega)
              else
                if hb_19311 : r < 19311 then
                  exact ch192 r hr hodd (by omega) (by omega)
                else
                  exact ch193 r hr hodd (by omega) (by omega)
          else
            if hb_19811 : r < 19811 then
              if hb_19611 : r < 19611 then
                if hb_19511 : r < 19511 then
                  exact ch194 r hr hodd (by omega) (by omega)
                else
                  exact ch195 r hr hodd (by omega) (by omega)
              else
                if hb_19711 : r < 19711 then
                  exact ch196 r hr hodd (by omega) (by omega)
                else
                  exact ch197 r hr hodd (by omega) (by omega)
            else
              if hb_20011 : r < 20011 then
                if hb_19911 : r < 19911 then
                  exact ch198 r hr hodd (by omega) (by omega)
                else
                  exact ch199 r hr hodd (by omega) (by omega)
              else
                if hb_20111 : r < 20111 then
                  exact ch200 r hr hodd (by omega) (by omega)
                else
                  exact ch201 r hr hodd (by omega) (by omega)
        else
          if hb_21011 : r < 21011 then
            if hb_20611 : r < 20611 then
              if hb_20411 : r < 20411 then
                if hb_20311 : r < 20311 then
                  exact ch202 r hr hodd (by omega) (by omega)
                else
                  exact ch203 r hr hodd (by omega) (by omega)
              else
                if hb_20511 : r < 20511 then
                  exact ch204 r hr hodd (by omega) (by omega)
                else
                  exact ch205 r hr hodd (by omega) (by omega)
            else
              if hb_20811 : r < 20811 then
                if hb_20711 : r < 20711 then
                  exact ch206 r hr hodd (by omega) (by omega)
                else
                  exact ch207 r hr hodd (by omega) (by omega)
              else
                if hb_20911 : r < 20911 then
                  exact ch208 r hr hodd (by omega) (by omega)
                else
                  exact ch209 r hr hodd (by omega) (by omega)
          else
            if hb_21411 : r < 21411 then
              if hb_21211 : r < 21211 then
                if hb_21111 : r < 21111 then
                  exact ch210 r hr hodd (by omega) (by omega)
                else
                  exact ch211 r hr hodd (by omega) (by omega)
              else
                if hb_21311 : r < 21311 then
                  exact ch212 r hr hodd (by omega) (by omega)
                else
                  exact ch213 r hr hodd (by omega) (by omega)
            else
              if hb_21611 : r < 21611 then
                if hb_21511 : r < 21511 then
                  exact ch214 r hr hodd (by omega) (by omega)
                else
                  exact ch215 r hr hodd (by omega) (by omega)
              else
                if hb_21711 : r < 21711 then
                  exact ch216 r hr hodd (by omega) (by omega)
                else
                  exact ch217 r hr hodd (by omega) (by omega)
      else
        if hb_23411 : r < 23411 then
          if hb_22611 : r < 22611 then
            if hb_22211 : r < 22211 then
              if hb_22011 : r < 22011 then
                if hb_21911 : r < 21911 then
                  exact ch218 r hr hodd (by omega) (by omega)
                else
                  exact ch219 r hr hodd (by omega) (by omega)
              else
                if hb_22111 : r < 22111 then
                  exact ch220 r hr hodd (by omega) (by omega)
                else
                  exact ch221 r hr hodd (by omega) (by omega)
            else
              if hb_22411 : r < 22411 then
                if hb_22311 : r < 22311 then
                  exact ch222 r hr hodd (by omega) (by omega)
                else
                  exact ch223 r hr hodd (by omega) (by omega)
              else
                if hb_22511 : r < 22511 then
                  exact ch224 r hr hodd (by omega) (by omega)
                else
                  exact ch225 r hr hodd (by omega) (by omega)
          else
            if hb_23011 : r < 23011 then
              if hb_22811 : r < 22811 then
                if hb_22711 : r < 22711 then
                  exact ch226 r hr hodd (by omega) (by omega)
                else
                  exact ch227 r hr hodd (by omega) (by omega)
              else
                if hb_22911 : r < 22911 then
                  exact ch228 r hr hodd (by omega) (by omega)
                else
                  exact ch229 r hr hodd (by omega) (by omega)
            else
              if hb_23211 : r < 23211 then
                if hb_23111 : r < 23111 then
                  exact ch230 r hr hodd (by omega) (by omega)
                else
                  exact ch231 r hr hodd (by omega) (by omega)
              else
                if hb_23311 : r < 23311 then
                  exact ch232 r hr hodd (by omega) (by omega)
                else
                  exact ch233 r hr hodd (by omega) (by omega)
        else
          if hb_24211 : r < 24211 then
            if hb_23811 : r < 23811 then
              if hb_23611 : r < 23611 then
                if hb_23511 : r < 23511 then
                  exact ch234 r hr hodd (by omega) (by omega)
                else
                  exact ch235 r hr hodd (by omega) (by omega)
              else
                if hb_23711 : r < 23711 then
                  exact ch236 r hr hodd (by omega) (by omega)
                else
                  exact ch237 r hr hodd (by omega) (by omega)
            else
              if hb_24011 : r < 24011 then
                if hb_23911 : r < 23911 then
                  exact ch238 r hr hodd (by omega) (by omega)
                else
                  exact ch239 r hr hodd (by omega) (by omega)
              else
                if hb_24111 : r < 24111 then
                  exact ch240 r hr hodd (by omega) (by omega)
                else
                  exact ch241 r hr hodd (by omega) (by omega)
          else
            if hb_24611 : r < 24611 then
              if hb_24411 : r < 24411 then
                if hb_24311 : r < 24311 then
                  exact ch242 r hr hodd (by omega) (by omega)
                else
                  exact ch243 r hr hodd (by omega) (by omega)
              else
                if hb_24511 : r < 24511 then
                  exact ch244 r hr hodd (by omega) (by omega)
                else
                  exact ch245 r hr hodd (by omega) (by omega)
            else
              if hb_24811 : r < 24811 then
                if hb_24711 : r < 24711 then
                  exact ch246 r hr hodd (by omega) (by omega)
                else
                  exact ch247 r hr hodd (by omega) (by omega)
              else
                if hb_24911 : r < 24911 then
                  exact ch248 r hr hodd (by omega) (by omega)
                else
                  exact ch249 r hr hodd (by omega) (by omega)
