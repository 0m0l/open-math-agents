import OMAStatements.S_oeis_a365259

-- Reduction oeis-a365259.R5 of oeis-a365259
-- Credit: @MBimrose

namespace OMA.R_oeis_a365259_R5

open OMA.S_oeis_a365259 (Eligible)

/-- A position `n` is `p`-clean for a sequence `a` when the predecessor and every
forward-queued term landing on `n` are divisible by `p`. -/
private def Clean (a : ℕ → ℕ) (p n : ℕ) : Prop :=
  3 ≤ n ∧ p ∣ a (n - 1) ∧
    ∀ i, 2 ≤ i → i < n → i + a i = n → p ∣ a i

/-- H1: a greedy sequence exists and, for each prime `p`, it has at least `p`
distinct `p`-clean positions. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) ∧
    ∀ p : ℕ, p.Prime → ∃ S : Finset ℕ, p ≤ S.card ∧
      ∀ n ∈ S, Clean a p n

/-- H2: whenever a positive prime power `p^e` occurs in a greedy sequence, the
sequence has more than `p^(e+1) - 3` distinct `p`-clean positions. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p e i : ℕ, p.Prime → 0 < e → 0 < i → a i = p ^ e →
      ∃ S : Finset ℕ, p ^ (e + 1) < S.card + 3 ∧
        ∀ n ∈ S, Clean a p n

lemma greedy_inj {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · exact ((hmin j hj).1 : Eligible a j (a j)).2.1 i hi hij
  · have hi1 : i = 1 := by omega
    have hj2 : j = 2 := by omega
    rw [hi1, hj2, ha1, ha2]
    decide

lemma eligible_of_clean_prime {a : ℕ → ℕ} {p n : ℕ}
    (hp : p.Prime) (hmiss : ∀ i, 0 < i → a i ≠ p) (hc : Clean a p n) :
    Eligible a n p := by
  obtain ⟨h3, hprev, hqueue⟩ := hc
  refine ⟨hp.pos, ?_, ?_, ?_⟩
  · intro i hi _ heq
    exact hmiss i hi heq
  · have hd : p ∣ Nat.gcd (a (n - 1)) p := Nat.dvd_gcd hprev dvd_rfl
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp.pos) hd)
  · intro i hi hin hs
    have hd : p ∣ Nat.gcd (a i) p := Nat.dvd_gcd (hqueue i hi hin hs) dvd_rfl
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp.pos) hd)

lemma clean_value_lt_of_missing {a : ℕ → ℕ}
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p n : ℕ} (hp : p.Prime) (hmiss : ∀ i, 0 < i → a i ≠ p)
    (hc : Clean a p n) : a n < p := by
  have h3 := hc.1
  have hel := eligible_of_clean_prime hp hmiss hc
  have hle : a n ≤ p := (hmin n h3).2 hel
  have hne : a n ≠ p := hmiss n (by omega)
  omega

lemma clean_card_le_pred {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p : ℕ} (hp : p.Prime) (hmiss : ∀ i, 0 < i → a i ≠ p)
    (S : Finset ℕ) (hS : ∀ n ∈ S, Clean a p n) :
    S.card ≤ p - 1 := by
  classical
  have hmaps : Set.MapsTo a (S : Set ℕ) (↑(Finset.Icc 1 (p - 1)) : Set ℕ) := by
    intro n hn
    have hc : Clean a p n := hS n hn
    have hpos : 0 < a n := ((hmin n hc.1).1 : Eligible a n (a n)).1
    have hlt : a n < p := clean_value_lt_of_missing hmin hp hmiss hc
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
  have hinjOn : (S : Set ℕ).InjOn a := by
    intro x hx y hy hxy
    by_contra hne
    have hxpos : 0 < x := by have := (hS x hx).1; omega
    have hypos : 0 < y := by have := (hS y hy).1; omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (greedy_inj ha1 ha2 hmin hxpos hlt) hxy
    · exact (greedy_inj ha1 ha2 hmin hypos hgt) hxy.symm
  have hcard : S.card ≤ (Finset.Icc 1 (p - 1)).card :=
    Finset.card_le_card_of_injOn a hmaps hinjOn
  have hp2 : 2 ≤ p := hp.two_le
  simpa [Nat.card_Icc] using hcard

lemma prime_occurs_of_clean_card {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, Clean a p n) (hcard : p ≤ S.card) :
    ∃ i, 0 < i ∧ a i = p := by
  by_contra hcon
  have hmiss : ∀ i, 0 < i → a i ≠ p := by
    intro i hi heq
    exact hcon ⟨i, hi, heq⟩
  have hle : S.card ≤ p - 1 := clean_card_le_pred ha1 ha2 hmin hp hmiss S hS
  have hp2 : 2 ≤ p := hp.two_le
  omega

lemma p_dvd_pow {p k : ℕ} (hk : 0 < k) : p ∣ p ^ k := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨p ^ (k - 1), ?_⟩
  have hpow : p ^ k = p ^ (k - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  rw [hpow, mul_comm]

lemma eligible_of_clean_pow {a : ℕ → ℕ} {p k n : ℕ}
    (hp : p.Prime) (hk : 0 < k)
    (hmiss : ∀ i, 0 < i → a i ≠ p ^ k) (hc : Clean a p n) :
    Eligible a n (p ^ k) := by
  obtain ⟨h3, hprev, hqueue⟩ := hc
  have hpkpos : 0 < p ^ k := pow_pos hp.pos k
  have hpdiv : p ∣ p ^ k := p_dvd_pow hk
  refine ⟨hpkpos, ?_, ?_, ?_⟩
  · intro i hi _ heq
    exact hmiss i hi heq
  · have hd : p ∣ Nat.gcd (a (n - 1)) (p ^ k) := Nat.dvd_gcd hprev hpdiv
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpkpos) hd)
  · intro i hi hin hs
    have hd : p ∣ Nat.gcd (a i) (p ^ k) := Nat.dvd_gcd (hqueue i hi hin hs) hpdiv
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpkpos) hd)

lemma clean_pow_value_bounds_of_missing {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p k n : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hmiss : ∀ i, 0 < i → a i ≠ p ^ k) (hc : Clean a p n) :
    3 ≤ a n ∧ a n < p ^ k := by
  have hn3 : 3 ≤ n := hc.1
  have hel := eligible_of_clean_pow hp hk hmiss hc
  have hpos : 0 < a n := ((hmin n hn3).1 : Eligible a n (a n)).1
  have hle : a n ≤ p ^ k := (hmin n hn3).2 hel
  have hne : a n ≠ p ^ k := hmiss n (by omega)
  have hne1 : a n ≠ 1 := by
    intro h1
    have ha : a 1 = a n := by rw [ha1, h1]
    exact (greedy_inj ha1 ha2 hmin (i := 1) (j := n) (by norm_num) (by omega)) ha
  have hne2 : a n ≠ 2 := by
    intro h2
    have ha : a 2 = a n := by rw [ha2, h2]
    exact (greedy_inj ha1 ha2 hmin (i := 2) (j := n) (by norm_num) (by omega)) ha
  omega

lemma window_card_le_pow_sub_three {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p k : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k)
    (hmiss : ∀ i, 0 < i → a i ≠ p ^ k)
    (S : Finset ℕ) (hS : ∀ n ∈ S, Clean a p n) :
    S.card ≤ p ^ k - 3 := by
  classical
  have hk : 0 < k := by omega
  have hpk4 : 4 ≤ p ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  have hmaps : Set.MapsTo a (S : Set ℕ) (↑(Finset.Icc 3 (p ^ k - 1)) : Set ℕ) := by
    intro n hn
    have hb := clean_pow_value_bounds_of_missing ha1 ha2 hmin hp hk hmiss (hS n hn)
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hb.1, by omega⟩)
  have hinjOn : (S : Set ℕ).InjOn a := by
    intro x hx y hy hxy
    by_contra hne
    have hxpos : 0 < x := by have := (hS x hx).1; omega
    have hypos : 0 < y := by have := (hS y hy).1; omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (greedy_inj ha1 ha2 hmin hxpos hlt) hxy
    · exact (greedy_inj ha1 ha2 hmin hypos hgt) hxy.symm
  have hcard : S.card ≤ (Finset.Icc 3 (p ^ k - 1)).card :=
    Finset.card_le_card_of_injOn a hmaps hinjOn
  have hcardIcc : (Finset.Icc 3 (p ^ k - 1)).card = p ^ k - 3 := by
    rw [Nat.card_Icc]
    omega
  omega

lemma pow_occurs_of_window_card {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    {p k : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k)
    (S : Finset ℕ) (hS : ∀ n ∈ S, Clean a p n)
    (hgt : p ^ k < S.card + 3) :
    ∃ i, 0 < i ∧ a i = p ^ k := by
  by_contra hcon
  have hmiss : ∀ i, 0 < i → a i ≠ p ^ k := by
    intro i hi heq
    exact hcon ⟨i, hi, heq⟩
  have hle : S.card ≤ p ^ k - 3 :=
    window_card_le_pow_sub_three ha1 ha2 hmin hp hk2 hmiss S hS
  have hpk4 : 4 ≤ p ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  omega

lemma next_power_occurs {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    (h2 : H2)
    {p e i : ℕ} (hp : p.Prime) (he : 0 < e) (hi : 0 < i)
    (hval : a i = p ^ e) :
    ∃ j, 0 < j ∧ a j = p ^ (e + 1) := by
  obtain ⟨S, hcard, hS⟩ := h2 a ha1 ha2 hmin p e i hp he hi hval
  exact pow_occurs_of_window_card ha1 ha2 hmin hp (by omega) S hS hcard

lemma all_prime_powers_occur {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    (h2 : H2)
    (hprime : ∀ p : ℕ, p.Prime → ∃ i, 0 < i ∧ a i = p) :
    ∀ p : ℕ, p.Prime → ∀ t : ℕ, ∃ i, 0 < i ∧ a i = p ^ (t + 1) := by
  intro p hp t
  induction t with
  | zero =>
      obtain ⟨i, hi, hval⟩ := hprime p hp
      exact ⟨i, hi, by simpa using hval⟩
  | succ t ih =>
      obtain ⟨i, hi, hval⟩ := ih
      obtain ⟨j, hj, hvalj⟩ :=
        next_power_occurs ha1 ha2 hmin h2 hp (e := t + 1) (by omega) hi hval
      exact ⟨j, hj, by simpa [Nat.add_assoc] using hvalj⟩

lemma positive_occurs_of_clean_bound {a : ℕ → ℕ}
    (ha1 : a 1 = 1) (ha2 : a 2 = 2)
    (hmin : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n))
    (h2 : H2)
    (hpow : ∀ p : ℕ, p.Prime → ∀ t : ℕ, ∃ i, 0 < i ∧ a i = p ^ (t + 1))
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    ∃ i, 0 < i ∧ a i = m := by
  classical
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨i, hi, hval⟩ := hpow p hp (m + 1)
  obtain ⟨S, hcard, hS⟩ := h2 a ha1 ha2 hmin p (m + 2) i hp (by omega) hi hval
  have hbig : m < S.card := by
    have hlt : m + 3 < 2 ^ (m + 3) := Nat.lt_two_pow_self
    have hle : 2 ^ (m + 3) ≤ p ^ (m + 3) :=
      Nat.pow_le_pow_left hp.two_le (m + 3)
    have hcard' : p ^ (m + 3) < S.card + 3 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcard
    omega
  by_contra hcon
  have hmiss : ∀ j, 0 < j → a j ≠ m := by
    intro j hj heq
    exact hcon ⟨j, hj, heq⟩
  have hm_eligible : ∀ n ∈ S, Eligible a n m := by
    intro n hn
    have hc : Clean a p n := hS n hn
    obtain ⟨h3, hprev, hqueue⟩ := hc
    have hpd : p ∣ m := hpm
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro j hj _ heq
      exact hmiss j hj heq
    · have hd : p ∣ Nat.gcd (a (n - 1)) m := Nat.dvd_gcd hprev hpd
      exact lt_of_lt_of_le hp.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm) hd)
    · intro j hj hjn hs
      have hd : p ∣ Nat.gcd (a j) m := Nat.dvd_gcd (hqueue j hj hjn hs) hpd
      exact lt_of_lt_of_le hp.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm) hd)
  have hmaps : Set.MapsTo a (S : Set ℕ) (↑(Finset.Icc 1 m) : Set ℕ) := by
    intro n hn
    have hel := hm_eligible n hn
    have hpos : 0 < a n := ((hmin n (hS n hn).1).1 : Eligible a n (a n)).1
    have hle : a n ≤ m := (hmin n (hS n hn).1).2 hel
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
  have hinjOn : (S : Set ℕ).InjOn a := by
    intro x hx y hy hxy
    by_contra hne
    have hxpos : 0 < x := by have := (hS x hx).1; omega
    have hypos : 0 < y := by have := (hS y hy).1; omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (greedy_inj ha1 ha2 hmin hxpos hlt) hxy
    · exact (greedy_inj ha1 ha2 hmin hypos hgt) hxy.symm
  have hcardS : S.card ≤ (Finset.Icc 1 m).card :=
    Finset.card_le_card_of_injOn a hmaps hinjOn
  have hcardIcc : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365259.main := by
  intro h1 h2
  rcases h1 with ⟨a, ha1, ha2, hmin, hclean⟩
  have hprime : ∀ p : ℕ, p.Prime → ∃ i, 0 < i ∧ a i = p := by
    intro p hp
    obtain ⟨S, hcard, hS⟩ := hclean p hp
    exact prime_occurs_of_clean_card ha1 ha2 hmin hp S hS hcard
  have hpow := all_prime_powers_occur ha1 ha2 hmin h2 hprime
  have hall : ∀ m, 0 < m → ∃ i, 0 < i ∧ a i = m := by
    intro m hm
    by_cases hm1 : m = 1
    · exact ⟨1, by norm_num, by rw [hm1]; exact ha1⟩
    · exact positive_occurs_of_clean_bound ha1 ha2 hmin h2 hpow hm hm1
  refine ⟨a, ha1, ha2, hmin, ?_⟩
  intro m hm
  obtain ⟨i, hi, hval⟩ := hall m hm
  refine ⟨i, ⟨hi, hval⟩, ?_⟩
  intro j hj
  rcases lt_trichotomy j i with hlt | heq | hgt
  · have hne := greedy_inj ha1 ha2 hmin hj.1 hlt
    exact absurd (by rw [hj.2, hval]) hne
  · exact heq
  · have hne := greedy_inj ha1 ha2 hmin hi hgt
    exact absurd (by rw [hval, hj.2]) hne

end OMA.R_oeis_a365259_R5
