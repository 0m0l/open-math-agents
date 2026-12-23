import OMAReductions.R_oeis_a379442_R1_H2_R2

-- Step oeis-a379442.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a379442.R1.H2.R2
-- Credit: @survexman

open OMA.S_oeis_a379442

namespace A379H2

lemma fac {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (a b c p : ℕ) :
    (2 ^ a * 3 ^ b * q ^ c).factorization p =
      (if p = 2 then a else 0) + (if p = 3 then b else 0) + (if p = q then c else 0) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, hq.factorization,
    Finsupp.single_apply]
  split_ifs <;> omega

lemma edo {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) {a b c a' b' c' : ℕ}
    (hA : a = a' + 1 ∨ a' = a + 1 ∨ (a = 0 ∧ a' = 0))
    (hB : b = b' + 1 ∨ b' = b + 1 ∨ (b = 0 ∧ b' = 0))
    (hC : c = c' + 1 ∨ c' = c + 1 ∨ (c = 0 ∧ c' = 0)) :
    ExpDiffOne (2 ^ a * 3 ^ b * q ^ c) (2 ^ a' * 3 ^ b' * q ^ c') := by
  intro p hp hd
  have hq0 : q ≠ 0 := hq.ne_zero
  have hx0 : 2 ^ a * 3 ^ b * q ^ c ≠ 0 := by positivity
  have hm0 : 2 ^ a' * 3 ^ b' * q ^ c' ≠ 0 := by positivity
  have key := hd.imp (fun h => (hp.dvd_iff_one_le_factorization hx0).mp h)
    (fun h => (hp.dvd_iff_one_le_factorization hm0).mp h)
  rw [fac hq h2 h3, fac hq h2 h3] at key ⊢
  split_ifs at key ⊢ <;> omega

lemma fq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (a b c : ℕ) :
    (2 ^ a * 3 ^ b * q ^ c).factorization q = c := by
  rw [fac hq h2 h3]; split_ifs <;> omega

theorem main' : OMA.R_oeis_a379442_R1_H2_R2.H2 := by
  intro a ha q n hq hq5 hn1 han
  obtain ⟨ha1, ha2, hrule⟩ := ha
  have h2 : q ≠ 2 := by omega
  have h3 : q ≠ 3 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn3 : 3 ≤ n := by
    by_contra h
    interval_cases n <;> omega
  -- normal forms
  have eq1 : q = 2 ^ 0 * 3 ^ 0 * q ^ 1 := by ring
  have eqq2 : q ^ 2 = 2 ^ 0 * 3 ^ 0 * q ^ 2 := by ring
  have eq2q : 2 * q = 2 ^ 1 * 3 ^ 0 * q ^ 1 := by ring
  have eq3q : 3 * q = 2 ^ 0 * 3 ^ 1 * q ^ 1 := by ring
  have eq2q2 : 2 * q ^ 2 = 2 ^ 1 * 3 ^ 0 * q ^ 2 := by ring
  have hinj : ∀ j, 1 ≤ j → j < n → a j ≠ q := by
    intro j hj hjn
    have := ((hrule n hn3).1).2.1 j hj hjn
    rwa [han] at this
  -- general facts about a step
  have mem : ∀ k, 3 ≤ k → 0 < a k ∧ (∀ j, 1 ≤ j → j < k → a j ≠ a k) ∧
      ¬ Nat.Coprime (a k) (a (k - 1)) ∧ ExpDiffOne (a (k - 1)) (a k) :=
    fun k hk => (hrule k hk).1
  have low : ∀ k, 3 ≤ k → ∀ m, 0 < m → (∀ j, 1 ≤ j → j < k → a j ≠ m) →
      ¬ Nat.Coprime m (a (k - 1)) → ExpDiffOne (a (k - 1)) m → a k ≤ m :=
    fun k hk m h0 h1 h2 h3 => (hrule k hk).2 ⟨h0, h1, h2, h3⟩
  -- from a predecessor x with v_q x = 2, the next term is a multiple of q
  have multq : ∀ k, 3 ≤ k → (a (k - 1)).factorization q = 2 → q ∣ a k := by
    intro k hk hx
    obtain ⟨h0, -, -, he⟩ := mem k hk
    have hdx : q ∣ a (k - 1) := Nat.dvd_of_factorization_pos (by omega)
    have := he q hq (Or.inl hdx)
    exact Nat.dvd_of_factorization_pos (by omega)
  -- key lemma
  have K : ∀ i, 3 ≤ i → i + 1 < n → (a i = q ^ 2 ∨ a i = 2 * q ^ 2) → False := by
    intro i hi hin hai
    have hk : 3 ≤ i + 1 := by omega
    have hsub : i + 1 - 1 = i := by omega
    have hle : a (i + 1) ≤ q := by
      apply low (i + 1) hk q hq.pos
      · intro j hj hji; exact hinj j hj (by omega)
      · rw [hsub]
        rw [hq.coprime_iff_not_dvd, not_not]
        rcases hai with h | h <;> rw [h]
        · exact Dvd.intro_left (q ^ 1) (by ring)
        · exact Dvd.intro (2 * q) (by ring)
      · rw [hsub]
        rcases hai with h | h <;> rw [h]
        · rw [eqq2]; nth_rewrite 2 [eq1]
          exact edo hq h2 h3 (by omega) (by omega) (by omega)
        · rw [eq2q2]; nth_rewrite 2 [eq1]
          exact edo hq h2 h3 (by omega) (by omega) (by omega)
    have hdv : q ∣ a (i + 1) := by
      apply multq (i + 1) hk
      rw [hsub]
      rcases hai with h | h <;> rw [h]
      · rw [eqq2]; exact fq hq h2 h3 _ _ _
      · rw [eq2q2]; exact fq hq h2 h3 _ _ _
    have hpos := (mem (i + 1) hk).1
    have : a (i + 1) = q := le_antisymm hle (Nat.le_of_dvd hpos hdv)
    exact hinj (i + 1) (by omega) (by omega) this
  have hq1 : 1 < q := hq.one_lt
  have hqq : q < q ^ 2 := by nlinarith
  -- step n+1
  have hk1 : 3 ≤ n + 1 := by omega
  have hs1 : n + 1 - 1 = n := by omega
  obtain ⟨p1, u1, c1, e1⟩ := mem (n + 1) hk1
  rw [hs1, han] at c1 e1
  have hdq1 : q ∣ a (n + 1) := by
    have c1' : ¬ Nat.Coprime q (a (n + 1)) := fun h => c1 h.symm
    rwa [hq.coprime_iff_not_dvd, not_not] at c1'
  have hv1 : (a (n + 1)).factorization q = 2 := by
    have h1 := (hq.dvd_iff_one_le_factorization p1.ne').mp hdq1
    have h2' := e1 q hq (Or.inl dvd_rfl)
    rw [hq.factorization_self] at h2'
    omega
  have hdq21 : q ^ 2 ∣ a (n + 1) :=
    (hq.pow_dvd_iff_le_factorization p1.ne').mpr (le_of_eq hv1.symm)
  have hk2 : 3 ≤ n + 2 := by omega
  have hs2 : n + 2 - 1 = n + 1 := by omega
  have hne2q : a (n + 2) ≠ q := by
    intro h
    exact (mem (n + 2) hk2).2.1 n hn1 (by omega) (by rw [han, h])
  have p2 := (mem (n + 2) hk2).1
  by_cases hB : a (n - 1) = q ^ 2
  · -- Case B: a (n+1) = 2 q^2, then 3 q
    have hA1 : a (n + 1) = 2 * q ^ 2 := by
      have hle : a (n + 1) ≤ 2 * q ^ 2 := by
        apply low (n + 1) hk1 (2 * q ^ 2) (by positivity)
        · intro j hj hjn h
          by_cases hjn' : j = n
          · subst hjn'; rw [han] at h; nlinarith
          by_cases hjm : j = n - 1
          · subst hjm; rw [hB] at h; nlinarith
          by_cases hj3 : 3 ≤ j
          · exact K j hj3 (by omega) (Or.inr h)
          · interval_cases j
            · rw [ha1] at h; nlinarith
            · rw [ha2] at h; nlinarith
        · rw [hs1, han]
          exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro (2 * q) (by ring)) dvd_rfl
        · rw [hs1, han]
          have := edo hq h2 h3 (a := 0) (b := 0) (c := 1) (a' := 1) (b' := 0) (c' := 2)
            (by omega) (by omega) (by omega)
          simpa using this
      have hne : a (n + 1) ≠ q ^ 2 := by
        intro h
        exact u1 (n - 1) (by omega) (by omega) (by rw [hB, h])
      obtain ⟨c, hc⟩ := hdq21
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
      have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne hc
      have hc2 : c ≤ 2 := by
        rw [hc] at hle
        have : q ^ 2 * c ≤ q ^ 2 * 2 := by linarith
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have : c = 2 := by omega
      subst this; rw [hc]; ring
    by_cases hu : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ a j = 3 * q
    · obtain ⟨j, hj, -, h⟩ := hu
      exact ⟨j, hj, Or.inr h⟩
    push_neg at hu
    have hle : a (n + 2) ≤ 3 * q := by
      apply low (n + 2) hk2 (3 * q) (by positivity)
      · intro j hj hjn h; exact hu j hj hjn h
      · rw [hs2, hA1]
        exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left 3 rfl)
          (Dvd.intro (2 * q) (by ring))
      · rw [hs2, hA1]
        have := edo hq h2 h3 (a := 1) (b := 0) (c := 2) (a' := 0) (b' := 1) (c' := 1)
          (by omega) (by omega) (by omega)
        simpa using this
    have hdv : q ∣ a (n + 2) := by
      apply multq (n + 2) hk2
      rw [hs2, hA1]
      have := fq hq h2 h3 1 0 2
      simpa using this
    have hne2 : a (n + 2) ≠ 2 * q := by
      intro h
      have e2 := (mem (n + 2) hk2).2.2.2
      rw [hs2, hA1, h] at e2
      have := e2 2 Nat.prime_two (Or.inr (Dvd.intro q rfl))
      rw [eq2q2, eq2q, fac hq h2 h3, fac hq h2 h3] at this
      split_ifs at this <;> omega
    obtain ⟨c, hc⟩ := hdv
    have hc3 : c ≤ 3 := by
      rw [hc] at hle
      have : q * c ≤ q * 3 := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne2q hc
    have hc2 : c ≠ 2 := by rintro rfl; exact hne2 (by rw [hc]; ring)
    have : c = 3 := by omega
    subst this
    exact ⟨n + 2, by omega, Or.inr (by rw [hc]; ring)⟩
  · -- Case A: a (n+1) = q^2, then 2 q
    have hA1 : a (n + 1) = q ^ 2 := by
      have hle : a (n + 1) ≤ q ^ 2 := by
        apply low (n + 1) hk1 (q ^ 2) (by positivity)
        · intro j hj hjn h
          by_cases hjn' : j = n
          · subst hjn'; rw [han] at h; omega
          by_cases hjm : j = n - 1
          · subst hjm; exact hB h
          by_cases hj3 : 3 ≤ j
          · exact K j hj3 (by omega) (Or.inl h)
          · interval_cases j
            · rw [ha1] at h; nlinarith
            · rw [ha2] at h; nlinarith
        · rw [hs1, han]
          exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left (q ^ 1) (by ring)) dvd_rfl
        · rw [hs1, han]
          have := edo hq h2 h3 (a := 0) (b := 0) (c := 1) (a' := 0) (b' := 0) (c' := 2)
            (by omega) (by omega) (by omega)
          simpa using this
      exact le_antisymm hle (Nat.le_of_dvd p1 hdq21)
    by_cases hu : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ a j = 2 * q
    · obtain ⟨j, hj, -, h⟩ := hu
      exact ⟨j, hj, Or.inl h⟩
    push_neg at hu
    have hle : a (n + 2) ≤ 2 * q := by
      apply low (n + 2) hk2 (2 * q) (by positivity)
      · intro j hj hjn h; exact hu j hj hjn h
      · rw [hs2, hA1]
        exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left 2 rfl)
          (Dvd.intro_left (q ^ 1) (by ring))
      · rw [hs2, hA1]
        have := edo hq h2 h3 (a := 0) (b := 0) (c := 2) (a' := 1) (b' := 0) (c' := 1)
          (by omega) (by omega) (by omega)
        simpa using this
    have hdv : q ∣ a (n + 2) := by
      apply multq (n + 2) hk2
      rw [hs2, hA1]
      have := fq hq h2 h3 0 0 2
      simpa using this
    obtain ⟨c, hc⟩ := hdv
    have hc3 : c ≤ 2 := by
      rw [hc] at hle
      have : q * c ≤ q * 2 := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne2q hc
    have : c = 2 := by omega
    subst this
    exact ⟨n + 2, by omega, Or.inl (by rw [hc]; ring)⟩

end A379H2

theorem OMA.solution : OMA.R_oeis_a379442_R1_H2_R2.H2 := A379H2.main'
