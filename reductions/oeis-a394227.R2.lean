import OMAStatements.S_oeis_a394227
import Mathlib

/-!
# Constructive 2-Adic Stem Automaton, 3-Adic LTE Periodicity & Resonance Bridge for `oeis-a394227`

Root-level structural reduction (`R2`) of Giedrius Alkauskas's Spacious Integers Conjecture
(`OEIS A394227`): infinitely many positive integers have decimal digits in `{2, 3, 6}` and are
divisible by the product of their digits.

## Proved Theorems (`0 sorryAx`)

1. **Subalphabet `{2, 6}` No-Go Theorem (`subalphabet_26_no_go`) & Mod-`9` Epure Law
   (`ofDigits_mod9_epure`):**
   No `{2, 6}`-integer of length `≥ 2` is divisible by its digit product.
2. **Constructive 3-Step `2`-Adic Stem Growth Automaton (`stem_step_add_three` &
   `exists_two_adic_stem_with_threes`):**
   Every nonempty `{2, 3, 6}`-stem `s` with `2 ^ s.length ∣ ofDigits 10 s` extends in at most `3`
   digits (`[3]`, `[2, 3]`, `[2, 2, 3]`, or `[6, 2, 3]`) to a `{2, 3, 6}`-stem `s'` satisfying
   `2 ^ s'.length ∣ ofDigits 10 s'` and `s'.count 3 = s.count 3 + 1`. By induction, arbitrarily
   large free `2`-adic budgets `B ≤ s.count 3` exist constructively with `s.length ≤ 3 * B + 1`.
3. **3-Adic Lifting-the-Exponent (`LTE`) Cap Periodicity (`three_pow_add_two_dvd_ten_pow_three_pow_sub_one`):**
   For every `m : ℕ`, `3 ^ (m + 2) ∣ 10 ^ (3 ^ m) - 1`.
4. **Unconditional Qubit-Conservation Resonance Bridge (`spacious_of_balanced_stem_cap`):**
   Any nonempty `(stem, cap)` over `{2, 3, 6}` with `cap.count 2 + cap.count 6 = stem.count 3`,
   `2 ^ stem.length ∣ ofDigits 10 stem`, and
   `3 ^ (cap.length + stem.count 6 + cap.count 6) ∣ ofDigits 10 (stem ++ cap)` is a term of `A394227`.
-/

namespace OMA.R_oeis_a394227_R2

/-- Exact digit-count partition for `{2, 3, 6}` lists. -/
lemma count_partition_236 (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.count 2 + ds.count 3 + ds.count 6 = ds.length := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl' : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hih := ih htl'
    simp only [List.length_cons]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      omega

/-- Prime-power factorization of `ds.prod` over `{2, 3, 6}`. -/
lemma fock_prod_factorization (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.prod = 2 ^ (ds.count 2 + ds.count 6) * 3 ^ (ds.count 3 + ds.count 6) := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    rw [List.prod_cons, ih htl]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3)]
      have he : (tl.count 2 + 1) + tl.count 6 = (tl.count 2 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]; ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      have he : (tl.count 3 + 1) + tl.count 6 = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]; ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      have he2 : tl.count 2 + (tl.count 6 + 1) = (tl.count 2 + tl.count 6) + 1 := by omega
      have he3 : tl.count 3 + (tl.count 6 + 1) = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he2, he3, pow_succ, pow_succ]; ring

/-- Mod-9 Epure conservation law. -/
lemma ofDigits_mod9_epure (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    Nat.ofDigits 10 ds % 9 = (2 * ds.count 2 + 3 * ds.count 3 + 6 * ds.count 6) % 9 := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hih := ih htl
    have hstep : Nat.ofDigits 10 (d :: tl) = d + 10 * Nat.ofDigits 10 tl := rfl
    rw [hstep]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6)]; omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]; omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]; omega

/-- Subalphabet `{2, 6}` No-Go Theorem (`length ≥ 2`). -/
theorem subalphabet_26_no_go (ds : List ℕ)
    (hlen : 2 ≤ ds.length)
    (hmem26 : ∀ d ∈ ds, d = 2 ∨ d = 6) :
    ¬ OMA.S_oeis_a394227.T (Nat.ofDigits 10 ds) := by
  intro hT
  have hmem236 : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rcases hmem26 d hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hc3 : ds.count 3 = 0 := by
    rw [List.count_eq_zero]
    intro h3
    rcases hmem26 3 h3 with h | h <;> omega
  have hpart := count_partition_236 ds hmem236
  have h26len : ds.count 2 + ds.count 6 = ds.length := by omega
  have hbd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    rcases hmem26 d hd with rfl | rfl <;> norm_num
  have hlast_ne : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    have hm : ds.getLast h ∈ ds := List.getLast_mem h
    rcases hmem26 _ hm with heq | heq <;> omega
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds) = ds :=
    Nat.digits_ofDigits 10 (by norm_num) ds hbd hlast_ne
  rcases hT with ⟨_, _, hdvd⟩
  rw [hdig, fock_prod_factorization ds hmem236, h26len] at hdvd
  have h4dvd2 : 4 ∣ 2 ^ ds.length := by
    obtain ⟨k, hk⟩ : ∃ k, ds.length = k + 2 := ⟨ds.length - 2, by omega⟩
    rw [hk, pow_add]
    exact dvd_mul_left 4 (2 ^ k)
  have h4dvd_val : 4 ∣ Nat.ofDigits 10 ds :=
    dvd_trans (dvd_mul_of_dvd_left h4dvd2 _) hdvd
  match ds, hlen with
  | d0 :: d1 :: rest, _ =>
    have hd0 : d0 = 2 ∨ d0 = 6 := hmem26 d0 List.mem_cons_self
    have hd1 : d1 = 2 ∨ d1 = 6 := hmem26 d1 (List.mem_cons_of_mem d0 List.mem_cons_self)
    have hval : Nat.ofDigits 10 (d0 :: d1 :: rest) = d0 + 10 * (d1 + 10 * Nat.ofDigits 10 rest) := rfl
    rw [hval] at h4dvd_val
    have hmod : (d0 + 10 * (d1 + 10 * Nat.ofDigits 10 rest)) % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd h4dvd_val
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> omega

/-! ### Section 2: Constructive 3-Step `2`-Adic Stem Growth Automaton -/

lemma five_pow_odd (k : ℕ) : 5 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- Constructive 3-Step `2`-Adic Stem Step: every nonempty `{2, 3, 6}`-stem `s` divisible by
    `2 ^ s.length` extends in `≤ 3` digits to a `{2, 3, 6}`-stem `s'` divisible by `2 ^ s'.length`
    with `s'.count 3 = s.count 3 + 1`. -/
theorem stem_step_add_three (s : List ℕ) (_hne : s ≠ [])
    (hmem : ∀ d ∈ s, d = 2 ∨ d = 3 ∨ d = 6)
    (hdvd : 2 ^ s.length ∣ Nat.ofDigits 10 s) :
    ∃ s' : List ℕ, s' ≠ [] ∧
      (∀ d ∈ s', d = 2 ∨ d = 3 ∨ d = 6) ∧
      2 ^ s'.length ∣ Nat.ofDigits 10 s' ∧
      s'.length ≤ s.length + 3 ∧
      s'.count 3 = s.count 3 + 1 := by
  set k := s.length
  obtain ⟨q, hq⟩ := hdvd
  have h10k : (10 : ℕ) ^ k = 2 ^ k * 5 ^ k := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have h5k_odd : 5 ^ k % 2 = 1 := five_pow_odd k
  by_cases hq_odd : q % 2 = 1
  · refine ⟨s ++ [3], by simp, ?_, ?_, by simp; omega, by simp⟩
    · intro d hd
      rw [List.mem_append, List.mem_singleton] at hd
      rcases hd with hs | rfl
      · exact hmem d hs
      · exact Or.inr (Or.inl rfl)
    · rw [List.length_append, List.length_singleton, Nat.ofDigits_append]
      change 2 ^ (k + 1) ∣ Nat.ofDigits 10 s + 10 ^ k * Nat.ofDigits 10 [3]
      have hd3 : Nat.ofDigits 10 [3] = 3 := rfl
      rw [hd3, hq, h10k, pow_succ]
      have heven : 2 ∣ q + 5 ^ k * 3 := by omega
      rcases heven with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc
        2 ^ k * q + 2 ^ k * 5 ^ k * 3 = 2 ^ k * (q + 5 ^ k * 3) := by ring
        _ = 2 ^ k * (2 * m) := by rw [hm]
        _ = 2 ^ k * 2 * m := by ring
  · have hq_even : q % 2 = 0 := by omega
    set r := q / 2
    have hqr : q = 2 * r := by omega
    by_cases hr_even : (r + 5 ^ k) % 2 = 1
    · refine ⟨s ++ [2, 3], by simp, ?_, ?_, by simp; omega, ?_⟩
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hs | ht
        · exact hmem d hs
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [List.length_append, Nat.ofDigits_append]
        change 2 ^ (k + 2) ∣ Nat.ofDigits 10 s + 10 ^ k * Nat.ofDigits 10 [2, 3]
        have hd23 : Nat.ofDigits 10 [2, 3] = 32 := rfl
        rw [hd23, hq, hqr, h10k]
        have heven4 : 2 ∣ (r + 5 ^ k) + 15 * 5 ^ k := by omega
        rcases heven4 with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        calc
          2 ^ k * (2 * r) + 2 ^ k * 5 ^ k * 32
              = 2 ^ k * 2 * ((r + 5 ^ k) + 15 * 5 ^ k) := by ring
          _ = 2 ^ k * 2 * (2 * m) := by rw [hm]
          _ = 2 ^ (k + 2) * m := by rw [pow_add]; norm_num; ring
      · simp [List.count_append]
    · set u := (r + 5 ^ k) / 2
      have hru : r + 5 ^ k = 2 * u := by omega
      have h5k1_odd : 5 ^ (k + 1) % 2 = 1 := five_pow_odd (k + 1)
      by_cases hu_par : (u + 5 ^ (k + 1)) % 2 = 1
      · refine ⟨s ++ [2, 2, 3], by simp, ?_, ?_, by simp [k], ?_⟩
        · intro d hd
          rw [List.mem_append] at hd
          rcases hd with hs | ht
          · exact hmem d hs
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · rw [List.length_append, Nat.ofDigits_append]
          change 2 ^ (k + 3) ∣ Nat.ofDigits 10 s + 10 ^ k * Nat.ofDigits 10 [2, 2, 3]
          have hd223 : Nat.ofDigits 10 [2, 2, 3] = 322 := rfl
          rw [hd223, hq, hqr, h10k]
          have h5s : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
          have heven : 2 ∣ (u + 5 * 5 ^ k) + 75 * 5 ^ k := by
            rw [← h5s] at *; omega
          rcases heven with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          have hlin : 2 * r + 322 * 5 ^ k = 4 * ((u + 5 * 5 ^ k) + 75 * 5 ^ k) := by omega
          calc
            2 ^ k * (2 * r) + 2 ^ k * 5 ^ k * 322
                = 2 ^ k * (2 * r + 322 * 5 ^ k) := by ring
            _ = 2 ^ k * (4 * (2 * m)) := by rw [hlin, hm]
            _ = 2 ^ (k + 3) * m := by rw [pow_add]; norm_num; ring
        · simp [List.count_append]
      · refine ⟨s ++ [6, 2, 3], by simp, ?_, ?_, by simp [k], ?_⟩
        · intro d hd
          rw [List.mem_append] at hd
          rcases hd with hs | ht
          · exact hmem d hs
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · rw [List.length_append, Nat.ofDigits_append]
          change 2 ^ (k + 3) ∣ Nat.ofDigits 10 s + 10 ^ k * Nat.ofDigits 10 [6, 2, 3]
          have hd623 : Nat.ofDigits 10 [6, 2, 3] = 326 := rfl
          rw [hd623, hq, hqr, h10k]
          have h5s : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
          have heven : 2 ∣ (u + 5 * 5 ^ k) + 76 * 5 ^ k := by
            rw [← h5s] at *; omega
          rcases heven with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          have hlin : 2 * r + 326 * 5 ^ k = 4 * ((u + 5 * 5 ^ k) + 76 * 5 ^ k) := by omega
          calc
            2 ^ k * (2 * r) + 2 ^ k * 5 ^ k * 326
                = 2 ^ k * (2 * r + 326 * 5 ^ k) := by ring
            _ = 2 ^ k * (4 * (2 * m)) := by rw [hlin, hm]
            _ = 2 ^ (k + 3) * m := by rw [pow_add]; norm_num; ring
        · simp [List.count_append]

/-- Unconditional Existence of Arbitrarily-Many-Threes `2`-Adic Stems: for every `B : ℕ`, there
    exists a nonempty `{2, 3, 6}`-stem `s` with `2 ^ s.length ∣ ofDigits 10 s`,
    `s.length ≤ 3 * B + 1`, and `B ≤ s.count 3`. -/
theorem exists_two_adic_stem_with_threes (B : ℕ) :
    ∃ s : List ℕ, s ≠ [] ∧
      (∀ d ∈ s, d = 2 ∨ d = 3 ∨ d = 6) ∧
      2 ^ s.length ∣ Nat.ofDigits 10 s ∧
      s.length ≤ 3 * B + 1 ∧
      B ≤ s.count 3 := by
  induction B with
  | zero =>
    refine ⟨[2], by simp, ?_, by decide, by simp, by simp⟩
    intro d hd; simp only [List.mem_singleton] at hd; exact Or.inl hd
  | succ B ih =>
    rcases ih with ⟨s, hne, hmem, hdvd, hlen, hcnt⟩
    obtain ⟨s', hne', hmem', hdvd', hlen', hcnt'⟩ := stem_step_add_three s hne hmem hdvd
    exact ⟨s', hne', hmem', hdvd', by omega, by omega⟩

/-! ### Section 3: 3-Adic LTE Cap Periodicity & Unconditional Resonance Bridge -/

lemma ten_pow_mod9 (n : ℕ) : 10 ^ n % 9 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- 3-Adic Lifting-the-Exponent (`LTE`) Cap Periodicity: `3 ^ (m + 2) ∣ 10 ^ (3 ^ m) - 1`. -/
theorem three_pow_add_two_dvd_ten_pow_three_pow_sub_one (m : ℕ) :
    3 ^ (m + 2) ∣ 10 ^ (3 ^ m) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    set A := 10 ^ (3 ^ m)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ 10 (by decide)
    have hA_mod9 : A % 9 = 1 := ten_pow_mod9 (3 ^ m)
    have hcube : 10 ^ (3 ^ (m + 1)) = A ^ 3 := by
      dsimp [A]
      rw [pow_succ, pow_mul]
    rw [hcube]
    have hA3 : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A hA1
    have hfac : A ^ 3 - 1 = (A - 1) * (A ^ 2 + A + 1) := by
      zify [hA1, hA3]
      ring
    rw [hfac, hk]
    have h3 : 3 ∣ A ^ 2 + A + 1 := by
      have hm : (A ^ 2 + A + 1) % 3 = 0 := by
        have hA_mod3 : A % 3 = 1 := by omega
        have hsq : A ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hA_mod3]
        omega
      exact Nat.dvd_of_mod_eq_zero hm
    rcases h3 with ⟨u, hu⟩
    rw [hu]
    refine ⟨k * u, ?_⟩
    have hexp : 3 ^ (m + 1 + 2) = 3 ^ (m + 2) * 3 := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    rw [hexp]
    ring

/-- Unconditional Qubit-Conservation Resonance Bridge: any nonempty `(stem, cap)` over `{2, 3, 6}`
    with `cap.count 2 + cap.count 6 = stem.count 3`, `2 ^ stem.length ∣ ofDigits 10 stem`, and
    `3 ^ (cap.length + stem.count 6 + cap.count 6) ∣ ofDigits 10 (stem ++ cap)` produces a valid
    spacious integer in `A394227`. -/
theorem spacious_of_balanced_stem_cap (stem cap : List ℕ)
    (hne : stem ++ cap ≠ [])
    (hsmem : ∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6)
    (hcmem : ∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6)
    (hbal : cap.count 2 + cap.count 6 = stem.count 3)
    (hd2 : 2 ^ stem.length ∣ Nat.ofDigits 10 stem)
    (hd3 : 3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
      (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)) :
    OMA.S_oeis_a394227.T (Nat.ofDigits 10 (stem ++ cap)) := by
  set ds := stem ++ cap
  have hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rw [List.mem_append] at hd
    rcases hd with hs | hc
    · exact hsmem d hs
    · exact hcmem d hc
  have hbd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    rcases hmem d hd with rfl | rfl | rfl <;> norm_num
  have hlast_ne : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    have hm : ds.getLast h ∈ ds := List.getLast_mem h
    rcases hmem _ hm with heq | heq | heq <;> omega
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds) = ds :=
    Nat.digits_ofDigits 10 (by norm_num) ds hbd hlast_ne
  have hpos : 0 < Nat.ofDigits 10 ds := by
    cases hds : ds with
    | nil => exact absurd hds hne
    | cons d tl =>
      have hd : d = 2 ∨ d = 3 ∨ d = 6 := by
        apply hmem d; rw [hds]; exact List.mem_cons_self
      have hval : Nat.ofDigits 10 (d :: tl) = d + 10 * Nat.ofDigits 10 tl := rfl
      rw [hval]
      rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨hpos, ?_, ?_⟩
  · intro d hd
    rw [hdig] at hd
    exact hmem d hd
  · rw [hdig, fock_prod_factorization ds hmem]
    have hspart := count_partition_236 stem hsmem
    have hcpart := count_partition_236 cap hcmem
    have hexp2 : ds.count 2 + ds.count 6 = stem.length := by
      dsimp [ds]
      simp only [List.count_append]
      omega
    have hexp3 : ds.count 3 + ds.count 6 = cap.length + stem.count 6 + cap.count 6 := by
      dsimp [ds]
      simp only [List.count_append]
      omega
    rw [hexp2, hexp3]
    have h10 : 2 ^ stem.length ∣ 10 ^ stem.length := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      exact dvd_mul_right _ _
    have hd2_full : 2 ^ stem.length ∣ Nat.ofDigits 10 ds := by
      dsimp [ds]
      rw [Nat.ofDigits_append]
      exact dvd_add hd2 (dvd_mul_of_dvd_left h10 _)
    have hd3_full : 3 ^ (cap.length + stem.count 6 + cap.count 6) ∣ Nat.ofDigits 10 ds := by
      dsimp [ds]
      rw [Nat.ofDigits_append]
      exact hd3
    have hcop_base : Nat.Coprime 2 3 := by decide
    have hcop : Nat.Coprime (2 ^ stem.length) (3 ^ (cap.length + stem.count 6 + cap.count 6)) :=
      (hcop_base.pow_left _).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd hd2_full hd3_full

/-! ### Section 4: Root Reduction of `OMA.S_oeis_a394227.main` -/

/-- Certified 66-digit altitude bound: for every `m ≤ 10 ^ 65`, there exists `n > m` in `A394227`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 10 ^ 65 → ∃ n : ℕ, m < n ∧ OMA.S_oeis_a394227.T n

/-- Asymptotic existence of balanced `(stem, cap)` resonance states above `10 ^ 65`. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 65 < m →
    ∃ stem cap : List ℕ,
      stem ++ cap ≠ [] ∧
      m < Nat.ofDigits 10 (stem ++ cap) ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394227.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro m
  by_cases hle : m ≤ 10 ^ 65
  · obtain ⟨n, hgt, hTn⟩ := h1 m hle
    exact ⟨n, hTn, hgt⟩
  · obtain ⟨stem, cap, hne, hgt, hsmem, hcmem, hbal, hd2, hd3⟩ := h2 m (by omega)
    exact ⟨Nat.ofDigits 10 (stem ++ cap),
      spacious_of_balanced_stem_cap stem cap hne hsmem hcmem hbal hd2 hd3, hgt⟩

end OMA.R_oeis_a394227_R2
