import OMAReductions.R_mo_268590_R1

-- Reduction mo-268590.R1.H2.R1 of step mo-268590.R1.H2
-- Credit: @ACabrejas

/-!
We discharge all five-digit cases (`(Nat.digits b N).length = 5`) via small-base bounds,
finite verification for `5 ≤ b ≤ 27`, and a modular congruence contradiction for `b ≥ 28`.
For `7 ≤ (Nat.digits b N).length`, we split on whether the length remains constant across the
first three odd bases:
- If `(Nat.digits (b + 2) N).length = (Nat.digits b N).length`, then `(b + 2)^(d - 1) < b^d`
  forces `6 ≤ b`.
- If `(Nat.digits (b + 2) N).length < (Nat.digits b N).length`, parity forces a drop of at least
  `2`, discharging `d = 7` (where only `b ∈ {2, 3}` survive length bounds) and yielding
  `9 ≤ d` together with `b^(d - 1) < (b + 1)^(d - 2)`.
-/

namespace OMA.R_mo_268590_R1_H2_R1

open OMA.S_mo_268590

private lemma digit_length_antitone {b c N : ℕ} (hb : 1 < b) (hbc : b ≤ c) :
    (Nat.digits c N).length ≤ (Nat.digits b N).length := by
  apply (Nat.digits_length_le_iff (hb.trans_le hbc) N).mpr
  exact (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_left hbc _)

private lemma pow_pred_le_of_digits_length {b N : ℕ} (hb : 1 < b) (hN : N ≠ 0) :
    b ^ ((Nat.digits b N).length - 1) ≤ N := by
  have hpos : 0 < (Nat.digits b N).length :=
    List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hN)
  have hlt : (Nat.digits b N).length - 1 < (Nat.digits b N).length := Nat.sub_lt hpos one_pos
  exact (Nat.lt_digits_length_iff hb N).mp hlt

private lemma lt_pow_of_digits_length_le {b N k : ℕ} (hb : 1 < b)
    (hk : (Nat.digits b N).length ≤ k) : N < b ^ k :=
  (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) hk)

private lemma palindrome_ne_zero {b N : ℕ} (h : NontrivPalindrome b N) : N ≠ 0 := by
  intro hN
  simpa [hN] using h.1

private lemma four_digit_description {b N : ℕ} (hb : 2 ≤ b) (hp : NontrivPalindrome b N)
    (hl : (Nat.digits b N).length = 4) :
    ∃ X Y : ℕ, 1 ≤ X ∧ X < b ∧ Y < b ∧
      N = X * b^3 + Y * b^2 + Y * b + X := by
  obtain ⟨d0, d1, d2, d3, hd⟩ : ∃ x0 x1 x2 x3, Nat.digits b N = [x0, x1, x2, x3] := by
    cases h : Nat.digits b N with
    | nil => simp [h] at hl
    | cons x0 t =>
      cases t with
      | nil => simp [h] at hl
      | cons x1 t' =>
        cases t' with
        | nil => simp [h] at hl
        | cons x2 t'' =>
          cases t'' with
          | nil => simp [h] at hl
          | cons x3 t''' =>
            cases t''' with
            | nil => exact ⟨x0, x1, x2, x3, rfl⟩
            | cons x4 u => simp [h] at hl
  have hrev := hp.2
  rw [hd] at hrev
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq] at hrev
  rcases hrev with ⟨rfl, rfl, _, _⟩
  have hn := palindrome_ne_zero hp
  have hlast : (Nat.digits b N).getLast! ≠ 0 := by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn))]
    exact Nat.getLast_digit_ne_zero b hn
  have hX0 : 1 ≤ d3 := Nat.pos_of_ne_zero (by simpa [hd] using hlast)
  have hXb : d3 < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hYb : d2 < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = d3 * b^3 + d2 * b^2 + d2 * b + d3 := by
    rw [← Nat.ofDigits_digits b N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  exact ⟨d3, d2, hX0, hXb, hYb, hN⟩

private lemma five_digit_description {b N : ℕ} (hb : 2 ≤ b) (hp : NontrivPalindrome b N)
    (hl : (Nat.digits b N).length = 5) :
    ∃ a c e : ℕ, 1 ≤ a ∧ a < b ∧ c < b ∧ e < b ∧
      N = a * b^4 + c * b^3 + e * b^2 + c * b + a := by
  obtain ⟨d0, d1, d2, d3, d4, hd⟩ : ∃ x0 x1 x2 x3 x4, Nat.digits b N = [x0, x1, x2, x3, x4] := by
    cases h : Nat.digits b N with
    | nil => simp [h] at hl
    | cons x0 t0 =>
      cases t0 with
      | nil => simp [h] at hl
      | cons x1 t1 =>
        cases t1 with
        | nil => simp [h] at hl
        | cons x2 t2 =>
          cases t2 with
          | nil => simp [h] at hl
          | cons x3 t3 =>
            cases t3 with
            | nil => simp [h] at hl
            | cons x4 t4 =>
              cases t4 with
              | nil => exact ⟨x0, x1, x2, x3, x4, rfl⟩
              | cons x5 t5 => simp [h] at hl
  have hrev := hp.2
  rw [hd] at hrev
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq] at hrev
  rcases hrev with ⟨rfl, rfl, _, _⟩
  have hn := palindrome_ne_zero hp
  have hlast : (Nat.digits b N).getLast! ≠ 0 := by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn))]
    exact Nat.getLast_digit_ne_zero b hn
  have ha0 : 1 ≤ d4 := Nat.pos_of_ne_zero (by simpa [hd] using hlast)
  have hab : d4 < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hcb : d3 < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have heb : d2 < b := Nat.digits_lt_base (m := N) (by omega) (by rw [hd]; simp)
  have hN : N = d4 * b^4 + d3 * b^3 + d2 * b^2 + d3 * b + d4 := by
    rw [← Nat.ofDigits_digits b N, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  exact ⟨d4, d3, d2, ha0, hab, hcb, heb, hN⟩

private def isPalB (b N : ℕ) : Bool :=
  2 ≤ (Nat.digits b N).length && (Nat.digits b N).reverse == Nat.digits b N

private lemma isPalB_of_nontriv {b N : ℕ} (hp : NontrivPalindrome b N) :
    isPalB b N = true := by
  simp [isPalB, hp.1, hp.2]

private def isPal5 (b N : ℕ) : Bool :=
  N % b == N / b^4 && (N / b) % b == (N / b^3) % b

private lemma isPal5_of_five_digit_pal {b N : ℕ} (hb : 2 ≤ b) (hp : NontrivPalindrome b N)
    (hl : (Nat.digits b N).length = 5) : isPal5 b N = true := by
  obtain ⟨a, c, e, _, ha, hc, he, rfl⟩ := five_digit_description hb hp hl
  have hb0 : 0 < b := by omega
  have hlt3 : e * b^2 + c * b + a < b^3 := by
    calc e * b^2 + c * b + a
        < e * b^2 + c * b + b := by omega
      _ = e * b^2 + (c + 1) * b := by ring
      _ ≤ e * b^2 + b * b := Nat.add_le_add_left (Nat.mul_le_mul_right b hc) _
      _ = (e + 1) * b^2 := by ring
      _ ≤ b * b^2 := Nat.mul_le_mul_right _ he
      _ = b^3 := by ring
  have hlt4 : c * b^3 + e * b^2 + c * b + a < b^4 := by
    have hsplit : c * b^3 + e * b^2 + c * b + a = c * b^3 + (e * b^2 + c * b + a) := by ring
    calc c * b^3 + e * b^2 + c * b + a
        = c * b^3 + (e * b^2 + c * b + a) := hsplit
      _ < c * b^3 + b^3 := Nat.add_lt_add_left hlt3 _
      _ = (c + 1) * b^3 := by ring
      _ ≤ b * b^3 := Nat.mul_le_mul_right _ hc
      _ = b^4 := by ring
  have h1 : (a * b^4 + c * b^3 + e * b^2 + c * b + a) % b = a := by
    have hmul : a * b^4 + c * b^3 + e * b^2 + c * b + a =
        a + b * (a * b^3 + c * b^2 + e * b + c) := by ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a * b^4 + c * b^3 + e * b^2 + c * b + a) / b^4 = a := by
    have hmul : a * b^4 + c * b^3 + e * b^2 + c * b + a =
        (c * b^3 + e * b^2 + c * b + a) + b^4 * a := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (pow_pos hb0 4), Nat.div_eq_of_lt hlt4, zero_add]
  have h3 : ((a * b^4 + c * b^3 + e * b^2 + c * b + a) / b) % b = c := by
    have hdiv : (a * b^4 + c * b^3 + e * b^2 + c * b + a) / b =
        a * b^3 + c * b^2 + e * b + c := by
      have hmul : a * b^4 + c * b^3 + e * b^2 + c * b + a =
          a + b * (a * b^3 + c * b^2 + e * b + c) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]
    have hmul : a * b^3 + c * b^2 + e * b + c = c + b * (a * b^2 + c * b + e) := by ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have h4 : ((a * b^4 + c * b^3 + e * b^2 + c * b + a) / b^3) % b = c := by
    have hdiv : (a * b^4 + c * b^3 + e * b^2 + c * b + a) / b^3 = a * b + c := by
      have hmul : a * b^4 + c * b^3 + e * b^2 + c * b + a =
          (e * b^2 + c * b + a) + b^3 * (a * b + c) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (pow_pos hb0 3), Nat.div_eq_of_lt hlt3, zero_add]
    rw [hdiv, add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  simp [isPal5, h1, h2, h3, h4]

private def checkSmallB5 : Bool :=
  (List.range 23).all fun k =>
    let b := k + 5
    (List.range (b + 2)).all fun X0 =>
      let X := X0 + 1
      (List.range (b + 3)).all fun Y =>
        let N := X * (b + 3)^3 + Y * (b + 3)^2 + Y * (b + 3) + X
        if (b + 2)^4 ≤ N && N < (b + 3)^4 && N < b^5 then
          !(isPal5 b N && isPal5 (b + 1) N && isPal5 (b + 2) N)
        else true

private lemma checkSmallB5_true : checkSmallB5 = true := by decide

private lemma checkB2_len5 :
    (List.range 16).all (fun k => !(isPalB 2 (k + 16) && isPalB 3 (k + 16))) = true := by
  decide

private lemma checkB3_len5 :
    (List.range 44).all (fun k => !(isPalB 3 (k + 81) && isPalB 4 (k + 81))) = true := by
  decide

private lemma excludes_five_digit_base {b N : ℕ} (hb : 2 ≤ b)
    (hl : (Nat.digits b N).length = 5)
    (hodd : ∀ i < 3, Odd (Nat.digits (b + i) N).length)
    (hlt : (Nat.digits (b + 3) N).length < 5)
    (h : ∀ i < 4, NontrivPalindrome (b + i) N) : False := by
  have hn := palindrome_ne_zero (h 0 (by decide))
  have hlo0 : b ^ 4 ≤ N := by simpa [hl] using pow_pred_le_of_digits_length (by omega : 1 < b) hn
  have hhi0 : N < b ^ 5 := lt_pow_of_digits_length_le (by omega : 1 < b) hl.le
  rcases eq_or_lt_of_le hb with rfl | hb3
  · have hmem : N - 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp checkB2_len5 (N - 16) hmem
    have heq : N - 16 + 16 = N := by omega
    rw [heq] at hchk
    have hp0 := isPalB_of_nontriv (by simpa using h 0 (by decide))
    have hp1 := isPalB_of_nontriv (h 1 (by decide))
    simp [hp0, hp1] at hchk
  rcases eq_or_lt_of_le (show 3 ≤ b by omega) with rfl | hb4
  · have hle2 : (Nat.digits 5 N).length ≤ 3 := by
      have hhi : N < 5 ^ 4 := by omega
      have hlt5 : (Nat.digits 5 N).length < 5 := by
        by_contra! hge
        have := pow_pred_le_of_digits_length (b := 5) (by omega) hn
        have hpow : 5 ^ 4 ≤ 5 ^ ((Nat.digits 5 N).length - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hk2 := hodd 2 (by decide)
      norm_num at hk2
      obtain ⟨k, hk⟩ := hk2
      omega
    have hhi2 : N < 5 ^ 3 := lt_pow_of_digits_length_le (b := 5) (by omega) hle2
    have hmem : N - 81 ∈ List.range 44 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp checkB3_len5 (N - 81) hmem
    have heq : N - 81 + 81 = N := by omega
    rw [heq] at hchk
    have hp0 := isPalB_of_nontriv (by simpa using h 0 (by decide))
    have hp1 := isPalB_of_nontriv (h 1 (by decide))
    simp [hp0, hp1] at hchk
  rcases eq_or_lt_of_le (show 4 ≤ b by omega) with rfl | hb5
  · have hle2 : (Nat.digits 6 N).length ≤ 3 := by
      have hhi : N < 6 ^ 4 := by omega
      have hlt6 : (Nat.digits 6 N).length < 5 := by
        by_contra! hge
        have := pow_pred_le_of_digits_length (b := 6) (by omega) hn
        have hpow : 6 ^ 4 ≤ 6 ^ ((Nat.digits 6 N).length - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hk2 := hodd 2 (by decide)
      norm_num at hk2
      obtain ⟨k, hk⟩ := hk2
      omega
    have hhi2 : N < 6 ^ 3 := lt_pow_of_digits_length_le (b := 6) (by omega) hle2
    omega
  -- Now 5 ≤ b
  have hpow2 : (b + 2) ^ 3 < b ^ 4 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ b by omega)
    ring_nf; omega
  have hl2_ge : 4 ≤ (Nat.digits (b + 2) N).length := by
    have hlt2 : (b + 2) ^ 3 < N := hpow2.trans_le hlo0
    exact (Nat.lt_digits_length_iff (k := 3) (by omega : 1 < b + 2) N).mpr hlt2.le
  have hl2 : (Nat.digits (b + 2) N).length = 5 := by
    have h1 := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 2)
    obtain ⟨k, hk⟩ := hodd 2 (by decide)
    omega
  have hl1 : (Nat.digits (b + 1) N).length = 5 := by
    have h1 := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 1)
    have h2 := digit_length_antitone (N := N) (by omega : 1 < b + 1) (by omega : b + 1 ≤ b + 2)
    omega
  have hlo2 : (b + 2) ^ 4 ≤ N := by
    simpa [hl2] using pow_pred_le_of_digits_length (b := b + 2) (by omega) hn
  have hpow3 : (b + 3) ^ 3 < (b + 2) ^ 4 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ b by omega)
    ring_nf; omega
  have hl3 : (Nat.digits (b + 3) N).length = 4 := by
    have hge : 4 ≤ (Nat.digits (b + 3) N).length :=
      (Nat.lt_digits_length_iff (k := 3) (by omega : 1 < b + 3) N).mpr (hpow3.trans_le hlo2).le
    omega
  have hhi3 : N < (b + 3) ^ 4 := lt_pow_of_digits_length_le (b := b + 3) (by omega) hl3.le
  by_cases hb27 : b ≤ 27
  · obtain ⟨X, Y, hX0, hXb, hYb, rfl⟩ :=
      four_digit_description (by omega) (h 3 (by decide)) hl3
    have hbmem : b - 5 ∈ List.range 23 := List.mem_range.mpr (by omega)
    have hXmem : X - 1 ∈ List.range (b + 2) := List.mem_range.mpr (by omega)
    have hYmem : Y ∈ List.range (b + 3) := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp checkSmallB5_true (b - 5) hbmem
    have hbe : b - 5 + 5 = b := by omega
    rw [hbe] at h1
    have h2 := List.all_eq_true.mp h1 (X - 1) hXmem
    have hXe : X - 1 + 1 = X := by omega
    rw [hXe] at h2
    have h3 := List.all_eq_true.mp h2 Y hYmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    split_ifs at h3 with hcond
    · have hp0 := isPal5_of_five_digit_pal (by omega) (by simpa using h 0 (by decide)) hl
      have hp1 := isPal5_of_five_digit_pal (by omega) (h 1 (by decide)) hl1
      have hp2 := isPal5_of_five_digit_pal (by omega) (h 2 (by decide)) hl2
      simp [hp0, hp1, hp2] at h3
    · exfalso
      apply hcond
      exact ⟨⟨hlo2, hhi3⟩, hhi0⟩
  · -- Now 28 ≤ b
    have hb28 : 28 ≤ b := by omega
    obtain ⟨a, c, e, ha0, hab, hcb, heb, hN0⟩ :=
      five_digit_description (by omega) (by simpa using h 0 (by decide)) hl
    obtain ⟨A, C, E, hA0, hAb, hCb, hEb, hN1⟩ :=
      five_digit_description (by omega) (h 1 (by decide)) hl1
    obtain ⟨D, F, G, hD0, hDb, hFb, hGb, hN2⟩ :=
      five_digit_description (by omega) (h 2 (by decide)) hl2
    have h2b4 : (b + 3) ^ 4 < 2 * b ^ 4 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb28
      ring_nf; omega
    have ha1 : a = 1 := by
      have hle : a * b ^ 4 ≤ N := by rw [hN0]; omega
      have hlt2 : a * b ^ 4 < 2 * b ^ 4 := hle.trans_lt (hhi3.trans h2b4)
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have : 2 * b ^ 4 ≤ a * b ^ 4 := Nat.mul_le_mul_right _ ha2
      omega
    have hA1 : A = 1 := by
      have hle : A * (b + 1) ^ 4 ≤ N := by rw [hN1]; omega
      have hpow : 2 * b ^ 4 < 2 * (b + 1) ^ 4 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb28
        ring_nf; omega
      have hlt2 : A * (b + 1) ^ 4 < 2 * (b + 1) ^ 4 := hle.trans_lt ((hhi3.trans h2b4).trans hpow)
      by_contra hne
      have hA2 : 2 ≤ A := by omega
      have : 2 * (b + 1) ^ 4 ≤ A * (b + 1) ^ 4 := Nat.mul_le_mul_right _ hA2
      omega
    have hD1 : D = 1 := by
      have hle : D * (b + 2) ^ 4 ≤ N := by rw [hN2]; omega
      have hpow : 2 * b ^ 4 < 2 * (b + 2) ^ 4 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb28
        ring_nf; omega
      have hlt2 : D * (b + 2) ^ 4 < 2 * (b + 2) ^ 4 := hle.trans_lt ((hhi3.trans h2b4).trans hpow)
      by_contra hne
      have hD2 : 2 ≤ D := by omega
      have : 2 * (b + 2) ^ 4 ≤ D * (b + 2) ^ 4 := Nat.mul_le_mul_right _ hD2
      omega
    subst ha1 hA1 hD1
    have hc_ge : 8 ≤ c := by
      by_contra! hclt
      have hc7 : c ≤ 7 := by omega
      have he_le : e ≤ b := by omega
      have h_upper : N ≤ b^4 + 7 * b^3 + b * b^2 + 7 * b + 1 := by
        have h1 : c * b^3 ≤ 7 * b^3 := Nat.mul_le_mul_right _ hc7
        have h2 : e * b^2 ≤ b * b^2 := Nat.mul_le_mul_right _ he_le
        have h3 : c * b ≤ 7 * b := Nat.mul_le_mul_right _ hc7
        rw [hN0]; simp only [one_mul]; omega
      have hpow_ge : b^4 + 7 * b^3 + b * b^2 + 7 * b + 1 < (b + 2)^4 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb28
        ring_nf; omega
      omega
    have hc_le : c ≤ 14 := by
      by_contra! hclt
      have hc15 : 15 ≤ c := by omega
      have h_lower : b^4 + 15 * b^3 ≤ N := by
        have h1 : 15 * b^3 ≤ c * b^3 := Nat.mul_le_mul_right _ hc15
        rw [hN0]; simp only [one_mul]; omega
      have hpow_lt : (b + 3)^4 < b^4 + 15 * b^3 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb28
        ring_nf; omega
      omega
    have h1Z : (N : ℤ) = (b : ℤ)^4 + c * b^3 + e * b^2 + c * b + 1 := by
      have hN0' : N = b^4 + c * b^3 + e * b^2 + c * b + 1 := by simpa only [one_mul] using hN0
      exact_mod_cast hN0'
    have h2Z : (N : ℤ) = ((b : ℤ) + 1)^4 + C * (b + 1)^3 + E * (b + 1)^2 + C * (b + 1) + 1 := by
      have hN1' : N = (b + 1)^4 + C * (b + 1)^3 + E * (b + 1)^2 + C * (b + 1) + 1 := by
        simpa only [one_mul] using hN1
      exact_mod_cast hN1'
    have h3Z : (N : ℤ) = ((b : ℤ) + 2)^4 + F * (b + 2)^3 + G * (b + 2)^2 + F * (b + 2) + 1 := by
      have hN2' : N = (b + 2)^4 + F * (b + 2)^3 + G * (b + 2)^2 + F * (b + 2) + 1 := by
        simpa only [one_mul] using hN2
      exact_mod_cast hN2'
    have hmod1 : (N : ℤ) ≡ 2 - 2 * (c : ℤ) + e [ZMOD (b : ℤ) + 1] := by
      have hb1 : (b : ℤ) ≡ -1 [ZMOD (b : ℤ) + 1] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      have hpow4 : (b : ℤ)^4 ≡ (-1 : ℤ)^4 [ZMOD (b : ℤ) + 1] := hb1.pow 4
      have hpow3 : (b : ℤ)^3 ≡ (-1 : ℤ)^3 [ZMOD (b : ℤ) + 1] := hb1.pow 3
      have hpow2 : (b : ℤ)^2 ≡ (-1 : ℤ)^2 [ZMOD (b : ℤ) + 1] := hb1.pow 2
      rw [h1Z]
      calc (b : ℤ)^4 + c * b^3 + e * b^2 + c * b + 1
          ≡ (-1 : ℤ)^4 + c * (-1)^3 + e * (-1)^2 + c * (-1) + 1 [ZMOD (b : ℤ) + 1] :=
            ((((hpow4.add (Int.ModEq.mul_left _ hpow3)).add (Int.ModEq.mul_left _ hpow2)).add
              (Int.ModEq.mul_left _ hb1)).add_right 1)
        _ = 2 - 2 * (c : ℤ) + e := by ring_nf
    have hmod1' : (N : ℤ) ≡ 1 [ZMOD (b : ℤ) + 1] := by
      rw [h2Z]
      refine Int.modEq_iff_dvd.mpr ⟨-((b : ℤ) + 1)^3 - C * (b + 1)^2 - E * (b + 1) - C, ?_⟩
      ring
    have hdiv1 : ((b : ℤ) + 1) ∣ ((e : ℤ) - 2 * c + 1) := by
      have hme := hmod1'.symm.trans hmod1
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hme
      exact ⟨k, by linarith⟩
    have he_eq : (e : ℤ) = 2 * c - 1 := by
      obtain ⟨k, hk⟩ := hdiv1
      have hlow : -((b : ℤ) + 1) < (e : ℤ) - 2 * c + 1 := by omega
      have hhigh : (e : ℤ) - 2 * c + 1 < (b : ℤ) + 1 := by omega
      rcases le_or_gt k 0 with hk0 | hkpos
      · rcases eq_or_lt_of_le hk0 with rfl | hkneg
        · rw [mul_zero] at hk; omega
        · have : ((b : ℤ) + 1) * k ≤ -((b : ℤ) + 1) := by
            have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : (0 : ℤ) ≤ b + 1)
            linarith
          omega
      · have : (b : ℤ) + 1 ≤ ((b : ℤ) + 1) * k := by
          have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (by omega : (0 : ℤ) ≤ b + 1)
          linarith
        omega
    have hmod2 : (N : ℤ) ≡ 17 - 10 * (c : ℤ) + 4 * e [ZMOD (b : ℤ) + 2] := by
      have hb2 : (b : ℤ) ≡ -2 [ZMOD (b : ℤ) + 2] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      have hpow4 : (b : ℤ)^4 ≡ (-2 : ℤ)^4 [ZMOD (b : ℤ) + 2] := hb2.pow 4
      have hpow3 : (b : ℤ)^3 ≡ (-2 : ℤ)^3 [ZMOD (b : ℤ) + 2] := hb2.pow 3
      have hpow2 : (b : ℤ)^2 ≡ (-2 : ℤ)^2 [ZMOD (b : ℤ) + 2] := hb2.pow 2
      rw [h1Z]
      calc (b : ℤ)^4 + c * b^3 + e * b^2 + c * b + 1
          ≡ (-2 : ℤ)^4 + c * (-2)^3 + e * (-2)^2 + c * (-2) + 1 [ZMOD (b : ℤ) + 2] :=
            ((((hpow4.add (Int.ModEq.mul_left _ hpow3)).add (Int.ModEq.mul_left _ hpow2)).add
              (Int.ModEq.mul_left _ hb2)).add_right 1)
        _ = 17 - 10 * (c : ℤ) + 4 * e := by ring_nf
    have hmod2' : (N : ℤ) ≡ 1 [ZMOD (b : ℤ) + 2] := by
      rw [h3Z]
      refine Int.modEq_iff_dvd.mpr ⟨-((b : ℤ) + 2)^3 - F * (b + 2)^2 - G * (b + 2) - F, ?_⟩
      ring
    have hdiv2 : ((b : ℤ) + 2) ∣ (12 - 2 * (c : ℤ)) := by
      have hme := hmod2'.symm.trans hmod2
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hme
      exact ⟨k, by linarith⟩
    obtain ⟨k, hk⟩ := hdiv2
    have hneg : 12 - 2 * (c : ℤ) < 0 := by omega
    have hlow : -((b : ℤ) + 2) < 12 - 2 * (c : ℤ) := by omega
    rcases le_or_gt 0 k with hk0 | hkneg
    · have : 0 ≤ ((b : ℤ) + 2) * k := mul_nonneg (by omega) hk0
      omega
    · have : ((b : ℤ) + 2) * k ≤ -((b : ℤ) + 2) := by
        have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : (0 : ℤ) ≤ b + 2)
        linarith
      omega

private lemma no_drop_before_small_base {b d : ℕ} (hb : 2 ≤ b) (hd : 7 ≤ d)
    (hpow : (b + 2) ^ (d - 1) < b ^ d) : 6 ≤ b := by
  by_contra! hlt
  have hb5 : b ≤ 5 := by omega
  have hge : ∀ k, 7 ≤ k → b ^ k ≤ (b + 2) ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      interval_cases b <;> norm_num
    | succ m hm ih =>
      have h1 : m - 1 + 1 = m := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h2, pow_succ]
      have hmul : b ^ m * b ≤ (b + 2) ^ (m - 1) * b := Nat.mul_le_mul_right b ih
      have hstep : (b + 2) ^ (m - 1) * b ≤ (b + 2) ^ (m - 1) * (b + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have heq : (b + 2) ^ (m - 1) * (b + 2) = (b + 2) ^ m := by
        calc (b + 2) ^ (m - 1) * (b + 2)
            = (b + 2) ^ (m - 1 + 1) := by rw [pow_succ]
          _ = (b + 2) ^ m := by rw [h1]
      omega
  have := hge d hd
  omega

private lemma checkB2_len7 :
    (List.range 64).all (fun k => !(isPalB 2 (k + 64) && isPalB 3 (k + 64))) = true := by
  decide

private def checkB3_len7_fn : Bool :=
  (List.range 15).all fun q =>
    (List.range 20).all fun r =>
      let k := 20 * q + r
      if k < 295 then !(isPalB 3 (k + 729) && isPalB 4 (k + 729)) else true

private lemma checkB3_len7 : checkB3_len7_fn = true := by
  decide

private lemma excludes_seven_digit_early_drop {b N : ℕ} (hb : 2 ≤ b)
    (hl : (Nat.digits b N).length = 7)
    (hodd : ∀ i < 3, Odd (Nat.digits (b + i) N).length)
    (hdrop : (Nat.digits (b + 2) N).length < 7)
    (h : ∀ i < 4, NontrivPalindrome (b + i) N) : False := by
  have hn := palindrome_ne_zero (h 0 (by decide))
  have hlo0 : b ^ 6 ≤ N := by simpa [hl] using pow_pred_le_of_digits_length (by omega : 1 < b) hn
  have hhi0 : N < b ^ 7 := lt_pow_of_digits_length_le (by omega : 1 < b) hl.le
  have hl2_le : (Nat.digits (b + 2) N).length ≤ 5 := by
    obtain ⟨k, hk⟩ := hodd 2 (by decide)
    omega
  have hhi2 : N < (b + 2) ^ 5 := lt_pow_of_digits_length_le (b := b + 2) (by omega) hl2_le
  rcases eq_or_lt_of_le hb with rfl | hb3
  · have hmem : N - 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp checkB2_len7 (N - 64) hmem
    have heq : N - 64 + 64 = N := by omega
    rw [heq] at hchk
    have hp0 := isPalB_of_nontriv (by simpa using h 0 (by decide))
    have hp1 := isPalB_of_nontriv (h 1 (by decide))
    simp [hp0, hp1] at hchk
  rcases eq_or_lt_of_le (show 3 ≤ b by omega) with rfl | hb4
  · have hlt4 : (Nat.digits 4 N).length < 7 := by
      by_contra! hge
      have := pow_pred_le_of_digits_length (b := 4) (by omega) hn
      have hpow : 4 ^ 6 ≤ 4 ^ ((Nat.digits 4 N).length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have : 4 ^ 6 ≤ N := hpow.trans this
      norm_num at this
      norm_num at hhi0
      omega
    have hl1_le : (Nat.digits 4 N).length ≤ 5 := by
      have hk1 := hodd 1 (by decide)
      norm_num at hk1
      obtain ⟨k, hk⟩ := hk1
      omega
    have hhi1 : N < 4 ^ 5 := lt_pow_of_digits_length_le (b := 4) (by omega) hl1_le
    norm_num at hlo0 hhi1
    let k := N - 729
    have hqmem : k / 20 ∈ List.range 15 := List.mem_range.mpr (by omega)
    have hrmem : k % 20 ∈ List.range 20 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkB3_len7 (k / 20) hqmem) (k % 20) hrmem
    have hkeq : 20 * (k / 20) + k % 20 = k := by omega
    have hklt : k < 295 := by omega
    have hNeq : k + 729 = N := by omega
    dsimp only at hchk
    rw [hkeq, if_pos hklt, hNeq] at hchk
    have hp0 := isPalB_of_nontriv (by simpa using h 0 (by decide))
    have hp1 := isPalB_of_nontriv (h 1 (by decide))
    simp [hp0, hp1] at hchk
  -- Now 4 ≤ b
  have hl1_eq : (Nat.digits (b + 1) N).length = 7 := by
    by_contra hne
    have hle1 : (Nat.digits (b + 1) N).length ≤ 5 := by
      have := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 1)
      obtain ⟨k, hk⟩ := hodd 1 (by decide)
      omega
    have hhi1 : N < (b + 1) ^ 5 := lt_pow_of_digits_length_le (b := b + 1) (by omega) hle1
    have hpow : (b + 1) ^ 5 ≤ b ^ 6 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb4
      ring_nf; omega
    omega
  have hlo1 : (b + 1) ^ 6 ≤ N := by
    simpa [hl1_eq] using pow_pred_le_of_digits_length (b := b + 1) (by omega) hn
  have hpow : (b + 2) ^ 5 < (b + 1) ^ 6 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb4
    ring_nf; omega
  omega

private lemma pow_drop_monotone {b d : ℕ} (hb : 2 ≤ b) (hd : 3 ≤ d)
    (h : (b + 1) ^ (d - 1) < (b + 2) ^ (d - 2)) :
    b ^ (d - 1) < (b + 1) ^ (d - 2) := by
  have h1 : b * (b + 2) < (b + 1) ^ 2 := by nlinarith
  have h2 : (b * (b + 2)) ^ (d - 2) < ((b + 1) ^ 2) ^ (d - 2) :=
    Nat.pow_lt_pow_left h1 (by omega)
  have hmul : b ^ (d - 2) * (b + 1) ^ (d - 1) < (b * (b + 2)) ^ (d - 2) := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_left h (pow_pos (by omega) _)
  have h3 : b ^ (d - 2) * (b + 1) ^ (d - 1) < (b + 1) ^ (2 * (d - 2)) := by
    calc b ^ (d - 2) * (b + 1) ^ (d - 1)
        < (b * (b + 2)) ^ (d - 2) := hmul
      _ < ((b + 1) ^ 2) ^ (d - 2) := h2
      _ = (b + 1) ^ (2 * (d - 2)) := by rw [← pow_mul]
  have h4 : (b + 1) ^ (2 * (d - 2)) = (b + 1) ^ (d - 2) * (b + 1) ^ (d - 2) := by
    rw [← pow_add]; congr 1; omega
  have h5 : (b + 1) ^ (d - 1) = (b + 1) ^ (d - 2) * (b + 1) := by
    rw [← pow_succ]; congr 1; omega
  rw [h4, h5] at h3
  have hcancel : b ^ (d - 2) * (b + 1) < (b + 1) ^ (d - 2) := by
    have hp : 0 < (b + 1) ^ (d - 2) := pow_pos (by omega) _
    nlinarith
  have h6 : b ^ (d - 1) = b ^ (d - 2) * b := by
    rw [← pow_succ]; congr 1; omega
  have h7 : b ^ (d - 1) < b ^ (d - 2) * (b + 1) := by
    rw [h6]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
  exact h7.trans hcancel

private lemma early_drop_exp_bound {b N : ℕ} (hb : 2 ≤ b) (h5 : 5 ≤ (Nat.digits b N).length)
    (hodd : ∀ i < 3, Odd (Nat.digits (b + i) N).length)
    (hdrop : (Nat.digits (b + 2) N).length + 2 ≤ (Nat.digits b N).length)
    (hN : N ≠ 0) :
    b ^ ((Nat.digits b N).length - 1) < (b + 1) ^ ((Nat.digits b N).length - 2) := by
  set d := (Nat.digits b N).length
  by_cases hl1 : (Nat.digits (b + 1) N).length < d
  · have hle1 : (Nat.digits (b + 1) N).length ≤ d - 2 := by
      have hk0 := hodd 0 (by decide)
      simp only [Nat.add_zero] at hk0
      obtain ⟨k0, hk0⟩ := hk0
      obtain ⟨k1, hk1⟩ := hodd 1 (by decide)
      omega
    have hlo : b ^ (d - 1) ≤ N := pow_pred_le_of_digits_length (by omega : 1 < b) hN
    have hhi : N < (b + 1) ^ (d - 2) := lt_pow_of_digits_length_le (b := b + 1) (by omega) hle1
    omega
  · have hl1_eq : (Nat.digits (b + 1) N).length = d := by
      have := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 1)
      omega
    have hlo : (b + 1) ^ (d - 1) ≤ N := by
      simpa [hl1_eq] using pow_pred_le_of_digits_length (b := b + 1) (by omega) hN
    have hhi : N < (b + 2) ^ (d - 2) :=
      lt_pow_of_digits_length_le (b := b + 2) (by omega) (by omega)
    exact pow_drop_monotone hb (by omega) (hlo.trans_lt hhi)

/-- No example with `b ≥ 6`, constant odd length `d ≥ 7` across the first three bases,
and a smaller length in the fourth base. -/
def H1 : Prop :=
  ∀ N b : ℕ, 6 ≤ b → 7 ≤ (Nat.digits b N).length →
    Odd (Nat.digits b N).length →
    (Nat.digits (b + 1) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

/-- No example with an odd-to-odd length drop of at least `2` within the first three bases
(which forces `9 ≤ (Nat.digits b N).length` and `b^(d - 1) < (b + 1)^(d - 2)`). -/
def H2 : Prop :=
  ∀ N b : ℕ, 2 ≤ b → 9 ≤ (Nat.digits b N).length →
    (∀ i < 3, Odd (Nat.digits (b + i) N).length) →
    (Nat.digits (b + 2) N).length + 2 ≤ (Nat.digits b N).length →
    b ^ ((Nat.digits b N).length - 1) < (b + 1) ^ ((Nat.digits b N).length - 2) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1.H2 := by
  intro h1 h2 N b hb h5 hodd hlt hpal
  have hodd0 : Odd (Nat.digits b N).length := by simpa using hodd 0 (by decide)
  rcases eq_or_lt_of_le h5 with hl5 | h6
  · exact excludes_five_digit_base hb hl5.symm hodd (by omega) hpal
  have h7 : 7 ≤ (Nat.digits b N).length := by
    obtain ⟨k, hk⟩ := hodd0
    omega
  have hn := palindrome_ne_zero (hpal 0 (by decide))
  by_cases hsame : (Nat.digits (b + 2) N).length = (Nat.digits b N).length
  · have hl1 : (Nat.digits (b + 1) N).length = (Nat.digits b N).length := by
      have ha := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 1)
      have hb' := digit_length_antitone (N := N) (by omega : 1 < b + 1) (by omega : b + 1 ≤ b + 2)
      omega
    have hlo2 : (b + 2) ^ ((Nat.digits b N).length - 1) ≤ N := by
      simpa [hsame] using pow_pred_le_of_digits_length (b := b + 2) (by omega) hn
    have hhi0 : N < b ^ (Nat.digits b N).length :=
      lt_pow_of_digits_length_le (by omega : 1 < b) le_rfl
    have hb6 : 6 ≤ b := no_drop_before_small_base hb h7 (hlo2.trans_lt hhi0)
    exact h1 N b hb6 h7 hodd0 hl1 hsame hlt hpal
  · have hlt2 : (Nat.digits (b + 2) N).length < (Nat.digits b N).length := by
      have := digit_length_antitone (N := N) (by omega : 1 < b) (by omega : b ≤ b + 2)
      omega
    rcases eq_or_lt_of_le h7 with hl7 | h8
    · exact excludes_seven_digit_early_drop hb hl7.symm hodd (by omega) hpal
    have h9 : 9 ≤ (Nat.digits b N).length := by
      obtain ⟨k, hk⟩ := hodd0
      omega
    have hdrop2 : (Nat.digits (b + 2) N).length + 2 ≤ (Nat.digits b N).length := by
      obtain ⟨k2, hk2⟩ := hodd 2 (by decide)
      obtain ⟨k0, hk0⟩ := hodd0
      omega
    have hexp := early_drop_exp_bound hb h5 hodd hdrop2 hn
    exact h2 N b hb h9 hodd hdrop2 hexp hpal

end OMA.R_mo_268590_R1_H2_R1
