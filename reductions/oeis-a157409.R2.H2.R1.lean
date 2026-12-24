import OMAReductions.R_oeis_a157409_R2

-- Reduction oeis-a157409.R2.H2.R1 of step oeis-a157409.R2.H2
-- Credit: @lee-pedri

namespace OMA.R_oeis_a157409_R2_H2_R1

-- Digits are indexed from zero on the right. Starting at a digit 2
-- in position j, the two-digit window is 02, 12 or 22 (2, 5 or 8).
-- Advancing the exponent by P = 2*3^j fixes all digits through j
-- and rotates those three windows. First prove the exact multiplier.
theorem multiplier (j : Nat) :
    ∃ u : Nat, 2^(2*3^j) = 1 + 3^j * (3 + 9*u) := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    let a := 1 + 3*u
    refine ⟨u + 3^j*a^2 + (3^j)^2*a^3, ?_⟩
    rw [Nat.pow_succ 3 j, ← Nat.mul_assoc 2, Nat.pow_mul _ _ 3, hu]
    unfold a
    grind

theorem powerUnit (m : Nat) : 2^m % 3 = 1 ∨ 2^m % 3 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem rotate (m j : Nat) :
    2^(m+2*3^j) / 3^j % 9 = (2^m / 3^j + 3*2^m) % 9 := by
  obtain ⟨u, hu⟩ := multiplier j
  have h : 2^(m+2*3^j) = 2^m + 3^j*(3*2^m + 9*(2^m*u)) := by
    rw [Nat.pow_add, hu]
    grind
  rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  omega

theorem lowDigits (m j i : Nat) (hi : i ≤ j) :
    2^(m+2*3^j) / 3^i % 3 = 2^m / 3^i % 3 := by
  obtain ⟨u, hu⟩ := multiplier j
  obtain ⟨v, hv⟩ := Nat.pow_dvd_pow 3 hi
  have h : 2^(m+2*3^j) = 2^m + 3^i*(3*(2^m*v*(1+3*u))) := by
    rw [Nat.pow_add, hu, hv]
    grind
  rw [h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  omega

-- The three consecutive lifts have three distinct windows. In
-- particular a non-winning window has an earlier complementary one.
theorem cycle (m j : Nat) (hd : 2^m / 3^j % 3 = 2) :
    let p := 2*3^j
    let a := 2^m / 3^j % 9
    let b := 2^(m+p) / 3^j % 9
    let c := 2^(m+p+p) / 3^j % 9
    ((a = 5 ∧ b ≠ 5 ∧ c ≠ 5) ∨ (b = 5 ∧ a ≠ 5 ∧ c ≠ 5) ∨
      (c = 5 ∧ a ≠ 5 ∧ b ≠ 5)) ∧
    (c ≠ 5 →
      ((a = 2 ∧ c = 8) ∨ (a = 8 ∧ c = 2)) ∨
      ((b = 2 ∧ c = 8) ∨ (b = 8 ∧ c = 2))) := by
  dsimp only
  have h1 := rotate m j
  have h2 := rotate (m+2*3^j) j
  have h3 := lowDigits m j 0 (Nat.zero_le _)
  simp only [Nat.pow_zero, Nat.div_one] at h3
  have hh := powerUnit m
  omega
-- For i < k both digits in window i are preserved by every jump
-- of size 2*3^k. No primality or order computation is needed.
theorem windowPeriod (r k i q : Nat) (hi : i < k) :
    2^(r + q*(2*3^k)) / 3^i % 9 = 2^r / 3^i % 9 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have lo := lowDigits (r + q*(2*3^k)) k i (by omega)
    have up := lowDigits (r + q*(2*3^k)) k (i+1) hi
    rw [Nat.pow_succ 3 i, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at up
    omega

-- An explicit periodic sieve. Among the 3645 classes modulo 4374
-- still in R2.H2, the last eight trits certify 2048 whole classes.
theorem sieve (m i : Nat) (hi : i < 7) (hw : 2^(m%4374) / 3^i % 9 = 5) :
    2^m / 3^i % 9 = 5 := by
  have h := windowPeriod (m%4374) 7 i (m/4374) hi
  have he : m%4374 + m/4374*(2*3^7) = m := by
    change m%4374 + m/4374*4374 = m
    omega
  rw [he] at h
  exact h.trans hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sieveCount :
    (List.range 4374).countP (fun r =>
      r % 6 != 5 && (List.range 7).any (fun i => 2^r / 3^i % 9 == 5)) = 2048 := by
  decide +kernel

-- Kernel enumeration of the starting interval.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem base :
    (List.range 9975).all (fun i =>
      (List.range 70).any (fun j => (2^(i+26) / 3^j) % 9 == 5)) = true := by
  decide +kernel

theorem finiteRange (m : Nat) (hm : 25 < m) (hu : m ≤ 10000) :
    ∃ j : Nat, 2^m / 3^j % 9 = 5 := by
  have h := List.all_eq_true.mp base (m-26) (List.mem_range.mpr (by omega))
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  have e := eq_of_beq hj
  change 2^(m-26+26) / 3^j % 9 = 5 at e
  rw [show m-26+26 = m by omega] at e
  exact ⟨j, e⟩

-- In the late case the entire low block consists of zeros and ones.
-- The first 2 is so far left that two backwards jumps may leave the
-- range m > 25. Only a higher window can settle this case.
def H1 : Prop :=
  ∀ m : Nat, 10000 < m →
    (∀ i : Nat, 25 + 4*3^i < m → 2^m / 3^i % 3 ≠ 2) →
    (∃ i : Nat, 2^m / 3^i % 3 = 2) →
    ∃ k : Nat, m ≤ 25 + 4*3^k ∧ 2^m / 3^k % 9 = 5

-- In the early case transfer a higher 12 from the complementary
-- window. Only jumps of one or two periods need to be considered.
def H2 : Prop :=
  ∀ a j d : Nat, 25 < a → (d = 1 ∨ d = 2) →
    let m := a + d*(2*3^j)
    10000 < m → 25 + 4*3^j < m →
    (∀ i : Nat, i < 7 → 2^(m%4374) / 3^i % 9 ≠ 5) →
    (∀ i : Nat, i < j → 2^a / 3^i % 3 ≠ 2) →
    ((2^a / 3^j % 9 = 2 ∧ 2^m / 3^j % 9 = 8) ∨
     (2^a / 3^j % 9 = 8 ∧ 2^m / 3^j % 9 = 2)) →
    (∃ k : Nat, j < k ∧ 2^a / 3^k % 9 = 5) →
    ∃ k : Nat, j < k ∧ 2^m / 3^k % 9 = 5

theorem firstDigit (m : Nat) (h : ∃ i : Nat, 2^m / 3^i % 3 = 2) :
    ∃ j : Nat, 2^m / 3^j % 3 = 2 ∧
      ∀ i : Nat, i < j → 2^m / 3^i % 3 ≠ 2 := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hprev : ∃ k : Nat, k < i ∧ 2^m / 3^k % 3 = 2
    · obtain ⟨k, hk, he⟩ := hprev
      exact ih k hk he
    · exact ⟨i, hi, fun k hk he => hprev ⟨k, hk, he⟩⟩

-- A putative first failure with a low 2 has a smaller companion
-- with the same digits below j and the other non-winning window.
theorem companion (m j : Nat) (hl : 25 + 4*3^j < m)
    (hd : 2^m / 3^j % 3 = 2) (hn : 2^m / 3^j % 9 ≠ 5) :
    ∃ a d : Nat, 25 < a ∧ a < m ∧ (d = 1 ∨ d = 2) ∧
      m = a + d*(2*3^j) ∧
      (∀ i : Nat, i ≤ j → 2^a / 3^i % 3 = 2^m / 3^i % 3) ∧
      ((2^a / 3^j % 9 = 2 ∧ 2^m / 3^j % 9 = 8) ∨
       (2^a / 3^j % 9 = 8 ∧ 2^m / 3^j % 9 = 2)) := by
  let p := 2*3^j
  let b := m - 2*p
  have hp : 0 < p := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have he : b+p+p = m := by unfold b p; omega
  have hall (i : Nat) (hi : i ≤ j) :
      2^(b+p) / 3^i % 3 = 2^m / 3^i % 3 := by
    have h := lowDigits (b+p) j i hi
    rw [show b+p+2*3^j = m from he] at h
    exact h.symm
  have hlow (i : Nat) (hi : i ≤ j) :
      2^b / 3^i % 3 = 2^m / 3^i % 3 :=
    (lowDigits b j i hi).symm.trans (hall i hi)
  have hb := (hlow j (Nat.le_refl j)).trans hd
  have hc := (cycle b j hb).2
  rw [show b+2*3^j+2*3^j = m from he] at hc
  rcases hc hn with h | h
  · exact ⟨b, 2, by unfold b p; omega, by omega, Or.inr rfl, by change m = b+2*p; omega, hlow, h⟩
  · exact ⟨b+p, 1, by unfold b p; omega, by omega, Or.inl rfl, by rw [Nat.one_mul]; exact he.symm, hall, h⟩

theorem descent (late : H1) (transfer : H2) (m : Nat) (hm : 25 < m)
    (two : ∃ i : Nat, 2^m / 3^i % 3 = 2) : ∃ k : Nat, 2^m / 3^k % 9 = 5 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m ≤ 10000
    · exact finiteRange m hm small
    by_cases hit : ∃ i : Nat, i < 7 ∧ 2^(m%4374) / 3^i % 9 = 5
    · obtain ⟨i, hi, hw⟩ := hit
      exact ⟨i, sieve m i hi hw⟩
    have miss (i : Nat) (hi : i < 7) : 2^(m%4374) / 3^i % 9 ≠ 5 :=
      fun hw => hit ⟨i, hi, hw⟩
    obtain ⟨j, hd, hmin⟩ := firstDigit m two
    by_cases early : 25 + 4*3^j < m
    · by_cases win : 2^m / 3^j % 9 = 5
      · exact ⟨j, win⟩
      obtain ⟨a, d, ha, ham, hd', he, hlow, hpair⟩ := companion m j early hd win
      have noLow (i : Nat) (hi : i < j) : 2^a / 3^i % 3 ≠ 2 := by
        rw [hlow i (Nat.le_of_lt hi)]
        exact hmin i hi
      obtain ⟨k, hk⟩ := ih a ham ha ⟨j, (hlow j (Nat.le_refl j)).trans hd⟩
      have hkj : j < k := by
        by_cases h : k < j
        · have hn := noLow k h
          omega
        · have hne : j ≠ k := by
            intro e
            subst k
            omega
          omega
      have tr := transfer a j d ha hd'
      dsimp only at tr
      rw [← he] at tr
      obtain ⟨i, _, hi⟩ := tr (by omega) early miss noLow hpair ⟨k, hkj, hk⟩
      exact ⟨i, hi⟩
    · have lowFree (i : Nat) (hi : 25 + 4*3^i < m) : 2^m / 3^i % 3 ≠ 2 := by
        apply hmin
        by_cases hs : i < j
        · exact hs
        · have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show j ≤ i by omega)
          omega
      obtain ⟨k, _, hk⟩ := late m (by omega) lowFree two
      exact ⟨k, hk⟩

theorem main : H1 → H2 → OMA.R_oeis_a157409_R2.H2 := by
  intro h1 h2 m hm _ two
  exact descent h1 h2 m hm two

end OMA.R_oeis_a157409_R2_H2_R1
