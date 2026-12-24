import OMAReductions.R_oeis_a254617_R1

/-!
# Reduction oeis-a254617.R1.H2.R1: Ternary quadratic form bijection and parity split

Completing the square on A254574(m) gives an exact bijection between triples
(x, y, z) with x(x+1)/2 + y(3y+1)/2 + z(3z-1)/2 = m and triples (a, b, c) with
3a^2 + b^2 + c^2 = 24m + 5, a odd, b ≡ 1 (mod 6), and c ≡ 5 (mod 6) or c = 1.
Moreover, any solution to 3a^2 + b^2 + c^2 = 24m + 5 with a odd automatically
satisfies b, c odd and 3 ∤ b, 3 ∤ c. Using this exact reformulation, H2 is
split by the parity of n into even and odd tails above 100.
-/

namespace OMA.R_oeis_a254617_R1_H2_R1

open OMA.S_oeis_a254617

private lemma two_dvd_tri (x : ℕ) : 2 ∣ x * (x + 1) :=
  (Nat.even_mul_succ_self x).two_dvd

private lemma two_dvd_pent_pos (y : ℕ) : 2 ∣ y * (3 * y + 1) := by
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_dvd_pent_neg (z : ℕ) : 2 ∣ z * (3 * z - 1) := by
  cases z with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have h : 3 * (k + k + 1) - 1 = 6 * k + 2 := by omega
      rw [h]; ring
    · refine ⟨(k + 1) * (6 * k + 5), ?_⟩
      have h : 3 * (2 * k + 1 + 1) - 1 = 6 * k + 5 := by omega
      rw [h]; ring

private lemma ternary_auto_invariants {m a b c : ℕ}
    (h : 3 * a ^ 2 + b ^ 2 + c ^ 2 = 24 * m + 5) (ha : a % 2 = 1) :
    b % 2 = 1 ∧ c % 2 = 1 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 := by
  have hsq4 : ∀ n : ℕ, n % 2 = 0 → n ^ 2 % 4 = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have hsq4_odd : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hn
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have ha4 : a ^ 2 % 4 = 1 := hsq4_odd a ha
  have hb2 : b % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
      · have := hsq4 b hb0; have := hsq4 c hc0; omega
      · have := hsq4 b hb0; have := hsq4_odd c hc1; omega
    · exact hb1
  have hc2 : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · have := hsq4_odd b hb2
      have := hsq4 c hc0
      omega
    · exact hc1
  have hsq3 : ∀ n : ℕ, n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    intro n
    rw [pow_two, Nat.mul_mod]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    match n % 3, hlt with
    | 0, _ => left; decide
    | 1, _ => right; decide
    | 2, _ => right; decide
  have hb3 : b % 3 ≠ 0 := by
    intro h0
    have h1 : b ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 c with hc | hc <;> omega
  have hc3 : c % 3 ≠ 0 := by
    intro h0
    have h1 : c ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 b with hb | hb <;> omega
  exact ⟨hb2, hc2, hb3, hc3⟩

private lemma r_eq_ternary (m : ℕ) :
    r m =
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card := by
  unfold r
  apply Finset.card_bij
    (fun p _ => (2 * p.1 + 1, 6 * p.2.1 + 1, if p.2.2 = 0 then 1 else 6 * p.2.2 - 1))
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨_, _, _⟩, heq⟩ := hp
    have hmul :
        24 * (x * (x + 1) / 2) + 24 * (y * (3 * y + 1) / 2) +
          24 * (z * (3 * z - 1) / 2) = 24 * m := by omega
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    rw [hx_id, hy_id, hz_id] at hmul
    have hsum :
        3 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 +
          (if z = 0 then 1 else 6 * z - 1) ^ 2 = 24 * m + 5 := by
      cases z with
      | zero =>
        simp only [↓reduceIte, zero_mul, mul_zero, add_zero] at hmul ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hmul ⊢
        linarith
    refine ⟨⟨?_, ?_, ?_⟩, hsum, by omega, by omega, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · cases z with
      | zero => right; rfl
      | succ n =>
        left
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        omega
  · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx, hy, hz⟩ := heq
    have hx' : x1 = x2 := by omega
    have hy' : y1 = y2 := by omega
    have hz' : z1 = z2 := by
      cases z1 <;> cases z2 <;> simp at hz <;> omega
    exact Prod.ext hx' (Prod.ext hy' hz')
  · intro ⟨a, b, c⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨_, hsum, ha, hb, hc⟩ := hq
    let x := a / 2
    let y := b / 6
    let z := if c = 1 then 0 else (c + 1) / 6
    have hax : 2 * x + 1 = a := by omega
    have hby : 6 * y + 1 = b := by omega
    have hcz : (if z = 0 then 1 else 6 * z - 1) = c := by
      rcases hc with hc5 | hc1
      · have hne : c ≠ 1 := by omega
        have hz_eq : z = (c + 1) / 6 := by dsimp [z]; rw [if_neg hne]
        have hz_pos : z ≠ 0 := by rw [hz_eq]; omega
        rw [if_neg hz_pos, hz_eq]
        omega
      · subst hc1
        simp [z]
    have hmul : 12 * (x * (x + 1)) + 12 * (y * (3 * y + 1)) + 12 * (z * (3 * z - 1)) = 24 * m := by
      rw [← hax, ← hby, ← hcz] at hsum
      cases hz0 : z with
      | zero =>
        simp only [hz0, ↓reduceIte, zero_mul, mul_zero, add_zero] at hsum ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [hz0, Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hsum ⊢
        linarith
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    have htri : x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m := by
      omega
    have hxm : x ≤ m := by
      have : x * (x + 1) / 2 ≤ m := by omega
      have : x * (x + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_tri x
        omega
      nlinarith
    have hym : y ≤ m := by
      have : y * (3 * y + 1) / 2 ≤ m := by omega
      have : y * (3 * y + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_pent_pos y
        omega
      nlinarith
    have hzm : z ≤ m := by
      have : z * (3 * z - 1) / 2 ≤ m := by omega
      cases hz0 : z with
      | zero => omega
      | succ n =>
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        have hle : (n + 1) * (3 * n + 2) ≤ 2 * m := by
          obtain ⟨k, hk⟩ := two_dvd_pent_neg (n + 1)
          rw [hz0, hsn] at this
          rw [hsn] at hk
          omega
        nlinarith only [hle]
    refine ⟨(x, y, z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, htri⟩
    · exact Prod.ext hax (Prod.ext hby hcz)

/-- Even tail n > 100 in the equivalent ternary quadratic form representation
with automatic oddness and mod-3 invariants recorded. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → Even n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

/-- Odd tail n > 100 in the equivalent ternary quadratic form representation
with automatic oddness and mod-3 invariants recorded. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

theorem main : H1 → H2 → OMA.R_oeis_a254617_R1.H2 := by
  intro h1 h2 n hn _
  have hfilt : ∀ m : ℕ,
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = r m := by
    intro m
    rw [r_eq_ternary m]
    congr 1
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hmem, hsum, ha, _, _, _, _, hb6, hc6⟩
      exact ⟨hmem, hsum, ha, hb6, hc6⟩
    · rintro ⟨hmem, hsum, ha, hb6, hc6⟩
      obtain ⟨hb2, hc2, hb3, hc3⟩ := ternary_auto_invariants hsum ha
      exact ⟨hmem, hsum, ha, hb2, hc2, hb3, hc3, hb6, hc6⟩
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨m, hm, hcard⟩ := h1 n hn hev
    exact ⟨m, hm, by rwa [← hfilt m]⟩
  · obtain ⟨m, hm, hcard⟩ := h2 n hn hod
    exact ⟨m, hm, by rwa [← hfilt m]⟩

end OMA.R_oeis_a254617_R1_H2_R1
