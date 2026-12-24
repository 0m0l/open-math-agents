import OMAReductions.R_mse_5153990_R2_H2_R1

namespace OMA.R_mse_5153990_R2_H2_R1_H1_R1

open OMA.S_mse_5153990 (IsPythagorean)

private lemma even_of_isPythagorean {N : ℕ} (hN : IsPythagorean N) : 2 ∣ N := by
  rcases hN with ⟨_, a, b, c, _, _, _, hpyth, hab⟩
  have h4 : 4 ∣ a * b := by
    have hsq_mod4 : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      intro x
      have hx : x = 2 * (x / 2) + x % 2 := by omega
      rw [hx]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> rw [h]
      · left; ring_nf; omega
      · right; ring_nf; omega
    have hsq_mod8 : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 8 = 1 := by
      intro x hx
      have hx' : x = 2 * (x / 2) + 1 := by omega
      rw [hx']
      have : (2 * (x / 2) + 1) ^ 2 = 4 * ((x / 2) * (x / 2 + 1)) + 1 := by ring
      have hev : 2 ∣ (x / 2) * (x / 2 + 1) := by
        rcases Nat.even_or_odd (x / 2) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (x / 2 + 1), by rw [ht]; ring⟩
        · exact ⟨(x / 2) * (t + 1), by rw [ht]; ring⟩
      omega
    rcases Nat.even_or_odd a with ⟨ka, hka⟩ | hao
    · rcases Nat.even_or_odd b with ⟨kb, hkb⟩ | hbo
      · exact ⟨ka * kb, by rw [hka, hkb]; ring⟩
      · have hco : c % 2 = 1 := by
          have ha2 : a ^ 2 % 2 = 0 := by rw [hka]; ring_nf; omega
          have hb2 : b ^ 2 % 2 = 1 := by have := hsq_mod8 b (Nat.odd_iff.mp hbo); omega
          have hc2 : c ^ 2 % 2 = 1 := by omega
          by_contra hc
          have hce : c % 2 = 0 := by omega
          have : c ^ 2 % 2 = 0 := by rw [show c = 2 * (c / 2) by omega]; ring_nf; omega
          omega
        have hb8 := hsq_mod8 b (Nat.odd_iff.mp hbo)
        have hc8 := hsq_mod8 c hco
        have ha8 : (2 * ka) ^ 2 % 8 = 0 := by rw [show 2 * ka = a by omega]; omega
        have hka_even : 2 ∣ ka := by
          have : (4 * ka ^ 2) % 8 = 0 := by simpa [show (2 * ka) ^ 2 = 4 * ka ^ 2 by ring] using ha8
          have hk2 : ka ^ 2 % 2 = 0 := by omega
          rcases Nat.even_or_odd ka with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t, by omega⟩
          · rw [ht] at hk2; ring_nf at hk2; omega
        rcases hka_even with ⟨t, ht⟩
        exact ⟨t * b, by rw [hka, ht]; ring⟩
    · rcases Nat.even_or_odd b with ⟨kb, hkb⟩ | hbo
      · have hco : c % 2 = 1 := by
          have hb2 : b ^ 2 % 2 = 0 := by rw [hkb]; ring_nf; omega
          have ha2 : a ^ 2 % 2 = 1 := by have := hsq_mod8 a (Nat.odd_iff.mp hao); omega
          have hc2 : c ^ 2 % 2 = 1 := by omega
          by_contra hc
          have hce : c % 2 = 0 := by omega
          have : c ^ 2 % 2 = 0 := by rw [show c = 2 * (c / 2) by omega]; ring_nf; omega
          omega
        have ha8 := hsq_mod8 a (Nat.odd_iff.mp hao)
        have hc8 := hsq_mod8 c hco
        have hb8 : (2 * kb) ^ 2 % 8 = 0 := by rw [show 2 * kb = b by omega]; omega
        have hkb_even : 2 ∣ kb := by
          have : (4 * kb ^ 2) % 8 = 0 := by simpa [show (2 * kb) ^ 2 = 4 * kb ^ 2 by ring] using hb8
          have hk2 : kb ^ 2 % 2 = 0 := by omega
          rcases Nat.even_or_odd kb with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t, by omega⟩
          · rw [ht] at hk2; ring_nf at hk2; omega
        rcases hkb_even with ⟨t, ht⟩
        exact ⟨a * t, by rw [hkb, ht]; ring⟩
      · have ha4 := hsq_mod8 a (Nat.odd_iff.mp hao)
        have hb4 := hsq_mod8 b (Nat.odd_iff.mp hbo)
        have hc4 := hsq_mod4 c
        omega
  rcases h4 with ⟨t, ht⟩
  exact ⟨t, by omega⟩

private lemma fib_mod2_period (n : ℕ) :
    Nat.fib (n + 3) % 2 = Nat.fib n % 2 ∧ Nat.fib (n + 4) % 2 = Nat.fib (n + 1) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have e1 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
      rw [show n + 5 = (n + 3) + 2 by omega, Nat.fib_add_two]
    have e2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [show n + 1 + 4 = n + 5 by omega, show n + 1 + 1 = n + 2 by omega, e1, e2]
    omega

private lemma fib_even_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  have hmod : Nat.fib n % 2 = Nat.fib (n % 3) % 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h3 : n < 3
      · rw [Nat.mod_eq_of_lt h3]
      · have hstep := (fib_mod2_period (n - 3)).1
        rw [show n - 3 + 3 = n by omega] at hstep
        rw [hstep, ih (n - 3) (by omega), show n % 3 = (n - 3) % 3 by omega]
  have hlt : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hlt with h | h | h
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod, h]; decide
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod, h]; decide
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod, h]; decide

/-- Case `k % 12 = 0` of `mse-5153990.R2.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 12 = 0 → ¬ IsPythagorean (Nat.fib (4 * k))

/-- Case `k % 12 = 6` of `mse-5153990.R2.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 12 = 6 → ¬ IsPythagorean (Nat.fib (4 * k))

theorem main : H1 → H2 → OMA.R_mse_5153990_R2_H2_R1.H1 := by
  intro h1 h2 k hk hp
  by_cases h3 : 3 ∣ k
  · have hmod12 : k % 12 = 0 ∨ k % 12 = 6 := by
      rcases Nat.even_iff.mp hk with h2
      omega
    rcases hmod12 with h | h
    · exact h1 k h hp
    · exact h2 k h hp
  · have hev : 2 ∣ Nat.fib (4 * k) := even_of_isPythagorean hp
    have hd3 : 3 ∣ 4 * k := (fib_even_iff_three_dvd (4 * k)).mp hev
    exact h3 (by omega)

end OMA.R_mse_5153990_R2_H2_R1_H1_R1
