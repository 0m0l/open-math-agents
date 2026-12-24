import OMAReductions.R_oeis_a230667_R1

-- Reduction oeis-a230667.R1.H2.R2 of step oeis-a230667.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a230667_R1_H2_R2

open OMA.S_oeis_a230667

/- In six consecutive odd numbers there are two multiples of three, 3u and
   3(u+2). The indicated multiple of five is 5v. All three cofactors must
   fail the base-two Fermat test, even if some of the terms coincide.
   Source: https://oeis.org/A230667 -/
def H1 : Prop :=
  ∀ m u v : ℕ, 77 ≤ m → m % 20 = 3 → m + 2 = 5*v →
    m ≤ 3*u → 3*u ≤ m+4 → ¬ Good u → ¬ Good (u+2) → ¬ Good v →
    ¬ ∀ i < 6, Good (m + 2*i)

def H2 : Prop :=
  ∀ m u v : ℕ, 77 ≤ m → m % 20 = 17 → m + 8 = 5*v →
    m ≤ 3*u → 3*u ≤ m+4 → ¬ Good u → ¬ Good (u+2) → ¬ Good v →
    ¬ ∀ i < 6, Good (m + 2*i)

-- A good cofactor q of a good product d*q must divide 2^(d-1)-1.
lemma cofactor (d q : ℕ) (hd : 1 < d) (hq : 1 < q) (ho : Odd q)
    (hx : Good (d*q)) (h : Good q) : 2^(d-1) % q = 1 := by
  have hqfer : 2^(q-1) % q = 1 := by
    rcases h with hp | hh
    · have e := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
      rw [Nat.totient_prime hp] at e
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq] using e
    · exact hh.2
  have dvd : q ∣ d*q := dvd_mul_left q d
  have e : 2^(d*q-1) % q = 1 := by
    rcases hx with hp | hh
    · have lt : q < d*q := by nlinarith
      rcases (Nat.dvd_prime hp).mp dvd with h | h <;> omega
    · rw [← Nat.mod_mod_of_dvd _ dvd, hh.2, Nat.mod_eq_of_lt hq]
  have he : d*q-1 = (q-1)*d + (d-1) := by
    rw [Nat.sub_mul, one_mul, mul_comm q d]
    have : d ≤ d*q := by nlinarith
    omega
  rw [he, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hqfer,
    one_pow, Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod] at e
  exact e

lemma small (m : ℕ) (hm : 17 ≤ m) (hm' : m < 77)
    (hr : m % 20 = 3 ∨ m % 20 = 17) (run : ∀ i < 6, Good (m + 2*i)) : False := by
  have h : m = 17 ∨ m = 23 ∨ m = 37 ∨ m = 43 ∨ m = 57 ∨ m = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by unfold Good; decide : ¬ Good 21) (run 2 (by decide))
  · exact (by unfold Good; decide : ¬ Good 25) (run 1 (by decide))
  · exact (by unfold Good; decide : ¬ Good 39) (run 1 (by decide))
  · exact (by unfold Good; decide : ¬ Good 45) (run 1 (by decide))
  · exact (by unfold Good; decide : ¬ Good 57) (run 0 (by decide))
  · exact (by unfold Good; decide : ¬ Good 63) (run 0 (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a230667_R1.H2 := by
  intro h1 h2 m hm hr run
  by_cases hs : m < 77
  · exact small m hm hs hr run
  obtain ⟨i,hi,hu⟩ : ∃ i : ℕ, i < 3 ∧ 3 ∣ m+2*i := by
    by_cases h : m % 3 = 0
    · exact ⟨0, by decide, by omega⟩
    by_cases h' : m % 3 = 1
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  obtain ⟨u,eu⟩ := hu
  have bad (d q j : ℕ) (hd : d = 3 ∨ d = 5) (hj : j < 6)
      (eq : m+2*j = d*q) : ¬ Good q := by
    intro hq
    have hg := run j hj
    rw [eq] at hg
    rcases hd with rfl | rfl
    · have h := cofactor 3 q (by decide) (by omega) (by rw [Nat.odd_iff]; omega) hg hq
      rw [Nat.mod_eq_of_lt (show 2^(3-1) < q by norm_num; omega)] at h
      norm_num at h
    · have h := cofactor 5 q (by decide) (by omega) (by rw [Nat.odd_iff]; omega) hg hq
      rw [Nat.mod_eq_of_lt (show 2^(5-1) < q by norm_num; omega)] at h
      norm_num at h
  have a := bad 3 u i (Or.inl rfl) (by omega) eu
  have b := bad 3 (u+2) (i+3) (Or.inl rfl) (by omega) (by omega)
  rcases hr with h | h
  · obtain ⟨v,hv⟩ : 5 ∣ m+2 := by omega
    exact h1 m u v (by omega) h hv (by omega) (by omega) a b
      (bad 5 v 1 (Or.inr rfl) (by decide) hv) run
  · obtain ⟨v,hv⟩ : 5 ∣ m+8 := by omega
    exact h2 m u v (by omega) h hv (by omega) (by omega) a b
      (bad 5 v 4 (Or.inr rfl) (by decide) hv) run

end OMA.R_oeis_a230667_R1_H2_R2
