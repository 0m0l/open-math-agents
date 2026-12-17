import OMAReductions.R_oeis_a258661_R1

/-! A four-term window has two even numbers spaced by two. The residue
class of the first even number leaves two even representation problems. -/

namespace OMA.R_oeis_a258661_R1_H2_R1

open OMA.S_oeis_a258661

/-- An unrepresented multiple of six in the tail is a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n % 6 = 0 → ¬ Rep n → ∃ a : ℕ, n = a ^ 2

/-- Every sufficiently large integer two modulo six is represented. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n → n % 6 = 2 → Rep n

theorem main : H1 → H2 → OMA.R_oeis_a258661_R1.H2 := by
  intro squares two m hm hbad
  let x := m + m % 2
  have hxm : m ≤ x := by dsimp [x]; omega
  have hxe : x % 2 = 0 := by dsimp [x]; omega
  have hx : ¬ Rep x := by
    by_cases he : m % 2 = 0
    · simpa [x, he] using hbad.2.1
    · have : m % 2 = 1 := by omega
      simpa [x, this] using hbad.2.2.1
  have hy : ¬ Rep (x + 2) := by
    by_cases he : m % 2 = 0
    · simpa [x, he] using hbad.2.2.2.1
    · have : m % 2 = 1 := by omega
      simpa [x, this, Nat.add_assoc] using hbad.2.2.2.2
  have hcase : x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 := by omega
  rcases hcase with h0 | h2 | h4
  · exact False.elim (hy (two (x + 2) (by omega) (by omega)))
  · exact False.elim (hx (two x (hm.trans_le hxm) h2))
  obtain ⟨a, ha⟩ := squares (x + 2) (by omega) (by omega) hy
  have h6 : 6 ∣ a ^ 2 := Nat.dvd_of_mod_eq_zero (by rw [← ha]; omega)
  have h2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 6).trans h6)
  have h3 : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans h6)
  have hd : 6 ∣ a := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_pow] at ha
  have hkpos : 0 < k := by
    by_contra! hz
    have he : k = 0 := by omega
    simp [he] at ha
  refine ⟨k, hkpos, ?_⟩
  change m + 2 = 6 ^ 2 * k ^ 2 ∨ m + 3 = 6 ^ 2 * k ^ 2
  dsimp [x] at ha
  omega

end OMA.R_oeis_a258661_R1_H2_R1
