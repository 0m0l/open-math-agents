import OMAStatements.S_mo_341357
import Mathlib

-- Problem: arithmetic of c = 2 mod 4 under the Hasse bound (MathOverflow 341357)
-- Credit: @yhay81
-- Write c = N k with k ≠ 0, so N² ≤ N² k² = c² ≤ 4N; for odd p, c = p k with k² ≤ 4 (resp.
-- p k² ≤ 4) and c ≡ 2 (mod 4) excludes k ∈ {0, ±1}.

namespace OMA.S_mo_341357.Pf

theorem part1 (c N : ℤ) (hN : 1 ≤ N) (hc : c ^ 2 ≤ 4 * N) (hd : N ∣ c) (h0 : c ≠ 0) : N ≤ 4 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at h0
  have hk2 : 1 ≤ k ^ 2 := by
    have : 0 < k ^ 2 := by positivity
    omega
  have e : (N * k) ^ 2 = N * (N * k ^ 2) := by ring
  have h1 : N * (N * k ^ 2) ≤ N * 4 := by rw [← e]; linarith
  have h2 : N * k ^ 2 ≤ 4 := le_of_mul_le_mul_left h1 (by omega)
  nlinarith

lemma odd_p (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (p : ℤ) % 2 = 1 := by
  have := hp.eq_one_or_self_of_dvd 2
  have ho : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      rcases this (Nat.dvd_of_mod_eq_zero h) with h' | h'
      · omega
      · exact h2 h'.symm
    · exact h
  omega

theorem part2 (p : ℕ) (c : ℤ) (hp : p.Prime) (h2 : p ≠ 2) (hc : c ^ 2 ≤ 4 * p) (h4 : c % 4 = 2) :
    ¬ (p : ℤ) ∣ c := by
  rintro ⟨k, rfl⟩
  have ho := odd_p p hp h2
  have hp3 : (3 : ℤ) ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := h2
    omega
  have hk : k ≠ 0 := by rintro rfl; simp at h4
  have hk2 : 1 ≤ k ^ 2 := by
    have : 0 < k ^ 2 := by positivity
    omega
  have hkk : k ^ 2 = 1 := by
    have : (p : ℤ) * (p * k ^ 2) ≤ p * 4 := by nlinarith
    have : (p : ℤ) * k ^ 2 ≤ 4 := le_of_mul_le_mul_left this (by omega)
    nlinarith
  have : k = 1 ∨ k = -1 := by
    have : (k - 1) * (k + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases this with rfl | rfl <;> omega

theorem part3 (p : ℕ) (c : ℤ) (hp : p.Prime) (h2 : p ≠ 2) (hc : c ^ 2 ≤ 4 * (p : ℤ) ^ 2)
    (h4 : c % 4 = 2) (hd : (p : ℤ) ∣ c) : c = 2 * p ∨ c = -2 * p := by
  obtain ⟨k, rfl⟩ := hd
  have ho := odd_p p hp h2
  have hp0 : (0 : ℤ) < p := by have := hp.pos; omega
  have hk : k ^ 2 ≤ 4 := by
    have : (p : ℤ) ^ 2 * k ^ 2 ≤ p ^ 2 * 4 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hlo : -2 ≤ k := by nlinarith
  have hhi : k ≤ 2 := by nlinarith
  interval_cases k
  · right; ring
  · exfalso; omega
  · exfalso; simp at h4
  · exfalso; omega
  · left; ring

end OMA.S_mo_341357.Pf

theorem OMA.solution : type_of% @OMA.S_mo_341357.main :=
  ⟨OMA.S_mo_341357.Pf.part1, OMA.S_mo_341357.Pf.part2, OMA.S_mo_341357.Pf.part3⟩
