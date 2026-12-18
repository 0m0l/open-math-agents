import OMAStatements.S_oeis_a306746
import Mathlib

namespace OMA.Aux306746

theorem key (m : ℕ) (P : Finset ℕ) (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hpq : p < q)
    (hall : ∀ r ∈ P, r = p ∨ r = q) (hprime : ∀ r ∈ P, r.Prime ∧ ¬ r ∣ 2 * m)
    (hsub : (∏ r ∈ P, (2 * m - r)).primeFactors ⊆ P) (h1 : m < 2 * q) (h2 : q < m) : False := by
  have hprod_ne : ∏ r ∈ P, (2 * m - r) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rcases hall r hr with rfl | rfl <;> omega
  have hfac : ∀ r : ℕ, r.Prime → r ∣ 2 * m - p → r = q := by
    intro r hr hdvd
    have hmem : r ∈ P :=
      hsub (Nat.mem_primeFactors.mpr ⟨hr, hdvd.trans (Finset.dvd_prod_of_mem _ hp), hprod_ne⟩)
    rcases hall r hmem with rfl | rfl
    · exfalso
      apply (hprime r hp).2
      have h3 : 2 * m = (2 * m - r) + r := by omega
      rw [h3]
      exact dvd_add hdvd dvd_rfl
    · rfl
  have hn0 : 2 * m - p ≠ 0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hn0 (fun {d} hd hdv => hfac d hd hdv)
  obtain ⟨k, hk⟩ : ∃ k, 2 * m - p = q ^ k := ⟨_, hpow⟩
  have hqp := (hprime q hq).1
  have hpp := (hprime p hp).1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (hprime 2 hq).2 (dvd_mul_right 2 m)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hprime 2 hp).2 (dvd_mul_right 2 m)
  have hp3 : 2 ≤ p := hpp.two_le
  rcases k with _ | _ | k
  · rw [pow_zero] at hk
    omega
  · rw [zero_add, pow_one] at hk
    omega
  · have hsq : q * q ≤ 2 * m - p := by
      rw [hk]
      calc q * q = q ^ 2 := by ring
        _ ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq4 : q < 4 := by
      by_contra hcon
      have h4 : 4 ≤ q := by omega
      have h5 : 4 * q ≤ q * q := Nat.mul_le_mul_right q h4
      omega
    omega

end OMA.Aux306746

theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  intro m hG
  obtain ⟨⟨P, ⟨hprime, hsub, hne, hlt1, hlt2⟩, hcard⟩, -⟩ := hG
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hx : x ∈ ({x, y} : Finset ℕ) := by simp
  have hy : y ∈ ({x, y} : Finset ℕ) := by simp
  have hqmem := Finset.max'_mem _ hne
  have hxle := Finset.le_max' _ x hx
  have hyle := Finset.le_max' _ y hy
  generalize Finset.max' _ hne = q at hqmem hxle hyle hlt1 hlt2
  have hall : ∀ r ∈ ({x, y} : Finset ℕ), r = x ∨ r = y := by
    intro r hr
    simpa using hr
  have hq' := hqmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
  rcases hq' with h | h
  · refine OMA.Aux306746.key m _ y q hy hqmem (by omega) ?_ hprime hsub hlt1 hlt2
    intro r hr
    rcases hall r hr with h1 | h1
    · right; omega
    · left; exact h1
  · refine OMA.Aux306746.key m _ x q hx hqmem (by omega) ?_ hprime hsub hlt1 hlt2
    intro r hr
    rcases hall r hr with h1 | h1
    · left; exact h1
    · right; omega
