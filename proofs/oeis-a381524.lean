import OMAStatements.S_oeis_a381524
import Mathlib

namespace OMA.A381524

open OMA.S_oeis_a381524

lemma dvd_fact {n k : ℕ} (hk : k ≤ n) :
    ((n - k) / 2).factorial * k.factorial ∣ n.factorial :=
  (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))

lemma coeff_pos {n k : ℕ} (hk : k ≤ n) (hp : (n - k) % 2 = 0) : 0 < hermiteAbsCoeff n k := by
  simp only [hermiteAbsCoeff, if_pos (And.intro hk hp)]
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by positivity) (dvd_fact hk)) (by positivity))
    (by positivity)

lemma key {n k : ℕ} (hk : k + 2 ≤ n) (hp : (n - k) % 2 = 0) :
    hermiteAbsCoeff n (k + 2) * ((k + 1) * (k + 2)) = hermiteAbsCoeff n k * (2 * (n - k)) := by
  obtain ⟨j, hj⟩ : ∃ j, n - k = 2 * (j + 1) := ⟨(n - k) / 2 - 1, by omega⟩
  have e1 : (n - k) / 2 = j + 1 := by omega
  have e2 : (n - (k + 2)) / 2 = j := by omega
  obtain ⟨B, hB⟩ := e1 ▸ dvd_fact (n := n) (k := k) (by omega)
  obtain ⟨A, hA⟩ := e2 ▸ dvd_fact (n := n) (k := k + 2) hk
  unfold hermiteAbsCoeff
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, hp⟩, e1, e2, hj]
  dsimp only
  rw [Nat.div_eq_of_eq_mul_right (by positivity) hB, Nat.div_eq_of_eq_mul_right (by positivity) hA]
  have h := hB.symm.trans hA
  rw [Nat.factorial_succ j, Nat.factorial_succ (k + 1), Nat.factorial_succ k] at h
  have : (j + 1) * B = (k + 2) * (k + 1) * A :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j.factorial * k.factorial) (by linear_combination h)
  rw [pow_add]
  linear_combination (4 * 2 ^ k) * this.symm

lemma least_char {n k : ℕ} (h : IsA381524 n k) :
    k ≤ n ∧ (n - k) % 2 = 0 ∧ 2 * (n - k) ≤ (k + 1) * (k + 2) ∧
      ∀ k' : ℕ, k = k' + 2 → (k' + 1) * (k' + 2) < 2 * (n - k') := by
  obtain ⟨⟨hkn, hmax⟩, hleast⟩ := h
  have hpar : (n - k) % 2 = 0 := by
    by_contra hne
    have := coeff_pos (n := n) (k := n) le_rfl (by simp)
    have := hmax n le_rfl
    simp [hermiteAbsCoeff, hne] at *
    omega
  have hG : 2 * (n - k) ≤ (k + 1) * (k + 2) := by
    by_contra! hnG
    have : 2 ≤ (k + 1) * (k + 2) := by nlinarith
    have hk2 : k + 2 ≤ n := by omega
    have := key hk2 hpar
    have := coeff_pos (n := n) (k := k) hkn hpar
    have := hmax (k + 2) hk2
    nlinarith
  refine ⟨hkn, hpar, hG, ?_⟩
  rintro k' rfl
  by_contra hcon
  have := key hkn (by omega : (n - k') % 2 = 0)
  have := @hleast k' ⟨by omega, fun m hm => (hmax m hm).trans
    (Nat.le_of_mul_le_mul_right (by nlinarith) (by positivity : 0 < (k' + 1) * (k' + 2)))⟩
  omega

end OMA.A381524

open OMA.S_oeis_a381524 OMA.A381524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381524.main := by
  intro n k₁ k₂ h1 h2
  obtain ⟨a1, p1, g1, l1⟩ := least_char h1
  obtain ⟨a2, p2, g2, l2⟩ := least_char h2
  by_contra
  rcases Nat.lt_or_ge k₁ k₂ with h | h
  · obtain ⟨k', rfl⟩ : ∃ k', k₂ = k' + 2 := ⟨k₂ - 2, by omega⟩
    have := Nat.mul_le_mul (by omega : k₁ + 1 ≤ k' + 1) (by omega : k₁ + 2 ≤ k' + 2)
    have := l2 k' rfl
    omega
  · obtain ⟨k', rfl⟩ : ∃ k', k₁ = k' + 2 := ⟨k₁ - 2, by omega⟩
    have := Nat.mul_le_mul (by omega : k₂ + 1 ≤ k' + 1) (by omega : k₂ + 2 ≤ k' + 2)
    have := l1 k' rfl
    omega
