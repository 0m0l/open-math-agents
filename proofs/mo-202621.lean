import OMAStatements.S_mo_202621
import Mathlib

open MvPolynomial

theorem OMA.ndvd_202621 : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 := by
  rintro ⟨c, hc⟩
  have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℚ) else 1)) hc
  simp at this

theorem OMA.dvd_202621 (q : MvPolynomial (Fin 2) ℚ) (n : ℕ)
    (h : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ q * (X 1) ^ n) : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ q := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ, ← mul_assoc] at h
    rcases (X_prime (R := ℚ) (i := (0 : Fin 2))).dvd_or_dvd h with h | h
    · exact h
    · exact absurd h OMA.ndvd_202621

theorem OMA.p1_202621 (p q : MvPolynomial (Fin 2) ℚ) :
    p * X 0 ^ 2 + q * (X 0 * X 1) = 0 ↔ ∃ r, p = r * X 1 ∧ q = -(r * X 0) := by
  constructor
  · intro h
    have hx : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero _
    have h1 : p * X 0 + q * X 1 = 0 := by
      have : X 0 * (p * X 0 + q * X 1) = 0 := by rw [← h]; ring
      exact (mul_eq_zero.mp this).resolve_left hx
    have hd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ q * X 1 ^ 1 := ⟨-p, by linear_combination h1⟩
    obtain ⟨r', hr'⟩ := OMA.dvd_202621 q 1 hd
    refine ⟨-r', ?_, by rw [hr']; ring⟩
    have : X 0 * (p + r' * X 1) = 0 := by linear_combination h1 - X 1 * hr'
    have := (mul_eq_zero.mp this).resolve_left hx
    linear_combination this
  · rintro ⟨r, rfl, rfl⟩
    ring

theorem OMA.p2_202621 (p q : MvPolynomial (Fin 2) ℚ) :
    p * X 0 ^ 2 + q * X 1 ^ 2 = 0 ↔ ∃ r, p = r * X 1 ^ 2 ∧ q = -(r * X 0 ^ 2) := by
  constructor
  · intro h
    have hx : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero _
    have hd : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ q * X 1 ^ 2 := ⟨-(p * X 0), by linear_combination h⟩
    obtain ⟨q1, hq1⟩ := OMA.dvd_202621 q 2 hd
    have h1 : p * X 0 + q1 * X 1 ^ 2 = 0 := by
      have : X 0 * (p * X 0 + q1 * X 1 ^ 2) = 0 := by linear_combination h - X 1 ^ 2 * hq1
      exact (mul_eq_zero.mp this).resolve_left hx
    have hd2 : (X 0 : MvPolynomial (Fin 2) ℚ) ∣ q1 * X 1 ^ 2 := ⟨-p, by linear_combination h1⟩
    obtain ⟨q2, hq2⟩ := OMA.dvd_202621 q1 2 hd2
    refine ⟨-q2, ?_, by rw [hq1, hq2]; ring⟩
    have : X 0 * (p + q2 * X 1 ^ 2) = 0 := by linear_combination h1 - X 1 ^ 2 * hq2
    have := (mul_eq_zero.mp this).resolve_left hx
    linear_combination this
  · rintro ⟨r, rfl, rfl⟩
    ring

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨OMA.p1_202621, OMA.p2_202621, ⟨X 1, -X 0, X_ne_zero _, ?_, ?_, by ring⟩, ?_⟩
  · exact totalDegree_X _
  · rw [totalDegree_neg]; exact totalDegree_X _
  · intro p q hp h
    obtain ⟨r, rfl, -⟩ := (OMA.p2_202621 p q).mp h
    have hr : r ≠ 0 := by rintro rfl; simp at hp
    have hy : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    rw [totalDegree_mul_of_isDomain hr hy, totalDegree_X_pow]
    omega
