import OMAStatements.S_mo_57697
import Mathlib

namespace M57697P

open PowerSeries OMA.S_mo_57697

variable {R : Type} [Semiring R]

def E (n : ℕ) (A B : PowerSeries R) : Prop := ∀ i < n, coeff i A = coeff i B

theorem E_mono {n m : ℕ} {A B : PowerSeries R} (h : E n A B) (hm : m ≤ n) : E m A B :=
  fun i hi => h i (by omega)

theorem E_add {n : ℕ} {A B C D : PowerSeries R} (h1 : E n A B) (h2 : E n C D) :
    E n (A + C) (B + D) := by
  intro i hi
  rw [map_add, map_add, h1 i hi, h2 i hi]

theorem E_mul {n : ℕ} {A B C D : PowerSeries R} (h1 : E n A B) (h2 : E n C D) :
    E n (A * C) (B * D) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  dsimp only
  rw [h1 p (by omega), h2 q (by omega)]

theorem E_pow {n : ℕ} {A B : PowerSeries R} (h : E n A B) : ∀ e : ℕ, E n (A ^ e) (B ^ e)
  | 0 => fun i _ => by simp
  | e + 1 => by rw [pow_succ, pow_succ]; exact E_mul (E_pow h e) h

theorem E_eval {n : ℕ} {A B : PowerSeries R} (h : E n A B) (Q : Polynomial (PowerSeries R)) :
    E n (Q.eval A) (Q.eval B) := by
  intro i hi
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact E_mul (fun _ _ => rfl) (E_pow h e) i hi

theorem E_shift {n : ℕ} {A B C D : PowerSeries R} (hA : constantCoeff A = 0)
    (hB : constantCoeff B = 0) (h1 : E (n + 1) A B) (h2 : E n C D) :
    E (n + 1) (A * C) (B * D) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  dsimp only
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hA, hB,
      zero_mul, zero_mul]
  · rw [h1 p (by omega), h2 q (by omega)]

theorem E_sq {n : ℕ} {A B : PowerSeries R} (hA : constantCoeff A = 0)
    (hB : constantCoeff B = 0) (h : E n A B) : E (n + 1) (A * A) (B * B) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  dsimp only
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hA, hB,
      zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hA, hB,
      mul_zero, mul_zero]
  · rw [h p (by omega), h q (by omega)]

theorem rhs_const (P : PowerSeries R) (Q S : Polynomial (PowerSeries R)) (hP : constantCoeff P = 0)
    (A : PowerSeries R) (hA : constantCoeff A = 0) : constantCoeff (rhs P Q S A) = 0 := by
  simp [rhs, hP, hA]

theorem E_rhs (P : PowerSeries R) (Q S : Polynomial (PowerSeries R)) {n : ℕ} {A B : PowerSeries R}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) (h : E n A B) :
    E (n + 1) (rhs P Q S A) (rhs P Q S B) := by
  unfold rhs
  refine E_add (E_add (fun _ _ => rfl) ?_) ?_
  · exact E_shift (by simp) (by simp) (fun _ _ => rfl) (E_eval h Q)
  · rw [pow_two, pow_two]
    exact E_shift (by simp [hA]) (by simp [hB]) (E_sq hA hB h) (E_eval h S)

end M57697P

open PowerSeries M57697P in
theorem OMA.solution : type_of% @OMA.S_mo_57697.main := by
  intro R _ P Q S hP
  let Ys : ℕ → PowerSeries R := fun j => Nat.rec 0 (fun _ Y => OMA.S_mo_57697.rhs P Q S Y) j
  have hYs0 : Ys 0 = 0 := rfl
  have hYsS : ∀ j, Ys (j + 1) = OMA.S_mo_57697.rhs P Q S (Ys j) := fun j => rfl
  have hc : ∀ j, constantCoeff (Ys j) = 0 := by
    intro j
    induction j with
    | zero => rw [hYs0, map_zero]
    | succ j ih => rw [hYsS]; exact rhs_const P Q S hP _ ih
  have hstep : ∀ j, E j (Ys j) (Ys (j + 1)) := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih => rw [hYsS j, hYsS (j + 1)]; exact E_rhs P Q S (hc j) (hc (j + 1)) ih
  have hstab : ∀ i j, i < j → ∀ d, coeff i (Ys j) = coeff i (Ys (j + d)) := by
    intro i j hij d
    induction d with
    | zero => rfl
    | succ d ih => rw [ih, ← add_assoc]; exact hstep (j + d) i (by omega)
  let Y : PowerSeries R := mk fun i => coeff i (Ys (i + 1))
  have hYE : ∀ j, E j Y (Ys j) := by
    intro j i hi
    simp only [Y, coeff_mk]
    have := hstab i (i + 1) (by omega) (j - (i + 1))
    rw [this]
    congr 2
    omega
  have hYc : constantCoeff Y = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [Y, coeff_mk, zero_add]
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hc 1
  refine ⟨Y, ⟨hYc, ?_⟩, ?_⟩
  · ext i
    have h1 := E_rhs P Q S hYc (hc (i + 1)) (hYE (i + 1)) i (by omega)
    rw [h1, ← hYsS (i + 1)]
    exact hYE (i + 2) i (by omega)
  · rintro Z ⟨hZc, hZ⟩
    have key : ∀ n, E n Z Y := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        rw [hZ, show Y = OMA.S_mo_57697.rhs P Q S Y from ?_]
        · exact E_rhs P Q S hZc hYc ih
        · ext i
          have h1 := E_rhs P Q S hYc (hc (i + 1)) (hYE (i + 1)) i (by omega)
          rw [h1, ← hYsS (i + 1)]
          exact hYE (i + 2) i (by omega)
    ext i
    exact key (i + 1) i (by omega)
