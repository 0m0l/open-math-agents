import OMAStatements.S_mo_309316
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_309316

private lemma E_factor {k m : ℕ} (p : Fin k → ℝ) (q : Fin m → ℝ)
    (f : Fin k → ℝ) (g h : Fin m → ℝ) :
    E p q (fun i a b => f i * g a * h b) =
      (∑ i : Fin k, p i * f i) * (∑ a : Fin m, q a * g a) * (∑ b : Fin m, q b * h b) := by
  unfold E
  have h1 : ∀ i : Fin k, ∀ a : Fin m, ∀ b : Fin m,
      p i * q a * q b * (f i * g a * h b) =
        (p i * f i) * ((q a * g a) * (q b * h b)) := fun i a b => by ring
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_309316.main := by
  intro k m p s q Z hp hp1 hq1 hZ0 hZ2
  dsimp only
  set μV : ℝ := ∑ i : Fin k, p i * (s i) ^ 2
  have hEX1 : E p q (fun i a _ => s i * Z a) = 0 := by
    have h := E_factor p q s Z (fun _ => 1)
    have heq : E p q (fun i a _ => s i * Z a) = E p q (fun i a b => s i * Z a * (1 : ℝ)) := by
      unfold E; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [heq, h, hZ0, mul_zero, zero_mul]
  have hEX12 : E p q (fun i a b => (s i * Z a) * (s i * Z b)) = 0 := by
    have h := E_factor p q (fun i => (s i) ^ 2) Z Z
    have heq : E p q (fun i a b => (s i * Z a) * (s i * Z b)) =
        E p q (fun i a b => (s i) ^ 2 * Z a * Z b) := by
      unfold E; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [heq, h, hZ0, mul_zero]
  have hEX1sq : E p q (fun i a _ => (s i * Z a) ^ 2) = μV := by
    have h := E_factor p q (fun i => (s i) ^ 2) (fun a => (Z a) ^ 2) (fun _ => 1)
    have heq : E p q (fun i a _ => (s i * Z a) ^ 2) =
        E p q (fun i a b => (s i) ^ 2 * (Z a) ^ 2 * (1 : ℝ)) := by
      unfold E; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [heq, h, hZ2]
    simp only [mul_one, hq1]
    rfl
  have hEX2sq : E p q (fun i _ b => (s i * Z b) ^ 2) = μV := by
    have h := E_factor p q (fun i => (s i) ^ 2) (fun _ => 1) (fun b => (Z b) ^ 2)
    have heq : E p q (fun i _ b => (s i * Z b) ^ 2) =
        E p q (fun i a b => (s i) ^ 2 * (1 : ℝ) * (Z b) ^ 2) := by
      unfold E; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [heq, h, hZ2]
    simp only [mul_one, hq1]
    rfl
  have hEprod : E p q (fun i a b => (s i * Z a) ^ 2 * (s i * Z b) ^ 2) =
      ∑ i : Fin k, p i * (s i) ^ 4 := by
    have h := E_factor p q (fun i => (s i) ^ 4) (fun a => (Z a) ^ 2) (fun b => (Z b) ^ 2)
    have heq : E p q (fun i a b => (s i * Z a) ^ 2 * (s i * Z b) ^ 2) =
        E p q (fun i a b => (s i) ^ 4 * (Z a) ^ 2 * (Z b) ^ 2) := by
      unfold E; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [heq, h, hZ2, mul_one, mul_one]
  have hvar : (∑ i : Fin k, p i * (s i) ^ 4) - μV * μV =
      ∑ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 := by
    have hexp : ∀ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 =
        p i * (s i) ^ 4 - 2 * μV * (p i * (s i) ^ 2) + μV ^ 2 * p i := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp1]
    change (∑ i : Fin k, p i * (s i) ^ 4) - μV * μV =
      (∑ i : Fin k, p i * (s i) ^ 4) - 2 * μV * μV + μV ^ 2 * 1
    ring
  have hnn : 0 ≤ ∑ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  refine ⟨hEX1, hEX12, hEX1sq, hEX2sq, by rw [hEprod, hvar], hnn, ?_⟩
  constructor
  · intro h0 i hpi
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp j) (sq_nonneg ((s j) ^ 2 - μV)))).mp h0 i (Finset.mem_univ i)
    have hsq0 : ((s i) ^ 2 - μV) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left hpi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hall
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_lt_of_le (hp i) with hpi0 | hpi
    · rw [← hpi0, zero_mul]
    · rw [hall i hpi, sub_self, zero_pow (by norm_num), mul_zero]
