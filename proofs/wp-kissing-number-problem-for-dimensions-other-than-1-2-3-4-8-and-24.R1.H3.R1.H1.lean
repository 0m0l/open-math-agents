import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1
import Mathlib

namespace Q27Kissing7

open Finset

theorem gram {κ P : Type*} [Fintype κ] [Fintype P] (z : κ → P → ℝ) :
    ∑ p, ∑ q, (∑ i, z i p * z i q) ^ 2 = ∑ i, ∑ j, (∑ p, z i p * z j p) ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  calc _ = ∑ p, ∑ i, ∑ q, ∑ j, z i p * z i q * (z j p * z j q) :=
        sum_congr rfl fun p _ => sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, z i p * z i q * (z j p * z j q) :=
        sum_congr rfl fun p _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ p, ∑ j, ∑ q, z i p * z i q * (z j p * z j q) := sum_comm
    _ = ∑ i, ∑ j, ∑ p, ∑ q, z i p * z i q * (z j p * z j q) :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by ring

theorem swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm

section
variable {m : ℕ} (y : Fin m → Fin 7 → ℝ)

/-- Second moment matrix. -/
def A (c d : Fin 7) : ℝ := ∑ i, y i c * y i d

/-- Fourth moment tensor. -/
def M (a b c d : Fin 7) : ℝ := ∑ i, y i a * y i b * y i c * y i d

/-- The three pairings of the identity with the second moment matrix. -/
def S (a b c d : Fin 7) : ℝ :=
  (if a = b then A y c d else 0) + (if a = c then A y b d else 0) +
    (if a = d then A y b c else 0)

def K : ℝ := ∑ c, ∑ d, A y c d ^ 2

theorem trace_M (hy : ∀ i, ∑ a, y i a ^ 2 = 1) (b d : Fin 7) :
    ∑ a, M y a a b d = A y b d := by
  unfold M A
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show ∑ a, y i a * y i a * y i b * y i d = ∑ a, y i a ^ 2 * (y i b * y i d) from
    sum_congr rfl fun a _ => by ring, ← sum_mul, hy i, one_mul]

theorem MS (hy : ∀ i, ∑ a, y i a ^ 2 = 1) :
    ∑ a, ∑ b, ∑ c, ∑ d, M y a b c d * S y a b c d = 3 * K y := by
  simp only [S, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, if_true]
  have hM2 : ∀ a b c, M y a b a c = M y a a b c := fun a b c => by
    unfold M; exact sum_congr rfl fun i _ => by ring
  have hM3 : ∀ a b c, M y a b c a = M y a a b c := fun a b c => by
    unfold M; exact sum_congr rfl fun i _ => by ring
  have T : ∑ a, ∑ b, ∑ c, M y a a b c * A y b c = K y := by
    rw [swap3]; unfold K
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [← sum_mul, trace_M y hy, sq]
  simp only [hM2, hM3]
  rw [T]; ring

theorem SS : ∑ a, ∑ b, ∑ c, ∑ d, S y a b c d ^ 2 = 27 * K y := by
  simp only [S, add_sq, mul_add, add_mul, sum_add_distrib, ite_pow, mul_ite, ite_mul, mul_zero,
    zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hA : ∀ c d, A y c d = A y d c := fun c d => by
    unfold A; exact sum_congr rfl fun i _ => by ring
  have e1 : ∑ x, ∑ x_1, 2 * A y x x_1 * A y x x_1 = 2 * K y := by
    unfold K; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun x1 _ => by ring
  have e2 : ∑ x, ∑ x_1, 2 * A y x_1 x * A y x x_1 = 2 * K y := by
    rw [← e1]; exact sum_congr rfl fun x _ => sum_congr rfl fun x1 _ => by rw [hA x1 x]
  have e3 : ∑ x, ∑ x_1, 2 * A y x_1 x * A y x_1 x = 2 * K y := by
    rw [sum_comm]; exact e1
  have e0 : ∑ _x : Fin 7, ∑ x, ∑ x_1, A y x x_1 ^ 2 = 7 * K y := by
    simp [K]
  rw [e0, e1, e2, e3]; ring

theorem MM : ∑ a, ∑ b, ∑ c, ∑ d, M y a b c d ^ 2 =
    ∑ i, ∑ j, (∑ a, y i a * y j a) ^ 4 := by
  have h := gram (fun i (p : Fin 7 × Fin 7) => y i p.1 * y i p.2)
  simp only [Fintype.sum_prod_type] at h
  have hl : ∀ a b c d, (∑ i, y i a * y i b * (y i c * y i d)) = M y a b c d := fun a b c d => by
    unfold M; exact sum_congr rfl fun i _ => by ring
  simp only [hl] at h
  rw [h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  congr 1
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem KK : K y = ∑ i, ∑ j, (∑ a, y i a * y j a) ^ 2 := gram y

theorem K_ge (hy : ∀ i, ∑ a, y i a ^ 2 = 1) : (m : ℝ) ^ 2 ≤ 7 * K y := by
  have htr : ∑ c, A y c c = m := by
    unfold A; rw [sum_comm]
    simp only [← sq, hy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 7))) (f := fun c => A y c c)
  rw [htr, card_univ, Fintype.card_fin] at h1
  have h2 : ∑ c, A y c c ^ 2 ≤ K y := by
    unfold K
    exact sum_le_sum fun c _ => single_le_sum (f := fun d => A y c d ^ 2)
      (fun d _ => sq_nonneg _) (mem_univ c)
  push_cast at h1
  linarith

theorem quartic_bound (hy : ∀ i, ∑ a, y i a ^ 2 = 1) :
    K y ≤ 3 * ∑ a, ∑ b, ∑ c, ∑ d, M y a b c d ^ 2 := by
  have h0 : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, (M y a b c d - S y a b c d / 9) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ =>
      sum_nonneg fun d _ => sq_nonneg _
  have hexp : ∑ a, ∑ b, ∑ c, ∑ d, (M y a b c d - S y a b c d / 9) ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, M y a b c d ^ 2 -
        2 / 9 * ∑ a, ∑ b, ∑ c, ∑ d, M y a b c d * S y a b c d +
        1 / 81 * ∑ a, ∑ b, ∑ c, ∑ d, S y a b c d ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by ring
  rw [hexp, MS y hy, SS y] at h0
  linarith

/-- The quartic moment inequality in terms of coordinates. -/
theorem coord_bound (hy : ∀ i, ∑ a, y i a ^ 2 = 1) :
    (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, ((∑ a, y i a * y j a) ^ 2 *
      ((∑ a, y i a * y j a) ^ 2 - 1 / 4)) := by
  have h1 := quartic_bound y hy
  have h2 := K_ge y hy
  rw [MM y] at h1
  rw [KK y] at h1 h2
  have e : ∑ i, ∑ j, ((∑ a, y i a * y j a) ^ 2 * ((∑ a, y i a * y j a) ^ 2 - 1 / 4)) =
      ∑ i, ∑ j, (∑ a, y i a * y j a) ^ 4 - 1 / 4 * ∑ i, ∑ j, (∑ a, y i a * y j a) ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  linarith

end

open scoped InnerProductSpace

theorem inner_coord (u v : EuclideanSpace ℝ (Fin 7)) : ⟪u, v⟫_ℝ = ∑ a, u a * v a := by
  simp [PiLp.inner_apply, mul_comm]

/-- Cut the fourth moment tensor by the three pairings with the second moment matrix. -/
theorem sol : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1.H1 := by
  intro m x hx
  show (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, (⟪x i, x j⟫_ℝ ^ 2 * (⟪x i, x j⟫_ℝ ^ 2 - 1 / 4))
  have hy : ∀ i, ∑ a, (fun i a => x i a) i a ^ 2 = 1 := by
    intro i
    have h := real_inner_self_eq_norm_sq (x i)
    rw [hx i, inner_coord] at h
    simpa [sq] using h
  have := coord_bound (fun i a => x i a) hy
  simpa only [inner_coord] using this

end Q27Kissing7

theorem OMA.solution : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1.H1 := Q27Kissing7.sol
