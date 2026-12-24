import OMAStatements.S_mo_416532
import Mathlib

open Finset OMA.S_mo_416532

theorem OMA.solution : type_of% @OMA.S_mo_416532.main := by
  intro r hr
  set R := ⌊r⌋₊ with hR
  let M : ℤ → ℕ := fun x => ⌊Real.sqrt (r ^ 2 - (x : ℝ) ^ 2)⌋₊
  have hfl (a : ℝ) (ha : 0 ≤ a) (x : ℤ) : |(x : ℝ)| ≤ a ↔ -(⌊a⌋₊ : ℤ) ≤ x ∧ x ≤ ⌊a⌋₊ := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.le_floor_iff ha]; omega
  have hmem (x y : ℤ) : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 ↔
      (-(R : ℤ) ≤ x ∧ x ≤ R) ∧ (-(M x : ℤ) ≤ y ∧ y ≤ M x) := by
    have hx : (x : ℝ) ^ 2 ≤ r ^ 2 ↔ -(R : ℤ) ≤ x ∧ x ≤ R := by
      rw [sq_le_sq, abs_of_nonneg hr, hR]; exact hfl r hr x
    refine ⟨fun h => ⟨hx.mp (by nlinarith [sq_nonneg (y : ℝ)]), ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · rw [← hfl _ (Real.sqrt_nonneg _) y, Real.le_sqrt (abs_nonneg _), sq_abs] <;> linarith [sq_nonneg (y : ℝ)]
    · have := hx.mpr h1
      rw [← hfl _ (Real.sqrt_nonneg _) y, Real.le_sqrt (abs_nonneg _), sq_abs] at h2 <;> linarith
  let F : Finset (ℤ × ℤ) := (Icc (-(R : ℤ)) R).biUnion fun x => (Icc (-(M x : ℤ)) (M x)).image (x, ·)
  rw [show {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2} = ↑F by
    ext ⟨x, y⟩; simp [F, hmem, and_comm, and_left_comm, and_assoc], Set.ncard_coe_finset]
  have hcard : F.card = ∑ x ∈ Icc (-(R : ℤ)) R, (2 * M x + 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun x _ => by
        rw [card_image_of_injective _ (Prod.mk_right_injective x), Int.card_Icc]; omega
    · intro x _ x' _ hxx'; rw [Function.onFun, disjoint_left]
      intro p hp hp'; simp at hp hp'; rcases hp with ⟨_, _, rfl⟩; rcases hp' with ⟨_, _, h⟩
      exact hxx' (congrArg Prod.fst h).symm
  have hsymm : ∀ n : ℕ, ∑ x ∈ Icc (-(n : ℤ)) n, (2 * M x + 1) =
      (2 * M 0 + 1) + 2 * ∑ k ∈ Icc 1 n, (2 * M k + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
        ext x; simp; push_cast; omega
      rw [e, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_Icc_succ_top (by omega),
        show M (-((n + 1 : ℕ) : ℤ)) = M ((n + 1 : ℕ) : ℤ) by dsimp [M]; push_cast; ring_nf]
      ring
  rw [hcard, hsymm R, show M 0 = R by simp [M, R, Real.sqrt_sq hr]]
  push_cast
  rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum,
    sum_congr rfl fun k _ => Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)]
  simp; ring
