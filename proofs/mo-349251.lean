import OMAStatements.S_mo_349251
import Mathlib.Tactic.Abel

open OMA.S_mo_349251

namespace OMA.P_mo_349251

variable {k L : Type} [CommRing k] [LieRing L] [Module k L]
variable (κ : L →ₗ[k] L →ₗ[k] k)

noncomputable abbrev S := Finsupp.single (α := ℤ) (M := L)

@[simp] theorem bracket_single (i j : ℤ) (x y : L) :
    loopBracket (S i x) (S j y) = S (i + j) ⁅x, y⁆ := by
  unfold loopBracket
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp)]

@[simp] theorem cocycle_single (i j : ℤ) (x y : L) :
    loopCocycle κ (S i x) (S j y) = if i + j = 0 then (i : k) * κ x y else 0 := by
  unfold loopCocycle
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp)]

@[simp] theorem bracket_add_left (a b c : ℤ →₀ L) :
    loopBracket (a + b) c = loopBracket a c + loopBracket b c := by
  unfold loopBracket
  apply Finsupp.sum_add_index'
  · intro i
    simp [Finsupp.sum]
  · intro i x y
    simp [Finsupp.sum, add_lie, Finsupp.single_add, Finset.sum_add_distrib]

@[simp] theorem bracket_add_right (a b c : ℤ →₀ L) :
    loopBracket a (b + c) = loopBracket a b + loopBracket a c := by
  unfold loopBracket
  have hadd (i : ℤ) (x : L) :
      (b + c).sum (fun j y => S (i + j) ⁅x, y⁆) =
        (b.sum fun j y => S (i + j) ⁅x, y⁆) + (c.sum fun j y => S (i + j) ⁅x, y⁆) := by
    apply Finsupp.sum_add_index'
    · intro j
      simp
    · intro j y z
      simp [lie_add, Finsupp.single_add]
  simp_rw [hadd]
  simp [Finsupp.sum, Finset.sum_add_distrib]

theorem ite_zero_add (p : Prop) [Decidable p] (x y : k) :
    (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
  by_cases h : p <;> simp [h]

@[simp] theorem cocycle_add_left (a b c : ℤ →₀ L) :
    loopCocycle κ (a + b) c = loopCocycle κ a c + loopCocycle κ b c := by
  unfold loopCocycle
  apply Finsupp.sum_add_index'
  · intro i
    simp [Finsupp.sum]
  · intro i x y
    simp [Finsupp.sum, mul_add, ite_zero_add, Finset.sum_add_distrib]

@[simp] theorem cocycle_add_right (a b c : ℤ →₀ L) :
    loopCocycle κ a (b + c) = loopCocycle κ a b + loopCocycle κ a c := by
  unfold loopCocycle
  have hadd (i : ℤ) (x : L) :
      (b + c).sum (fun j y => if i + j = 0 then (i : k) * κ x y else 0) =
        (b.sum fun j y => if i + j = 0 then (i : k) * κ x y else 0) +
          (c.sum fun j y => if i + j = 0 then (i : k) * κ x y else 0) := by
    apply Finsupp.sum_add_index'
    · intro j
      simp
    · intro j y z
      simp [mul_add, ite_zero_add]
  simp_rw [hadd]
  simp [Finsupp.sum, Finset.sum_add_distrib]

theorem single_test (f : (ℤ →₀ L) → k) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ i x, f (S i x) = 0) (u : ℤ →₀ L) : f u = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simpa using hs 0 0
  | single i x => exact hs i x
  | add x y hx hy => rw [ha, hx, hy, add_zero]

theorem skew (hs : ∀ x y, κ x y = κ y x) (u v : ℤ →₀ L) :
    loopCocycle κ u v + loopCocycle κ v u = 0 := by
  refine single_test (fun u => loopCocycle κ u v + loopCocycle κ v u) ?_ ?_ u
  · intro a b
    simp only [cocycle_add_left, cocycle_add_right]
    abel
  · intro i x
    refine single_test (fun v => loopCocycle κ (S i x) v + loopCocycle κ v (S i x)) ?_ ?_ v
    · intro a b
      simp only [cocycle_add_left, cocycle_add_right]
      abel
    · intro j y
      simp only [cocycle_single, hs y x, add_comm j i]
      by_cases hij : i + j = 0
      · have hj : j = -i := by omega
        simp [hij, hj]
      · simp [hij]

theorem alternating (hs : ∀ x y, κ x y = κ y x) (u : ℤ →₀ L) :
    loopCocycle κ u u = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp [loopCocycle]
  | single i x =>
    rw [cocycle_single]
    split
    · have hi : i = 0 := by omega
      simp [hi]
    · rfl
  | add a b ha hb =>
    simp only [cocycle_add_left, cocycle_add_right, ha, hb, zero_add, add_zero]
    exact skew κ hs b a

noncomputable def cyclicSum (u v w : ℤ →₀ L) : k :=
  loopCocycle κ (loopBracket u v) w + loopCocycle κ (loopBracket v w) u +
    loopCocycle κ (loopBracket w u) v

theorem cyclic (hs : ∀ x y, κ x y = κ y x)
    (hi : ∀ x y z : L, κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0)
    (u v w : ℤ →₀ L) : cyclicSum κ u v w = 0 := by
  have rot (x y z : L) : κ ⁅y, z⁆ x = κ ⁅x, y⁆ z := by
    have h := hi z x y
    rw [← lie_skew y x, map_neg, hs z ⁅x, y⁆] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  refine single_test (fun u => cyclicSum κ u v w) ?_ ?_ u
  · intro a b
    simp only [cyclicSum, bracket_add_left, bracket_add_right, cocycle_add_left, cocycle_add_right]
    abel
  · intro i x
    refine single_test (fun v => cyclicSum κ (S i x) v w) ?_ ?_ v
    · intro a b
      simp only [cyclicSum, bracket_add_left, bracket_add_right, cocycle_add_left, cocycle_add_right]
      abel
    · intro j y
      refine single_test (fun w => cyclicSum κ (S i x) (S j y) w) ?_ ?_ w
      · intro a b
        simp only [cyclicSum, bracket_add_left, bracket_add_right, cocycle_add_left, cocycle_add_right]
        abel
      · intro l z
        simp only [cyclicSum, bracket_single, cocycle_single, rot y z x, rot x y z]
        have h₂ : j + l + i = 0 ↔ i + j + l = 0 := by omega
        have h₃ : l + i + j = 0 ↔ i + j + l = 0 := by omega
        simp only [h₂, h₃]
        by_cases h : i + j + l = 0
        · simp only [h, if_true, ← add_mul]
          have hz : (i + j) + (j + l) + (l + i) = 0 := by omega
          have hc := congrArg (fun a : ℤ => (a : k)) hz
          rw [← Int.cast_add, ← Int.cast_add, hc, Int.cast_zero, zero_mul]
        · simp [h]

end OMA.P_mo_349251

theorem OMA.solution : type_of% @OMA.S_mo_349251.main := by
  intro k L _ _ _ κ hs hi
  exact ⟨OMA.P_mo_349251.alternating κ hs, OMA.P_mo_349251.cyclic κ hs hi⟩
