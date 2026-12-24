import OMAReductions.R_mo_496608_R1
import Mathlib

/-!
# Reducing the coordinate-product problem to a single field

Milan Boutros asks https://mathoverflow.net/questions/496608. We continue
@bigdegenenergy's dimension split (#292143), using @OriRune's statement.
If the linear bound fails at unbounded characteristics for a fixed n,
extract exactly C*n+1 points in each example. The squared products are
polynomial equations with integral coefficients, so we can pass to
characteristic zero, specialize to algebraic numbers and send two
distinguished points to 0 and 1. The only remaining estimate is H4.
-/

-- Credit: @pankajarm

namespace OMA.R_mo_496608_R1_H2_R1

/-- Solutions in arbitrarily large characteristics transfer to characteristic zero. -/
def H1 : Prop :=
  ∀ (n m : ℕ), (∀ N : ℕ, ∃ (K : Type) (_ : Field K), N < ringChar K ∧
    ∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1) →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K),
      ∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1

/-- Specialization of a finite system of coordinate products to algebraic numbers. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (K : Type) [Field K] [CharZero K] (x : Fin m → Fin n → K),
    (∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1) →
    ∃ y : Fin m → Fin n → AlgebraicClosure ℚ,
      ∀ i j, i ≠ j → (∏ a, (y i a - y j a))^2 = 1

/-- Affine normalization of a distinguished pair. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (K : Type) [Field K] (x : Fin (m+2) → Fin n → K),
    (∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1) →
    ∃ y : Fin (m+2) → Fin n → K, y 0 = 0 ∧ y 1 = 1 ∧
      ∀ i j, i ≠ j → (∏ a, (y i a - y j a))^2 = 1

/-- The open linear bound for normalized configurations over a single countable field. -/
def H4 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n m : ℕ, 3 ≤ n →
    ∀ y : Fin (m+2) → Fin n → AlgebraicClosure ℚ, y 0 = 0 → y 1 = 1 →
    (∀ i j, i ≠ j → (∏ a, (y i a - y j a))^2 = 1) → m+2 ≤ C*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496608_R1.H2 := by
  rintro hlarge hspecial hnorm ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro n hn
  let m := C * n - 1
  have hpos : 0 < C * n := Nat.mul_pos hC (by omega)
  have hsize : m + 2 = C * n + 1 := by unfold m; omega
  have impossible (K : Type) [Field K] [CharZero K] (x : Fin (m+2) → Fin n → K)
      (hx : ∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1) : False := by
    obtain ⟨y, hy⟩ := hspecial n (m+2) K x hx
    obtain ⟨z, hz0, hz1, hz⟩ := hnorm n m _ y hy
    have := hbound n m hn z hz0 hz1 hz
    omega
  by_contra! h
  suffices large : ∀ N : ℕ, ∃ (K : Type) (_ : Field K), N < ringChar K ∧
      ∃ x : Fin (m+2) → Fin n → K, ∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1 by
    obtain ⟨K, f, g, x, hx⟩ := hlarge n (m+2) large
    exact impossible K x hx
  intro N
  obtain ⟨K, f, hc, S, hS, hcard⟩ := h N
  have hle : Fintype.card (Fin (m+2)) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe, hsize]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let x : Fin (m+2) → Fin n → K := fun i => (e i).val
  have hx : ∀ i j, i ≠ j → (∏ a, (x i a - x j a))^2 = 1 := by
    intro i j hij
    have hne : x i ≠ x j := fun he => hij (e.injective (Subtype.ext he))
    rcases hS (x i) (e i).property (x j) (e j).property hne with hprod | hprod <;>
      rw [hprod] <;> norm_num
  rcases hc with hz | hp
  · have : CharP K 0 := hz ▸ inferInstance
    have : CharZero K := CharP.charP_to_charZero K
    exact (impossible K x hx).elim
  exact ⟨K, f, hp, x, hx⟩

end OMA.R_mo_496608_R1_H2_R1
