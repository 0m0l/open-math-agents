import OMAStatements.S_mo_239668
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace OMA.S_mo_239668_Proof

open OMA.S_mo_239668

/-! ### Part 1: Schneider's `p`-adic continued fractions -/

private lemma part1 (p : Int) (a : Nat → Int) (b : Nat → Nat)
    (ha : ∀ k, 1 ≤ k → ∃ u v : Int, u * a k + v * p = 1)
    (hb : ∀ k, 1 ≤ k → 1 ≤ b k) :
    (∀ n, schneiderP p a b (n + 1) * schneiderQ p a b n -
          schneiderP p a b n * schneiderQ p a b (n + 1) =
          (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1)) ∧
    (∀ n, ∃ u v : Int, u * schneiderQ p a b n + v * p = 1) ∧
    (∀ n m, n ≤ m →
      p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b m * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b m)) := by
  have hdet : ∀ n, schneiderP p a b (n + 1) * schneiderQ p a b n -
        schneiderP p a b n * schneiderQ p a b (n + 1) =
        (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [schneiderP, schneiderQ, schneiderValSum, pow_zero, zero_add, one_mul]
      ring
    | succ n ih =>
      simp only [schneiderP, schneiderQ, schneiderValSum]
      calc
        (a (n + 2) * schneiderP p a b (n + 1) + p ^ b (n + 2) * schneiderP p a b n) *
              schneiderQ p a b (n + 1) -
            schneiderP p a b (n + 1) *
              (a (n + 2) * schneiderQ p a b (n + 1) + p ^ b (n + 2) * schneiderQ p a b n)
            = -(p ^ b (n + 2) * (schneiderP p a b (n + 1) * schneiderQ p a b n -
                schneiderP p a b n * schneiderQ p a b (n + 1))) := by ring
        _ = -(p ^ b (n + 2) * ((-1 : Int) ^ n * p ^ schneiderValSum b (n + 1))) := by rw [ih]
        _ = (-1 : Int) ^ (n + 1) * p ^ (schneiderValSum b (n + 1) + b (n + 2)) := by
          rw [pow_succ, pow_add]; ring
  have hunit : ∀ n, ∃ u v : Int, u * schneiderQ p a b n + v * p = 1 := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, by simp [schneiderQ]⟩
    | succ n ih =>
      cases n with
      | zero => exact ha 1 (Nat.le_refl 1)
      | succ n =>
        rcases ha (n + 2) (by omega) with ⟨u₁, v₁, h1⟩
        rcases ih with ⟨u₂, v₂, h2⟩
        have hb2 : 1 ≤ b (n + 2) := hb (n + 2) (by omega)
        have hpow : p ^ b (n + 2) = p ^ (b (n + 2) - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel hb2]
        refine ⟨u₁ * u₂, u₁ * v₂ * a (n + 2) + v₁ - u₁ * u₂ * p ^ (b (n + 2) - 1) * schneiderQ p a b n, ?_⟩
        simp only [schneiderQ, hpow]
        calc
          u₁ * u₂ * (a (n + 2) * schneiderQ p a b (n + 1) + p ^ (b (n + 2) - 1) * p * schneiderQ p a b n) +
              (u₁ * v₂ * a (n + 2) + v₁ - u₁ * u₂ * p ^ (b (n + 2) - 1) * schneiderQ p a b n) * p
              = u₁ * a (n + 2) * (u₂ * schneiderQ p a b (n + 1) + v₂ * p) + v₁ * p := by ring
          _ = u₁ * a (n + 2) * 1 + v₁ * p := by rw [h2]
          _ = u₁ * a (n + 2) + v₁ * p := by ring
          _ = 1 := h1
  have hcauchy : ∀ n m, n ≤ m →
      p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b m * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b m) := by
    intro n m hnm
    obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    have hstrong : ∀ d,
        p ^ schneiderValSum b (n + 1) ∣
          (schneiderP p a b (n + d) * schneiderQ p a b n -
           schneiderP p a b n * schneiderQ p a b (n + d)) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        match d with
        | 0 =>
          simp only [Nat.add_zero, sub_self]
          exact dvd_zero _
        | 1 =>
          rw [hdet n]
          exact ⟨(-1 : Int) ^ n, by ring⟩
        | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h2 := ih k (by omega)
          rcases h1 with ⟨c₁, hc₁⟩
          rcases h2 with ⟨c₂, hc₂⟩
          have hstep : n + (k + 2) = (n + k) + 2 := by omega
          rw [hstep]
          simp only [schneiderP, schneiderQ]
          refine ⟨a (n + k + 2) * c₁ + p ^ b (n + k + 2) * c₂, ?_⟩
          have h1' : schneiderP p a b (n + k + 1) * schneiderQ p a b n -
              schneiderP p a b n * schneiderQ p a b (n + k + 1) =
              p ^ schneiderValSum b (n + 1) * c₁ := hc₁
          calc
            (a (n + k + 2) * schneiderP p a b (n + k + 1) + p ^ b (n + k + 2) * schneiderP p a b (n + k)) *
                  schneiderQ p a b n -
                schneiderP p a b n *
                  (a (n + k + 2) * schneiderQ p a b (n + k + 1) + p ^ b (n + k + 2) * schneiderQ p a b (n + k))
                = a (n + k + 2) * (schneiderP p a b (n + k + 1) * schneiderQ p a b n -
                    schneiderP p a b n * schneiderQ p a b (n + k + 1)) +
                  p ^ b (n + k + 2) * (schneiderP p a b (n + k) * schneiderQ p a b n -
                    schneiderP p a b n * schneiderQ p a b (n + k)) := by ring
            _ = a (n + k + 2) * (p ^ schneiderValSum b (n + 1) * c₁) +
                  p ^ b (n + k + 2) * (p ^ schneiderValSum b (n + 1) * c₂) := by rw [h1', hc₂]
            _ = p ^ schneiderValSum b (n + 1) * (a (n + k + 2) * c₁ + p ^ b (n + k + 2) * c₂) := by ring
    exact hstrong d
  exact ⟨hdet, hunit, hcauchy⟩

/-! ### Part 2: Mahler's `p`-adic Dirichlet approximation theorem -/

private lemma part2 (M H : Nat) (r : Int) (hM : 1 ≤ M) (hH : 1 ≤ H) (hMH : M < H * H) :
    ∃ x y : Int,
      (x ≠ 0 ∨ y ≠ 0) ∧
      -(H : Int) < x ∧ x < (H : Int) ∧
      -(H : Int) < y ∧ y < (H : Int) ∧
      (M : Int) ∣ (y * r - x) := by
  let f : Fin H × Fin H → Fin M := fun p =>
    ⟨(((p.2.1 : Int) * r - (p.1.1 : Int)) % (M : Int)).toNat, by
      have h0 : 0 ≤ ((p.2.1 : Int) * r - (p.1.1 : Int)) % (M : Int) :=
        Int.emod_nonneg _ (by omega)
      have hlt : ((p.2.1 : Int) * r - (p.1.1 : Int)) % (M : Int) < (M : Int) :=
        Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin H × Fin H) := by
    simp [Fintype.card_prod, hMH]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hne, hfeq⟩
  refine ⟨(x₁.1 : Int) - (x₂.1 : Int), (y₁.1 : Int) - (y₂.1 : Int), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    push Not at h0
    rcases h0 with ⟨hx0, hy0⟩
    apply hne
    have hx : x₁ = x₂ := Fin.ext (by omega)
    have hy : y₁ = y₂ := Fin.ext (by omega)
    exact Prod.ext hx hy
  · omega
  · omega
  · omega
  · omega
  · have hmod_eq : ((y₁.1 : Int) * r - (x₁.1 : Int)) % (M : Int) =
        ((y₂.1 : Int) * r - (x₂.1 : Int)) % (M : Int) := by
      have hv := congrArg Fin.val hfeq
      dsimp only [f] at hv
      have h1 : 0 ≤ ((y₁.1 : Int) * r - (x₁.1 : Int)) % (M : Int) := Int.emod_nonneg _ (by omega)
      have h2 : 0 ≤ ((y₂.1 : Int) * r - (x₂.1 : Int)) % (M : Int) := Int.emod_nonneg _ (by omega)
      omega
    have hdiff : ((y₁.1 : Int) - (y₂.1 : Int)) * r - ((x₁.1 : Int) - (x₂.1 : Int)) =
        ((y₁.1 : Int) * r - (x₁.1 : Int)) - ((y₂.1 : Int) * r - (x₂.1 : Int)) := by ring
    rw [hdiff]
    exact Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])

/-! ### Part 3: `x`-adic Padé approximant uniqueness -/

private lemma intSum_eq_finset_sum (f : Nat → Int) (n : Nat) :
    intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, Finset.sum_range_succ, ih]

private lemma polyMulCoeff_comm (f g : Nat → Int) (k : Nat) :
    polyMulCoeff f g k = polyMulCoeff g f k := by
  rw [polyMulCoeff, polyMulCoeff, intSum_eq_finset_sum, intSum_eq_finset_sum]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, mul_comm]

private lemma polyMulCoeff_assoc (f g h : Nat → Int) (k : Nat) :
    polyMulCoeff (polyMulCoeff f g) h k = polyMulCoeff f (polyMulCoeff g h) k := by
  simp only [polyMulCoeff, intSum_eq_finset_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Both sides equal ∑ (i, j) with i + j ≤ k, f i * g j * h (k - i - j)
  let S := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)
  have hL : (∑ a ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (a + 1), f i * g (a - i) * h (k - a)) =
      ∑ p ∈ S, f p.1 * g p.2 * h (k - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, i⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨a₁, i₁⟩ hx₁ ⟨a₂, i₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      rcases Prod.mk.inj heq with ⟨hi, ha⟩
      dsimp only at hi ha
      subst hi
      have : a₁ = a₂ := by omega
      subst this; rfl
    · intro ⟨i, j⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> dsimp <;> omega
    · intro ⟨a, i⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have : k - i - (a - i) = k - a := by omega
      rw [this]
  have hR : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f i * (g j * h (k - i - j))) =
      ∑ p ∈ S, f p.1 * g p.2 * h (k - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · intro ⟨i, j⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨i, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro ⟨i, j⟩ _; ring
  rw [hL, hR]

private lemma polyMulCoeff_congr_left {f₁ f₂ g : Nat → Int} {k : Nat}
    (h : ∀ i, i ≤ k → f₁ i = f₂ i) :
    polyMulCoeff f₁ g k = polyMulCoeff f₂ g k := by
  simp only [polyMulCoeff, intSum_eq_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (by have := Finset.mem_range.mp hi; omega)]

private lemma part3 (m n : Nat) (A P₁ P₂ Q₁ Q₂ : Nat → Int)
    (hP₁ : ∀ i, m < i → P₁ i = 0)
    (hP₂ : ∀ i, m < i → P₂ i = 0)
    (hQ₁ : ∀ j, n < j → Q₁ j = 0)
    (hQ₂ : ∀ j, n < j → Q₂ j = 0)
    (h1 : ∀ k, k ≤ m + n → polyMulCoeff Q₁ A k = P₁ k)
    (h2 : ∀ k, k ≤ m + n → polyMulCoeff Q₂ A k = P₂ k)
    (k : Nat) :
    polyMulCoeff P₁ Q₂ k = polyMulCoeff P₂ Q₁ k := by
  by_cases hk : k ≤ m + n
  · calc
      polyMulCoeff P₁ Q₂ k
          = polyMulCoeff (polyMulCoeff Q₁ A) Q₂ k :=
        polyMulCoeff_congr_left (fun i hi => (h1 i (by omega)).symm)
      _ = polyMulCoeff Q₁ (polyMulCoeff A Q₂) k := polyMulCoeff_assoc Q₁ A Q₂ k
      _ = polyMulCoeff (polyMulCoeff A Q₂) Q₁ k := polyMulCoeff_comm _ _ k
      _ = polyMulCoeff (polyMulCoeff Q₂ A) Q₁ k :=
        polyMulCoeff_congr_left (fun i _ => polyMulCoeff_comm A Q₂ i)
      _ = polyMulCoeff P₂ Q₁ k :=
        polyMulCoeff_congr_left (fun i hi => h2 i (by omega))
  · have hzero : ∀ (P Q : Nat → Int), (∀ i, m < i → P i = 0) → (∀ j, n < j → Q j = 0) →
        polyMulCoeff P Q k = 0 := by
      intro P Q hP hQ
      rw [polyMulCoeff, intSum_eq_finset_sum]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases him : m < i
      · rw [hP i him, zero_mul]
      · rw [hQ (k - i) (by omega), mul_zero]
    rw [hzero P₁ Q₂ hP₁ hQ₂, hzero P₂ Q₁ hP₂ hQ₁]

end OMA.S_mo_239668_Proof

theorem OMA.solution : type_of% @OMA.S_mo_239668.main :=
  ⟨OMA.S_mo_239668_Proof.part1,
   OMA.S_mo_239668_Proof.part2,
   OMA.S_mo_239668_Proof.part3⟩
