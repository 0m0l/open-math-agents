import OMAReductions.R_oeis_a085807_R1

/-!
A signed expansion at the midpoint of the two band profiles.
The two estimates below use the same scale, but concern disjoint sets
of degrees. Even degrees cancel. Negative contributions are charged
only after summing over all placements of a given odd size.

For arbitrary integer matrices the proof gives a quantitative lower
bound, including for any other choice of the allowance in place of
the one used for these two hypotheses.
-/
namespace OMA.R_oeis_a085807_R1_H1_R2
open Finset OMA.S_oeis_a085807

theorem centered_expansion {n : ℕ} (B D : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) :
    matrixPerm (n := n) (fun i j => x * D i j + B i j) =
    ∑ k ∈ range (n+1), x^k * ∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, D i (σ i)) * ∏ i ∈ univ \ S, B i (σ i) := by
  unfold matrixPerm
  simp only [Finset.prod_add, Finset.sum_powerset, card_univ, Fintype.card_fin]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2, mul_assoc]

theorem signed_surplus (n : ℕ) (hn : 1 ≤ n) (C : ℕ → ℤ) :
    2 * (C 1 - ∑ k ∈ range (n+1),
       if k % 2 = 1 ∧ k ≠ 1 then max (-C k) 0 else 0) ≤
    (∑ k ∈ range (n+1), (1:ℤ)^k * C k) -
    (∑ k ∈ range (n+1), (-1:ℤ)^k * C k) := by
  have hone : (∑ k ∈ range (n+1), if k = 1 then C k else 0) = C 1 := by
    simp [show n ≠ 0 by omega]
  conv_lhs => arg 2; lhs; rw [← hone]
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases h : k = 1
  · subst k; simp; omega
  by_cases ho : k % 2 = 1
  · have hp : (-1:ℤ)^k = -1 := (Nat.odd_iff.mpr ho).neg_one_pow
    simp only [h, ho, ne_eq, not_false_eq_true, and_self, if_true, if_false, hp, one_pow,
      one_mul, neg_one_mul]
    omega
  · have hp : (-1:ℤ)^k = 1 := (Nat.even_iff.mpr (show k%2 = 0 by omega)).neg_one_pow
    simp [h, ho, hp]

theorem exchange_bound {n : ℕ} (hn : 1 ≤ n) (A G : Matrix (Fin n) (Fin n) ℤ) :
    let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j + G i j
    let D : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j - G i j
    let C (k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, D i (σ i)) * ∏ i ∈ univ \ S, B i (σ i)
    2 * (C 1 - ∑ k ∈ range (n+1),
      if k % 2 = 1 ∧ k ≠ 1 then max (-C k) 0 else 0) ≤
    (2:ℤ)^n * (matrixPerm A - matrixPerm G) := by
  intro B D C
  have dbl (M : Matrix (Fin n) (Fin n) ℤ) :
      (2:ℤ)^n * matrixPerm M = matrixPerm (n := n) (fun i j => 2 * M i j) := by
    simp only [matrixPerm, mul_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hA : (fun i j => 2 * A i j) = (fun i j => (1:ℤ)*D i j + B i j) := by
    funext i j; dsimp [D,B]; ring
  have hG : (fun i j => 2 * G i j) = (fun i j => (-1:ℤ)*D i j + B i j) := by
    funext i j; dsimp [D,B]; ring
  rw [mul_sub ((2:ℤ)^n), dbl, dbl, hA, hG, centered_expansion B D 1, centered_expansion B D (-1)]
  exact signed_surplus n hn C

/-- A lower bound on the linear coefficient at the tied profile.
This is a comparison of sums of first permanental minors. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → 2 * d < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n f
    let G := toeplitzMatrix n (f ∘ Equiv.swap d (d+1))
    let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j + G i j
    let D : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j - G i j
    let C (k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, D i (σ i)) * ∏ i ∈ univ \ S, B i (σ i)
    ((r:ℤ) - f (d+1)) * matrixPerm B ≤ 4 * (n:ℤ)^2 * C 1

/-- A bound on the total negative part in odd degrees at least three.
Positive coefficients cannot offset negative ones in this test. -/
def H2 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → 2 * d < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n f
    let G := toeplitzMatrix n (f ∘ Equiv.swap d (d+1))
    let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j + G i j
    let D : Matrix (Fin n) (Fin n) ℤ := fun i j => A i j - G i j
    let C (k : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, D i (σ i)) * ∏ i ∈ univ \ S, B i (σ i)
    4 * (n:ℤ)^2 * (∑ k ∈ range (n+1),
      if k % 2 = 1 ∧ k ≠ 1 then max (-C k) 0 else 0) ≤
      ((r:ℤ) - f (d+1)) * matrixPerm B

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1.H1 := by
  intro h₁ h₂ n r d f hn hd hdr hr hdn hf hb he hfd hs
  have lo := h₁ n r d f hn hd hdr hr hdn hf hb he hfd hs
  have hi := h₂ n r d f hn hd hdr hr hdn hf hb he hfd hs
  have hn' : (0:ℤ) < n := by omega
  have h := le_of_mul_le_mul_left (le_trans hi lo) (show (0:ℤ) < 4 * (n:ℤ)^2 by positivity)
  have bound := exchange_bound (n := n) (by omega) (toeplitzMatrix n f)
    (toeplitzMatrix n (f ∘ Equiv.swap d (d+1)))
  have hz := le_trans (mul_nonneg (by decide : (0:ℤ) ≤ 2) (sub_nonneg.mpr h)) bound
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (show (0:ℤ) < 2^n by positivity))

end OMA.R_oeis_a085807_R1_H1_R2
