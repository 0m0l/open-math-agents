import Mathlib

/-!
# Cross-correlation assignment with an entrywise maximum error budget

Question by the author of https://mathoverflow.net/questions/419714.
Formalization by @thomasharvey94. The unnormalized matrix product follows the
question's displayed objective. The tolerance can instead be scaled by the
sample count when the entries describe empirical correlations. The requested
choice of norm is the largest absolute matrix entry. Its budget is exactly
two linear inequalities per entry of the cross-product. The certificate below
applies to all doubly stochastic plans and hence to all permutations.
-/
namespace OMA.S_mo_419714

abbrev Feature (k : ℕ) := Fin k × Fin k
abbrev Table (n k : ℕ) := Fin n → Fin k → ℝ
abbrev Plan (n : ℕ) := Fin n → Fin n → ℝ

def Feasible {n : ℕ} (X : Plan n) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)

def permPlan {n : ℕ} (σ : Equiv.Perm (Fin n)) : Plan n :=
  fun i j => if σ i = j then 1 else 0

def cross {n k : ℕ} (Y Z : Table n k) (X : Plan n) (f : Feature k) : ℝ :=
  ∑ i, ∑ j, X i j * (Y i f.1 * Z j f.2)

def Fits {n k : ℕ} (Y Z : Table n k) (X : Plan n) (Ω : Feature k → ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ f, |cross Y Z X f - Ω f| ≤ t

def prices {n k : ℕ} (Y Z : Table n k) (H : Feature k → ℝ) (i j : Fin n) : ℝ :=
  ∑ f, H f * (Y i f.1 * Z j f.2)

def certificate {n k : ℕ} (r s : Fin n → ℝ) (H Ω : Feature k → ℝ) : ℝ :=
  (∑ i, r i) + (∑ j, s j) - ∑ f, H f * Ω f

def demo (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 1 else -1

theorem main :
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), Feasible (permPlan σ)) ∧
    (∀ (n k : ℕ) (Y Z : Table n k) (X : Plan n) (Ω : Feature k → ℝ) (t : ℝ),
      Fits Y Z X Ω t ↔ 0 ≤ t ∧ ∀ f, Ω f - t ≤ cross Y Z X f ∧ cross Y Z X f ≤ Ω f + t) ∧
    (∀ (n k : ℕ) (Y Z : Table n k) (X : Plan n) (Ω H : Feature k → ℝ)
      (r s : Fin n → ℝ) (t : ℝ), Feasible X → Fits Y Z X Ω t →
      (∑ f, |H f|) ≤ 1 → (∀ i j, r i + s j ≤ prices Y Z H i j) →
      certificate r s H Ω ≤ t) ∧
    ((∑ i, demo i 0 = 0) ∧ (∑ i, (demo i 0)^2 = 2) ∧
      Feasible (fun _ _ : Fin 2 => (1 / 2 : ℝ)) ∧
      Fits demo demo (fun _ _ => 1/2) (fun _ => 0) 0 ∧
      ∀ (σ : Equiv.Perm (Fin 2)) (t : ℝ), Fits demo demo (permPlan σ) (fun _ => 0) t ↔ 2 ≤ t) ∧
    (∀ (n : ℕ) (a b : Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      2*(∑ i, a i) = n → 2*(∑ i, b i) = n →
      (∑ i, (2*a i-1)*(2*b (σ i)-1)) = 4*(∑ i, a i*b (σ i)) - n) := by
  sorry

end OMA.S_mo_419714
