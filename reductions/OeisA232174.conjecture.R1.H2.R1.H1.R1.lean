import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1
import Mathlib.Algebra.Field.ZMod

namespace OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Once the linear factor is nonzero, the remaining quadratic obstruction at p
is the incidence with a square root of −n outside the primes dividing n(n+1). -/
def H1 : Prop :=
  ∀ n y p : ℕ, y ≤ n → p.Prime → (¬p ∣ n-y+n*y) →
    (p ∣ (n-y)^2+n*y^2 ↔ ¬p ∣ n*(n+1) ∧
      ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n)

/-- The union of the linear residue classes and split quadratic residue classes
at primes up to n does not cover the entire interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n →
    ((Ico 1 n).filter fun y => ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
        ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))).card < n-1

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1_H2_R1.H1 := by
  intro loc sieve n hn
  let bad (y : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
    (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
      ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))
  have small : ((Ico 1 n).filter bad).card < n-1 := sieve n hn
  have ex : ∃ y ∈ Ico 1 n, ¬bad y := by
    by_contra! hall
    rw [filter_true_of_mem hall, Nat.card_Ico] at small
    exact small.false
  obtain ⟨y,hy,good⟩ := ex
  have row (p : ℕ) (hp : p.Prime) (hle : p ≤ n) :
      (¬p ∣ n-y+n*y) ∧ (¬p ∣ n*(n+1) → ∀ z : ZMod p,
        z^2 = -(n : ZMod p) → (y : ZMod p)*(1+z) ≠ n) :=
    ⟨fun h => good ⟨p,hp,hle,Or.inl h⟩,
      fun hd z hz he => good ⟨p,hp,hle,Or.inr ⟨hd,z,hz,he⟩⟩⟩
  obtain ⟨lo,hi⟩ := mem_Ico.mp hy
  refine ⟨y,mem_filter.mpr ⟨hy,?_,?_⟩⟩
  · let L := n-y+n*y
    have lpos : 1 < L := by
      have := Nat.mul_le_mul_left n lo
      dsimp [L]; omega
    have lsq : L < n^2 := by
      have hbound := Nat.mul_le_mul_left n (show y+1 ≤ n by omega)
      rw [Nat.mul_add,Nat.mul_one] at hbound
      change n-y+n*y < n^2
      rw [pow_two]; omega
    change L.Prime
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega : 0<L) hnp
    have hle : L.minFac ≤ n := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_left h.le 2)) (lt_of_le_of_lt hsq lsq)
    exact (row L.minFac (Nat.minFac_prime (by omega)) hle).1 (Nat.minFac_dvd _)
  · let Q := (n-y)^2+n*y^2
    have hq : Q ≠ 1 := by
      have hy2 : 1 ≤ y^2 := Nat.one_le_pow _ _ lo
      have := Nat.mul_le_mul_left n hy2
      dsimp [Q]; omega
    change n < Q.minFac
    by_contra! hle
    have pp := Nat.minFac_prime hq
    obtain ⟨hl,hr⟩ := row Q.minFac pp hle
    obtain ⟨hd,z,hz,he⟩ := (loc n y Q.minFac hi.le pp hl).1 (Nat.minFac_dvd _)
    exact hr hd z hz he

end OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1
