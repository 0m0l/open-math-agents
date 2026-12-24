import OMAReductions.R_mo_513849_R2
import Mathlib

/-!
# Near-perfect matchings between permuted signature classes

Credit: @pankajarm. Parent reduction by @bigdegenenergy (PR #292513).
The extremal density and color deletion argument adapts @gearashi's
`reductions/mo-513849.R1.lean`. Here up to half the colors can be deleted.

For any set I of s colors, record each vertex's s ternary labels as one
of 3^s signatures. Each signature class avoids I. A derangement of the
signatures prescribes where to send each vertex along an edge colored in I.
If no such edge joins sets A to B, each source fiber of A together with
the corresponding destination fiber of B avoids I. Summing forces
|A| + |B| ≤ 3^s m where m bounds the size of every I-free set.

At positive limiting density the excess of 3^s m over n can be made at
most η n uniformly in I. Hall's theorem now gives a matching missing at
most η n sources for *every* such prescription. Only the obstruction for
these highly constrained colorings remains open in H4.
-/

namespace OMA.R_mo_513849_R2_H2_R1

open Finset

/-- Simultaneous control for all deletions of up to half the colors. -/
def H1 : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η →
    (∀ K : ℕ, ∃ k n : ℕ, K ≤ k ∧ ε ≤ (n : ℝ) / 3^k ∧
      ∃ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b))) →
    ∀ K : ℕ, ∃ k n : ℕ, K ≤ k ∧ ε ≤ (n : ℝ) / 3^k ∧
      ∃ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) ∧
        ∀ I : Finset (Fin k), 2 * I.card ≤ k → ∃ m : ℕ,
          (∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) → S.card ≤ m) ∧
          ((3^I.card * m : ℕ) : ℝ) ≤ (1+η) * (n : ℝ)

/-- Every empty rectangle of the shift relation has a uniform bound on its
    two side lengths combined. The two sets may overlap. -/
def H2 : Prop :=
  ∀ k n t m : ℕ, ∀ (c : Fin n → Fin n → Fin k) (I : Finset (Fin k)),
    (∀ x y, c x y = c y x) → (∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) → S.card ≤ m) →
    ∀ (f : Fin n → Fin t), (∀ x y, x ≠ y → f x = f y → c x y ∉ I) →
    ∀ σ : Equiv.Perm (Fin t), (∀ j, σ j ≠ j) →
    ∀ A B : Finset (Fin n), (∀ x ∈ A, ∀ y ∈ B, ¬ (f y = σ (f x) ∧ c x y ∈ I)) →
      A.card + B.card ≤ t * m

/-- A defect version of Hall's theorem for a square relation. -/
def H3 : Prop :=
  ∀ n d : ℕ, ∀ R : Fin n → Fin n → Prop,
    (∀ A B : Finset (Fin n), (∀ x ∈ A, ∀ y ∈ B, ¬ R x y) →
      A.card + B.card ≤ n + d) →
    ∃ S : Finset (Fin n), n ≤ S.card + d ∧
      ∃ g : ↥S ↪ Fin n, ∀ x : ↥S, R x (g x)

/-- Open obstruction. For some tolerance depending on the density, arbitrarily
    large examples cannot realize all derangements by near-perfect matchings. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → ε ≤ (n : ℝ) / 3^k →
    ∀ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) →
      (∀ I : Finset (Fin k), 2 * I.card ≤ k →
        ∀ f : Fin n → Fin (3^I.card), (∀ x y, x ≠ y → f x = f y → c x y ∉ I) →
        ∀ σ : Equiv.Perm (Fin (3^I.card)), (∀ j, σ j ≠ j) →
          ∃ S : Finset (Fin n), (n : ℝ) ≤ S.card + η * n ∧
            ∃ g : ↥S ↪ Fin n, ∀ x : ↥S, f (g x) = σ (f x) ∧ c x (g x) ∈ I) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_513849_R2.H2 := by
  intro dense rectangle hall obstruct ε hε
  obtain ⟨η, hη, K, bad⟩ := obstruct ε hε
  by_contra failure
  push Not at failure
  have many : ∀ L : ℕ, ∃ k n : ℕ, L ≤ k ∧ ε ≤ (n : ℝ) / 3^k ∧
      ∃ c : Fin n → Fin n → Fin k, (
        (∀ a b, c a b = c b a) ∧
        (∀ i a b d, a ≠ b → b ≠ d → a ≠ d →
          ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
        (∀ i, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) := by
    intro L
    obtain ⟨k, n, hk, c, hs, ht, hp, _, hn⟩ := failure L
    refine ⟨k,n,hk,hn,c,hs,?_,hp⟩
    rintro i x y z hxy hyz hxz ⟨a,b,d⟩
    exact ht i x y z hxy hyz hxz a b d
  obtain ⟨k,n,hk,hn,c,hc,hfree⟩ := dense ε η hε hη many K
  apply bad k n hk hn c hc
  intro I hI f hf σ hσ
  obtain ⟨m,hm,hm'⟩ := hfree I hI
  let d := 3 ^ I.card * m - n
  have hdef : (d : ℝ) ≤ η * n := by
    by_cases h : n ≤ 3 ^ I.card * m
    · unfold d
      rw [Nat.cast_sub h]
      linarith
    · have hd : d = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hd, Nat.cast_zero]
      positivity
  have hbound := rectangle k n _ m c I hc.1 hm f hf σ hσ
  obtain ⟨S,hS,g,hg⟩ := hall n d (fun x y => f y = σ (f x) ∧ c x y ∈ I) (fun A B h =>
    (hbound A B h).trans (by unfold d; omega))
  refine ⟨S, ?_, g, hg⟩
  have : (n : ℝ) ≤ (S.card : ℝ) + d := by exact_mod_cast hS
  linarith

end OMA.R_mo_513849_R2_H2_R1
