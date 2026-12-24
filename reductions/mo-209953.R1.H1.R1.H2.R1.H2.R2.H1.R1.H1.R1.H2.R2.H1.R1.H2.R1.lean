import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# The uniqueness theorem in a minimal simple group of odd order

The proof follows Bender and Glauberman, *Local Analysis for the Odd Order Theorem*, Sections 4, 5,
8 and 9. `H1` is a statement on solvable groups only (Section 5).
`H2` is Section 8: a maximal subgroup with a large Fitting subgroup. `H3` is Theorem 9.1. `H4` is the
rest of Section 9.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1

/-- A finite solvable group of odd order whose Fitting subgroup `F` has rank at most two has its
commutator subgroup in `F`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
    (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
    commutator G ≤ F

/-- **Uniqueness inside the Fitting subgroup.** If a maximal subgroup `M` has a normal nilpotent
subgroup of `p`-rank at least three, then some subgroup of the Fitting subgroup of `M` is in exactly
one maximal subgroup. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L

/-- **Theorem 9.1.** A noncyclic elementary abelian `p`-subgroup `B` of a maximal subgroup `M` is in
no other maximal subgroup, if `M` contains each `B`-invariant subgroup of order prime to `p`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  (∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
    (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
    commutator G ≤ F) →
  (∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) →
  ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
    (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L

/-- **The uniqueness theorem**, from the solvable theorem, the Fitting case and Theorem 9.1. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) → (∀ K : Subgroup S, K ≠ ⊤
  → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) → (∀ (p q : ℕ) (P : Sylow p S) (A E Q R :
  Subgroup S), p.Prime → q.Prime → q ≠ p → A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A,
  a * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
  (IsPGroup q Q ∧ A ≤ normalizer Q ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer T → Q ≤ T → T
  = Q) → (IsPGroup q R ∧ A ≤ normalizer R ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer T → R ≤
  T → T = R) → ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧ centralizer (A : Set S) ≤ normalizer
  (K : Set S) ∧ ¬ p ∣ Nat.card K ∧ ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) → (∀ (G : Type) [Group G]
  [Finite G], Odd (Nat.card G) → Group.IsSolvable G → ∀ F : Subgroup G, F.Normal →
  Group.IsNilpotent F → (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) → (∀ (p : ℕ) (E
  : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
  Nat.card E < p ^ 3) → commutator G ≤ F) → (∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S),
  IsCoatom M → N ≤ M → M ≤ normalizer N → Group.IsNilpotent N → p.Prime → E ≤ N → (∀ a ∈ E, ∀ b ∈
  E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E → ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M
  ∧ M ≤ normalizer F ∧ Group.IsNilpotent F ∧ ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) → (∀ (M :
  Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M → (∀ a ∈ B, ∀ b ∈ B, a * b = b
  * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B → (∀ K : Subgroup S, B ≤ normalizer K → ¬ p ∣
  Nat.card K → K ≤ M) → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) → ∀ (p q : ℕ) (A B : Subgroup S),
  p.Prime → q.Prime → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A
  → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B → A ≤ centralizer
  B → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol hnc ht
  have h2' := h2 S hodd hsol hnc ht
  exact h4 S hodd hsol hnc ht h1 h2' (h3 S hodd hsol hnc ht h1 h2')

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
