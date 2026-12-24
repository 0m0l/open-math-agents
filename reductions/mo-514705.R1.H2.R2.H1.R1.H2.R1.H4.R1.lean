import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Cube-complement cap, five-point four-uniform and mixed triple-coatom completeness, and
avoidant-envelope plus reflection structural obstructions for the union-closed core
mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.

* H1 establishes the doubled Czedli exponential upper bound F.card + 2 ^ (n / 2 + 1) < 2 ^ n for
  all n >= 10 with univ in F, together with the universal missing-set power threshold: every
  nonempty set C with 2 ^ n <= F.card + 2 ^ C.card belongs to F whenever no coordinate is abundant.
* H2 establishes three five-point local completeness criteria involving four-element members:
  FC(4, 5) = 5 (every five-element set U omits at least one coatom U.erase i from F), mixed
  triple-coatom completeness (if S in F has size three inside a five-element set U, then U omits
  U.erase i for some i in S), and the intersecting-triple symmetric-difference obstruction (two
  three-element members of F meeting in a single point cannot have their four-element symmetric
  difference in F).
* H3 establishes injectivity and binomial capacity bounds for the coordinate avoidant envelopes
  (F.filter (i notin .)).biUnion id, pairwise joint-avoidance dominance and size-at-least-three
  joint-avoidant envelopes, universal disjoint-to-superset dominance, triple one-intersection
  dominance over two-intersections by at least three, and the universal symmetric-difference
  reflection lower bound on every member S of size at least three.
* H4 is the remaining open core incorporating all tightened global and local constraints.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    10 ≤ n → univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (2 ^ n ≤ F.card + 2 ^ (n / 2 + 1) ∨
      ∃ C : Finset (Fin n), C.Nonempty ∧ C ∉ F ∧ 2 ^ n ≤ F.card + 2 ^ C.card) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    ((∃ U : Finset (Fin n), U.card = 5 ∧ ∀ i ∈ U, U.erase i ∈ F) ∨
     (∃ S ∈ F, ∃ U : Finset (Fin n),
       S.card = 3 ∧ S ⊆ U ∧ U.card = 5 ∧ ∀ i ∈ S, U.erase i ∈ F) ∨
     (∃ A ∈ F, ∃ B ∈ F,
       A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 1 ∧ (A \ B) ∪ (B \ A) ∈ F)) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    (∀ k : Fin n, 2 * (F.filter (k ∈ ·)).card < F.card) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) ∧
    (∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) ∧
    (∀ i j : Fin n, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∈ F ∧
      3 ≤ ((F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id).card) ∧
    (∀ S ∈ F,
      (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
      (S.card = 3 →
        (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤
          (F.filter (fun A => (A ∩ S).card = 1)).card) ∧
      (3 ≤ S.card →
        S.card ≤ (S.card - 2) * (F.filter (fun X =>
          1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card))

def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    10 ≤ n → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    F.card + 2 ^ (n / 2 + 1) < 2 ^ n →
    (∀ C : Finset (Fin n), C.Nonempty → 2 ^ n ≤ F.card + 2 ^ C.card → C ∈ F) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card) →
    (∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
    (∀ S ∈ F, ∀ U : Finset (Fin n),
      S.card = 3 → S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F) →
    (∀ A ∈ F, ∀ B ∈ F,
      A.card = 3 → B.card = 3 → (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) →
    (∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) →
    (∀ i j : Fin n, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∈ F ∧
      3 ≤ ((F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id).card) →
    (∀ S ∈ F,
      (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
      (S.card = 3 →
        (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤
          (F.filter (fun A => (A ∩ S).card = 1)).card) ∧
      (3 ≤ S.card →
        S.card ≤ (S.card - 2) * (F.filter (fun X =>
          1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card)) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 n F h10 h0 hU huc hmin3 hsep hav t3 t4
  by_cases hcap : 2 ^ n ≤ F.card + 2 ^ (n / 2 + 1)
  · exact h1 n F h10 hU huc (Or.inl hcap)
  have hczedli : F.card + 2 ^ (n / 2 + 1) < 2 ^ n := by omega
  by_cases hmiss : ∃ C : Finset (Fin n), C.Nonempty ∧ C ∉ F ∧ 2 ^ n ≤ F.card + 2 ^ C.card
  · exact h1 n F h10 hU huc (Or.inr hmiss)
  have hupper : ∀ C : Finset (Fin n), C.Nonempty → 2 ^ n ≤ F.card + 2 ^ C.card → C ∈ F := by
    intro C hCne hCpow
    by_contra hCF
    exact hmiss ⟨C, hCne, hCF, hCpow⟩
  by_contra hno
  have hstrict : ∀ k : Fin n, 2 * (F.filter (k ∈ ·)).card < F.card :=
    fun k => lt_of_not_ge (fun hle => hno ⟨k, hle⟩)
  have hfc45 : ∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F := by
    intro U hU5
    by_contra! hall
    exact hno (h2 n F huc (Or.inl ⟨U, hU5, hall⟩))
  have htc : ∀ S ∈ F, ∀ U : Finset (Fin n),
      S.card = 3 → S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F := by
    intro S hSF U hS3 hSU hU5
    by_contra! hall
    exact hno (h2 n F huc (Or.inr (Or.inl ⟨S, hSF, U, hS3, hSU, hU5, hall⟩)))
  have hsd : ∀ A ∈ F, ∀ B ∈ F,
      A.card = 3 → B.card = 3 → (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F := by
    intro A hAF B hBF hA3 hB3 hAB1 hsdF
    exact hno (h2 n F huc (Or.inr (Or.inr ⟨A, hAF, B, hBF, hA3, hB3, hAB1, hsdF⟩)))
  obtain ⟨hinjM, henv, hpair, hlocalS⟩ := h3 n F hU huc hmin3 hsep hstrict
  exact hno (h4 n F h10 h0 hU huc hmin3 hsep hav hczedli hupper t3 t4
    hfc45 htc hsd hinjM henv hpair hlocalS)

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1
