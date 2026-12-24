import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Doubled Czedli complement cap and universal missing-set power threshold, small-generator
union-support advancing across ten, eleven, and twelve elements, and pairwise joint-avoidance
plus avoidant-envelope binomial capacity obstructions for the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4:

* H1 proves the doubled Czedli exponential upper bound F.card + 2 ^ (m / 2 + 1) < 2 ^ m for all
  m >= 10 with univ in F, together with the universal missing-set threshold: any nonempty set C
  with 2 ^ m <= F.card + 2 ^ C.card must belong to F whenever no coordinate is abundant.
* H2 eliminates five-vertex small-generator supports on m = 10 (advancing 3-set union support to
  at least six) and on m = 11 (advancing {3,4}-set union support to at least six), and eliminates
  at-most-four-vertex {3,4,5}-set supports on m = 12 (advancing {3,4,5}-set union support to at
  least five).
* H3 establishes universal pairwise joint-avoidance dominance over co-occurrence for every pair of
  distinct coordinates and the maximal avoidant-envelope binomial capacity inequality for every
  coordinate i.
* H4 is the remaining open core under the doubled exponential cap, universal upper-rank saturation,
  advanced small-generator supports on m = 10, 11, 12, and envelope capacity obstructions.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (2 ^ m ≤ F.card + 2 ^ (m / 2 + 1) ∨
      ∃ C : Finset (Fin m), C.Nonempty ∧ C ∉ F ∧ 2 ^ m ≤ F.card + 2 ^ C.card) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ((m = 10 ∧ ((F.filter (fun A => A.card = 3)).biUnion id).card = 5) ∨
     (m = 11 ∧ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card = 5) ∨
     (m = 12 ∧ (∃ S ∈ F, S.card = 3 ∨ S.card = 4 ∨ S.card = 5) ∧
       ((F.filter (fun A => A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card ≤ 4)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ k : Fin m, 2 * (F.filter (k ∈ ·)).card < F.card) →
    (∀ i j : Fin m, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card) ∧
    (∀ i : Fin m,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1))

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → 2 * m - 1 ≤ r →
    F.card + 2 ^ (m / 2 + 1) < 2 ^ m →
    (∀ C : Finset (Fin m), C.Nonempty → 2 ^ m ≤ F.card + 2 ^ C.card → C ∈ F) →
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
    (m = 10 → 6 ≤ ((F.filter (fun A => A.card = 3)).biUnion id).card) →
    (m = 11 → 6 ≤ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card) →
    (m = 12 → 5 ≤ ((F.filter (fun A =>
      A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    F.card = 2 * r + 1 →
    (∀ S ∈ F, S.card = 3 →
      3 ≤ (F.filter (fun B =>
        Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card) →
    (∀ S ∈ F, S.card = 4 →
      2 ≤ ((F ×ˢ S).filter (fun p =>
        Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
    (∀ S ∈ F, 3 ≤ S.card →
      S.card ≤ (S.card - 2) * (F.filter (fun X =>
        1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card) →
    (∀ i j : Fin m, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card) →
    (∀ i : Fin m,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r F hm10 hr _ _ hempty huniv huc hmin3 hsubhalf hm10_5 hm11_5
    hsep hodd htriples hquads hrefl
  by_cases hcap : 2 ^ m ≤ F.card + 2 ^ (m / 2 + 1)
  · exact h1 m F hm10 huniv huc (Or.inl hcap)
  have hczedli2 : F.card + 2 ^ (m / 2 + 1) < 2 ^ m := by omega
  by_cases hmiss : ∃ C : Finset (Fin m), C.Nonempty ∧ C ∉ F ∧ 2 ^ m ≤ F.card + 2 ^ C.card
  · exact h1 m F hm10 huniv huc (Or.inr hmiss)
  have hupper : ∀ C : Finset (Fin m), C.Nonempty → 2 ^ m ≤ F.card + 2 ^ C.card → C ∈ F := by
    intro C hCne hCpow
    by_contra hCF
    exact hmiss ⟨C, hCne, hCF, hCpow⟩
  by_cases hm10_eq5 : m = 10 ∧ ((F.filter (fun A => A.card = 3)).biUnion id).card = 5
  · exact h2 m F hempty huniv huc hmin3 (Or.inl hm10_eq5)
  have hm10_6 : m = 10 → 6 ≤ ((F.filter (fun A => A.card = 3)).biUnion id).card := by
    intro hm
    have h5 := hm10_5 hm
    by_contra hlt
    exact hm10_eq5 ⟨hm, by omega⟩
  by_cases hm11_eq5 : m = 11 ∧
      ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card = 5
  · exact h2 m F hempty huniv huc hmin3 (Or.inr (Or.inl hm11_eq5))
  have hm11_6 : m = 11 →
      6 ≤ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card := by
    intro hm
    have h5 := hm11_5 hm
    by_contra hlt
    exact hm11_eq5 ⟨hm, by omega⟩
  by_cases hm12_le4 : m = 12 ∧
      ((F.filter (fun A => A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card ≤ 4
  · obtain ⟨A₀, hA₀F, hA₀ne, hA₀lt⟩ := hsubhalf
    have hA₀ge3 := hmin3 A₀ hA₀F hA₀ne
    have hA₀345 : A₀.card = 3 ∨ A₀.card = 4 ∨ A₀.card = 5 := by
      have hm12 := hm12_le4.1
      omega
    exact h2 m F hempty huniv huc hmin3
      (Or.inr (Or.inr ⟨hm12_le4.1, ⟨A₀, hA₀F, hA₀345⟩, hm12_le4.2⟩))
  have hm12_5 : m = 12 → 5 ≤ ((F.filter (fun A =>
      A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card := by
    intro hm
    by_contra hlt
    exact hm12_le4 ⟨hm, by omega⟩
  by_contra hcounter
  have hstrict : ∀ k : Fin m, 2 * (F.filter (k ∈ ·)).card < F.card :=
    fun k => lt_of_not_ge (fun hle => hcounter ⟨k, hle⟩)
  obtain ⟨hpair, henv⟩ := h3 m F huc hmin3 hstrict
  exact hcounter (h4 m r F hm10 hr hczedli2 hupper hempty huniv huc hmin3 hsubhalf
    hm10_6 hm11_6 hm12_5 hsep hodd htriples hquads hrefl hpair henv)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
