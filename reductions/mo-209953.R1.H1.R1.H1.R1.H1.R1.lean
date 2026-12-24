import OMAReductions.R_mo_209953_R1_H1_R1_H1_R1
import Mathlib

/-!
# The square of the largest prime and centralizers of elements of order `p`

Let `G` be centerless with the class sizes of the alternating group of degree `n`, where `p` is
the largest prime up to `n`. Assume that `G` is `p`-solvable and that the square of `p` divides the
order of `G`. We must reach a contradiction.

The glue below proves two facts about such a group.

* No class size is divisible by the square of `p`. So every centralizer has order divisible by
  `p`, and every element of `G` commutes with an element of order `p`.
* The center of a Sylow `p`-subgroup contains an element of order `p`. Its class size is prime
  to `p`.

The remaining inputs split along the usual dichotomy for `p`-solvable groups.

* `H1`: the case where `G` has a nontrivial normal subgroup of order prime to `p`.
* `H2`: the case where every nontrivial normal subgroup of `G` has order divisible by `p`.

Credit: @bigdegenenergy
-/

open OMA.S_mo_209953
open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H1_R1_H1_R1

private theorem class_mul_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

private theorem class_eq_index {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard = (Subgroup.centralizer {x}).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.centralizer {x}))
  rw [class_mul_centralizer, Subgroup.index_mul_card]

/-- If the square of `p` divides the group order but not the class size of `x`, then `x`
commutes with an element of order `p`. -/
theorem exists_commuting_of_order {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : p ^ 2 ∣ Nat.card G) (x : G) (hx : ¬ p ^ 2 ∣ (conjugatesOf x).ncard) :
    ∃ w : G, orderOf w = p ∧ w * x = x * w := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hc : p ∣ Nat.card (Subgroup.centralizer {x}) := by
    by_contra h
    apply hx
    have hcop : Nat.Coprime (p ^ 2) (Nat.card (Subgroup.centralizer {x})) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    rw [← class_mul_centralizer x] at hG
    exact hcop.dvd_of_dvd_mul_right hG
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hc
  refine ⟨(w : G), (Subgroup.orderOf_coe w).trans hw, ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp w.property

/-- If `p` divides the group order, then some element of order `p` has class size prime
to `p`: take an element of order `p` in the center of a Sylow `p`-subgroup. -/
theorem exists_order_class_coprime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : p ∣ Nat.card G) : ∃ z : G, orderOf z = p ∧ ¬ p ∣ (conjugatesOf z).ncard := by
  have _ : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hG
  have hnt : Nontrivial P := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    have h1 := hp.one_lt
    have h2 := Nat.le_of_dvd Nat.card_pos hP
    omega
  have hZ : Nontrivial (center P) := P.isPGroup'.center_nontrivial
  obtain ⟨k, hk, hcard⟩ := (P.isPGroup'.to_subgroup (center P)).nontrivial_iff_card.mp hZ
  have hdvd : p ∣ Nat.card (center P) := by
    rw [hcard]
    exact dvd_pow_self p (by omega)
  obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine ⟨((z0 : P) : G), ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz0]
  · have hle : (P : Subgroup G) ≤ Subgroup.centralizer {((z0 : P) : G)} := by
      intro y hy
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h := Subgroup.mem_center_iff.mp z0.property ⟨y, hy⟩
      exact congrArg Subtype.val h
    rw [class_eq_index]
    intro h
    exact P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hle))

/-- The case of a nontrivial normal subgroup of order prime to `p`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      (∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p) →
      p ^ 2 ∣ Nat.card G →
      (∀ x : G, ∃ w : G, orderOf w = p ∧ w * x = x * w) →
      (∃ z : G, orderOf z = p ∧ ¬ p ∣ (conjugatesOf z).ncard) →
      (∃ D : Subgroup G, D.Normal ∧ 1 < Nat.card D ∧ ¬ p ∣ Nat.card D) →
      False

/-- The case where every nontrivial normal subgroup has order divisible by `p`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      (∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p) →
      p ^ 2 ∣ Nat.card G →
      (∀ x : G, ∃ w : G, orderOf w = p ∧ w * x = x * w) →
      (∃ z : G, orderOf z = p ∧ ¬ p ∣ (conjugatesOf z).ncard) →
      (∀ D : Subgroup G, D.Normal → 1 < Nat.card D → p ∣ Nat.card D) →
      False

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n p hn hp hpn hnp hmax G _ _ hc hN hprimes hsq hsolv hG
  have hcomm : ∀ x : G, ∃ w : G, orderOf w = p ∧ w * x = x * w :=
    fun x => exists_commuting_of_order hp hG x (hsq x)
  have hz := exists_order_class_coprime hp (dvd_trans (dvd_pow_self p two_ne_zero) hG)
  by_cases hD : ∃ D : Subgroup G, D.Normal ∧ 1 < Nat.card D ∧ ¬ p ∣ Nat.card D
  · exact h1 n p hn hp hpn hnp hmax G hc hN hprimes hsq hsolv hG hcomm hz hD
  · exact h2 n p hn hp hpn hnp hmax G hc hN hprimes hsq hsolv hG hcomm hz
      (fun D hDn hD1 => by_contra fun h => hD ⟨D, hDn, hD1, h⟩)

end OMA.R_mo_209953_R1_H1_R1_H1_R1_H1_R1
