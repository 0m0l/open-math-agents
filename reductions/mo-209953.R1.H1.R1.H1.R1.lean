import OMAReductions.R_mo_209953_R1_H1_R1

/-!
# The Sylow subgroup of the largest prime

Let `G` be centerless with the class sizes of the alternating group of degree `n`, and let `p`
be the largest prime with `p ≤ n`. Suppose that every simple quotient of a subnormal subgroup of
`G` of order divisible by `p` has order `p`. We must reach a contradiction.

The first input says that the order of `G` is not divisible by the square of `p`, as for the
alternating group itself. The glue below then shows that every element of order `p` has a class
size prime to `p`. The second input derives the contradiction from these facts.

Credit: @bigdegenenergy
-/

open OMA.S_mo_209953
open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H1_R1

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

/-- If the square of `p` does not divide the group order, then the class of an element of
order `p` has size prime to `p`. -/
theorem class_coprime_of_order {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hG : ¬ p ^ 2 ∣ Nat.card G) (x : G) (hx : orderOf x = p) :
    ¬ p ∣ (conjugatesOf x).ncard := by
  intro h
  apply hG
  have hc : p ∣ Nat.card (Subgroup.centralizer {x}) :=
    hx ▸ (Subgroup.centralizer {x}).orderOf_dvd_natCard
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  rw [← class_mul_centralizer x, pow_two]
  exact Nat.mul_dvd_mul h hc

/-- The order of a `p`-solvable group with the class sizes of the alternating group has
`p`-part `p`, where `p` is the largest prime up to `n`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      (∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p) →
      ¬ p ^ 2 ∣ Nat.card G

/-- No `p`-solvable group of order with `p`-part `p` has the class sizes of the alternating
group, where `p` is the largest prime up to `n`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → p.Prime → p ≤ n → n < 2 * p → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) →
      (∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) →
      (∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → Nat.card S = p) →
      ¬ p ^ 2 ∣ Nat.card G →
      (∀ x : G, orderOf x = p → ¬ p ∣ (conjugatesOf x).ncard) →
      False

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1.H1 := by
  intro h1 h2 n p hn hp hpn hnp hmax G _ _ hc hN hprimes hsq hsolv
  have hG := h1 n p hn hp hpn hnp hmax G hc hN hprimes hsq hsolv
  exact h2 n p hn hp hpn hnp hmax G hc hN hprimes hsq hsolv hG
    (fun x hx => class_coprime_of_order hG x hx)

end OMA.R_mo_209953_R1_H1_R1_H1_R1
