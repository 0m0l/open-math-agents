import OMAReductions.R_Erdos647_erdos_647_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Count possible failures after a prefix test using residue counts of
the centers that passed. At shift k one can choose a binomial moment of
any order r ≤ k+3. Its divisor-sum coefficients come from Möbius
inversion. Only the population in the class k mod d is charged at d.
The same residue bounds can be used at all shifts. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R3
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (U k r : ℕ) (S : Finset ℕ) (B : ℕ → ℕ → ℕ), r ≤ k+3 → (∀ n ∈ S, n ≤ U) →
    (∀ d ∈ Icc 1 (U-k), (S.filter (fun n => n%d=k%d)).card ≤ B d (k%d)) →
    (S.filter (fun n => k < n ∧ k+2 < (n-k).divisors.card)).card ≤
      (∑ d ∈ Icc 1 (U-k), (∑ z ∈ d.divisorsAntidiagonal,
        ArithmeticFunction.moebius z.1 * (z.2.divisors.card.choose r : ℤ)).toNat * B d (k%d)) /
        ((k+3).choose r)

def H2 : Prop :=
  ∃ (U K : ℕ) (S : Finset ℕ) (r : ℕ → ℕ) (B : ℕ → ℕ → ℕ),
    (∀ n ∈ S, 24 < n ∧ n ≤ U) ∧
    (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ K →
      (k+3)^6 ≤ 139^6*(n-k) → σ 0 (n-k) ≤ k+2) ∧
    (∀ k ∈ (Ioo K U).filter (fun k => (k+3)^6 ≤ 139^6*(U-k)), r k ≤ k+3 ∧
      ∀ d ∈ Icc 1 (U-k), (S.filter (fun n => n%d=k%d)).card ≤ B d (k%d)) ∧
    (∑ k ∈ (Ioo K U).filter (fun k => (k+3)^6 ≤ 139^6*(U-k)),
      ((∑ d ∈ Icc 1 (U-k), (∑ z ∈ d.divisorsAntidiagonal,
        ArithmeticFunction.moebius z.1 * (z.2.divisors.card.choose (r k) : ℤ)).toNat * B d (k%d)) /
        ((k+3).choose (r k)))) < S.card

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  rintro bound ⟨U,K,S,r,B,hs,pref,hb,strict⟩
  let shifts := (Ioo K U).filter (fun k => (k+3)^6 ≤ 139^6*(U-k))
  let failures := fun k : ℕ => S.filter (fun n => k < n ∧ k+2 < (n-k).divisors.card)
  let bad := shifts.biUnion failures
  have count : bad.card < S.card := lt_of_le_of_lt
    (card_biUnion_le.trans (sum_le_sum fun k hk =>
      bound U k (r k) S B (hb k hk).1 (fun n hn => (hs n hn).2) (hb k hk).2)) strict
  have notSub : ¬ S ⊆ bad := fun h => (not_le_of_gt count) (card_le_card h)
  obtain ⟨n,hn,safe⟩ := Finset.not_subset.mp notSub
  refine ⟨n,(hs n hn).1,?_⟩
  intro k kp kn cut
  by_cases early : k ≤ K
  · exact pref n hn k kp kn early cut
  by_cases eq : k=n
  · simp [eq]
  have upper := (hs n hn).2
  have mem : k ∈ shifts := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
    cut.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right upper k))⟩
  rw [ArithmeticFunction.sigma_zero_apply]
  by_contra! large
  exact safe (mem_biUnion.mpr ⟨k,mem,mem_filter.mpr ⟨hn,by omega,large⟩⟩)
end OMA.R_Erdos647_erdos_647_R1_H2_R3
