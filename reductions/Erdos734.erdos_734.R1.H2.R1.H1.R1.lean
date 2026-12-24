import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1
import Mathlib

/-!
# A partial difference packing criterion for the construction in Erdős 734

The construction develops partial words by translation. The diagonal development is due
to Malek Zribi (30 April 2026); the sparse square-window criterion is due to Cinna Davis.
The first step asks for a packing, allows a bounded total number of uncovered differences,
and controls just the support-count averages in square windows. The second step repairs
the holes with two-position words and develops the completed code into a design.
https://drive.google.com/file/d/1dp5tbTjJR3t1jdvDUO90U3gxZp2nxySe/view
https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/
-/

open Finset
namespace OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1

/-- Construct partial labelled words on comparable cyclic groups. -/
def H1 : Prop :=
  ∃ J K B L N : ℕ, ∀ u : ℕ, N ≤ u → ∃ q p m : ℕ, 2 ≤ q ∧ q ≤ p ∧ p ≤ J*q ∧
    u ≤ q*p ∧ q*p ≤ L*u ∧ ∃ (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p),
      (∀ i, 2 ≤ (S i).card) ∧
      (∀ i j : Fin m, i ≠ j → Set.InjOn (fun a => w i a-w j a) (↑(S i ∩ S j) : Set (Fin q))) ∧
      (q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B) ∧
      ∀ j : ℕ, ((univ : Finset (Fin m)).filter (fun i => j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2)).card ≤ K*(2*j+1)

/-- Bounded total pair deficit in such a packing suffices for the finite design. -/
def H2 : Prop :=
  ∀ q p m J K B : ℕ, 2 ≤ q → q ≤ p → p ≤ J*q →
    ∀ (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p),
      (∀ i, 2 ≤ (S i).card) →
      (∀ i j : Fin m, i ≠ j → Set.InjOn (fun a => w i a-w j a) (↑(S i ∩ S j) : Set (Fin q))) →
      (q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B) →
      (∀ j : ℕ, ((univ : Finset (Fin m)).filter (fun i => j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2)).card ≤ K*(2*j+1)) →
      ∃ H : Finset (Finset (Fin (q*p))), H.IsPairwiseBalancedDesign ∧ (∀ T∈H, T.card < q*p) ∧
      ∀ j : ℕ, (H.filter (fun T => j^2 ≤ T.card ∧ T.card < (j+1)^2)).card^2 ≤
        (J*(K+B+1)^2)*(q*p)*(2*j+1)^2

theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R1_H2_R1.H1 := by
  rintro ⟨J,K,B,L,N,make⟩ lift
  refine ⟨J*(K+B+1)^2,L,N,?_⟩
  intro u hu
  obtain ⟨q,p,m,hq,qp,pq,lo,hi,S,w,ac,pack,budget,hist⟩ := make u hu
  exact ⟨q*p,lo,hi,lift q p m J K B hq qp pq S w ac pack budget hist⟩

end OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1
