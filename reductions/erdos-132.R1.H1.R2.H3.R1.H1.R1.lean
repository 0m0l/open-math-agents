import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1

/-!
# Seven points with three distances: diameter bound, anchor, extension

The step asks that a seven-point set with exactly three distances has at most one distance
occurring between eight or more pairs. Suppose two distances do. The largest distance `c` occurs
at most seven times (H1, the Hopf–Pannwitz bound, the same statement as the merged step
erdos-132.R1.H1.R1.H2), so the two frequent distances are the two other ones.

H2 (anchor): then some four of the points avoid `c`. Paper proof: the 21 pairs leave at most
five for `c`; a graph with at most five edges on seven vertices has four independent vertices
unless it is a triangle plus two disjoint edges, and that is not a diameter graph, since any two
diameters meet.

H3 (extension): no such four points exist. Paper proof: the four points form a two-distance set,
one of the six Einhorn–Schoenberg shapes with a fixed ratio; each remaining point lies on two
circles about them or is a circumcentre, which leaves 167 candidate points; a certified interval
computation shows no three candidates complete the configuration.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H1.R1 of step erdos-132.R1.H1.R2.H3.R1.H1
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1

/-- Hopf–Pannwitz: the largest distance of a finite planar set occurs between at most as many
pairs as there are points. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
    (∀ e ∈ A.offDiag.image (fun p => dist p.1 p.2), e ≤ d) →
    pairMultiplicity A d ≤ A.card

/-- Anchor: seven points, three distances, both distances other than the largest one `c` occurring
at least eight times: some four of the points have no pair at distance `c`. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 →
    ∀ c ∈ A.offDiag.image (fun p => dist p.1 p.2),
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≤ c) →
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c → 8 ≤ pairMultiplicity A d) →
    ∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c

/-- Extension: in the same situation, no four of the points avoid the largest distance `c`. -/
def H3 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 →
    ∀ c ∈ A.offDiag.image (fun p => dist p.1 p.2),
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≤ c) →
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c → 8 ≤ pairMultiplicity A d) →
    ∀ Q ⊆ A, Q.card = 4 → (∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c) → False

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 h3 A h7 hD3
  by_contra hbig
  push_neg at hbig
  set D := A.offDiag.image (fun p => dist p.1 p.2) with hD
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  set c := D.max' hne with hcdef
  have hc : c ∈ D := D.max'_mem hne
  have hmax : ∀ d ∈ D, d ≤ c := fun d hd => D.le_max' d hd
  have hcm : pairMultiplicity A c ≤ 7 := by
    have := h1 A c hc hmax
    omega
  have hsub : D.filter (fun d => 8 ≤ pairMultiplicity A d) ⊆ D.erase c := by
    intro d hd
    rw [Finset.mem_filter] at hd
    refine Finset.mem_erase.mpr ⟨?_, hd.1⟩
    rintro rfl
    omega
  have hE : (D.erase c).card = 2 := by
    have := Finset.card_erase_of_mem hc
    omega
  have heq : D.filter (fun d => 8 ≤ pairMultiplicity A d) = D.erase c :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hE]; exact hbig)
  have hall : ∀ d ∈ D, d ≠ c → 8 ≤ pairMultiplicity A d := by
    intro d hd hdc
    have hmem : d ∈ D.erase c := Finset.mem_erase.mpr ⟨hdc, hd⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact hmem.2
  obtain ⟨Q, hQA, hQ4, hQc⟩ := h2 A h7 hD3 c hc hmax hall
  exact h3 A h7 hD3 c hc hmax hall Q hQA hQ4 hQc

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1
