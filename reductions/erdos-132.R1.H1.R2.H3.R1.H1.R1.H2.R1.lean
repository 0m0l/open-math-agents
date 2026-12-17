import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1

/-!
# The anchor: counting and graph part, geometric part

Seven points with three distances, the two smaller ones each occurring at least eight times. The
largest distance `c` then occurs at most 21 - 16 = 5 times. A graph with at most five edges on seven
vertices has four independent vertices unless it is a triangle plus two further disjoint edges (the
complement of the Turán graph T(7,3)). So either four points avoid `c` or there is an equilateral
triangle of side `c` together with a further pair at distance `c` disjoint from it (H1, counting and
graph theory only).

H2 rules the second case out by geometry alone: with all distances at most `c`, the two further
points lie in the Reuleaux triangle of width `c` on the triangle, and the only pairs of that set at
distance `c` join a vertex to a point of the opposite arc.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1 of step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-- Counting and graph part: four points avoid the largest distance `c`, or three points at mutual
distance `c` and two further points at distance `c` from each other. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 →
    ∀ c ∈ A.offDiag.image (fun p => dist p.1 p.2),
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≤ c) →
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c → 8 ≤ pairMultiplicity A d) →
    (∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c) ∨
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ u ∈ A, ∃ v ∈ A,
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧
      dist x y = c ∧ dist y z = c ∧ dist z x = c ∧ dist u v = c

/-- Geometric part: an equilateral triangle of side `c` and a further pair at distance `c`, with
all six distances between the pair and the triangle at most `c`, do not exist. -/
def H2 : Prop :=
  ∀ (x y z u v : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    u ≠ x → u ≠ y → u ≠ z → v ≠ x → v ≠ y → v ≠ z →
    dist x y = c → dist y z = c → dist z x = c → dist u v = c →
    dist u x ≤ c → dist u y ≤ c → dist u z ≤ c →
    dist v x ≤ c → dist v y ≤ c → dist v z ≤ c → False

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 A h7 hD3 c hc hmax hbig
  have hle : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ c := by
    intro p hp q hq
    by_cases hpq : p = q
    · rw [hpq, dist_self]
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
      rw [← hr]
      exact dist_nonneg
    · exact hmax (dist p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  rcases h1 A h7 hD3 c hc hmax hbig with hQ | ⟨x, hx, y, hy, z, hz, u, hu, v, hv,
      hux, huy, huz, hvx, hvy, hvz, hxy, hyz, hzx, huv⟩
  · exact hQ
  · exact (h2 x y z u v c hux huy huz hvx hvy hvz hxy hyz hzx huv
      (hle u hu x hx) (hle u hu y hy) (hle u hu z hz)
      (hle v hv x hx) (hle v hv y hy) (hle v hv z hz)).elim

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1
