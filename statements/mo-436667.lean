import Mathlib

/-!
# Unstably dualizable maps

Source: https://mathoverflow.net/questions/436667
Credit: @qadmium
Conventions: Closed smooth manifolds with tangent framings, as in Malin, arXiv:2208.05947, §2. A smooth family of centered open disks gives the frame by differentiation at zero. Conversely use small exponential charts. The pairing of Theorem 2.3 takes inverse coordinates inside the disk and infinity outside. Adjoint the square to maps on (N × M)₊. Since the source has finite CW type, stable equality means based homotopy after some common finite suspension.
-/

namespace OMA.S_mo_436667

open Manifold
open scoped ContDiff Topology unitInterval

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Framing (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] where
  disk : M × E n → M
  smooth : ContMDiff (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞ disk
  center : ∀ x, disk (x, 0) = x
  localChart : ∀ x, IsLocalDiffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (fun v => disk (x, v))
  pairing : C(M × M, OnePoint (E n))
  coordinates : ∀ x y v, pairing (x, y) = OnePoint.some v ↔ disk (x, v) = y

def smash {k n : ℕ} (s : OnePoint (E k)) (a : OnePoint (E n)) : OnePoint (E k × E n) :=
  s.elim OnePoint.infty fun u => a.elim OnePoint.infty fun v => OnePoint.some (u, v)

def StablyHomotopic {n : ℕ} {Z : Type} [TopologicalSpace Z]
    (p q : Z → OnePoint (E n)) : Prop :=
  ∃ (k : ℕ) (H : C(I × OnePoint (E k) × Z, OnePoint (E k × E n))),
    (∀ s z, H (0, s, z) = smash s (p z)) ∧
    (∀ s z, H (1, s, z) = smash s (q z)) ∧
    ∀ t z, H (t, OnePoint.infty, z) = OnePoint.infty

def UnstablyDualizable {n : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (E n) M] [ChartedSpace (E n) N]
    (F : Framing n M) (G : Framing n N) (f : C(M, N)) : Prop :=
  ∃ g : C(N, M), StablyHomotopic
    (fun z : N × M => F.pairing (g z.1, z.2))
    (fun z : N × M => G.pairing (z.1, f z.2))

theorem main :
    ∀ (n : ℕ) (M N : Type)
      [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
      [ChartedSpace (E n) N] [IsManifold 𝓘(ℝ, E n) ∞ N]
      (F : Framing n M) (G : Framing n N) (f : C(M, N)),
      UnstablyDualizable F G f →
        ∃ h : C(N, M), (h.comp f).Homotopic (ContinuousMap.id M) ∧
          (f.comp h).Homotopic (ContinuousMap.id N) := by
  sorry

end

end OMA.S_mo_436667
