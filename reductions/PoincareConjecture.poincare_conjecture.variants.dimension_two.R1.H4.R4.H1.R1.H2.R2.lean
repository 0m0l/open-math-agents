import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1
import Mathlib

/-!
# Surface classification via polygon assembly, surgery moves, word normalization, and canonical models

A triangulated compact 2-manifold with boundary is assembled along a spanning tree into a single
valid polygon space (`H1`). Polygon spaces are invariant under the elementary cut-and-paste
surgery moves (`H2`). Any equivalence relation closed under those moves reduces every valid
surface word to the 2-gon sphere or a canonical handle/crosscap/cuff word (`H3`), whose quotients
match `Metric.sphere` and `Quot (R o p n)` (`H4`).
-/

open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2

/-- Every triangulated compact 2-manifold with boundary is homeomorphic to a valid polygon space. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let lc (l : ℕ) (W : List (ℕ × Bool ⊕ ℕ)) :=
    W.countP fun | .inl (k, _) => k == l | .inr _ => false
  let WR (W : List (ℕ × Bool ⊕ ℕ)) (u v : D) :=
    ∃ (i j : Fin W.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
      W[i] = .inl (l, a) ∧ W[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
      u = z (((i.1 : ℝ) + if a then x else 1 - x) / W.length) ∧
      v = z (((j.1 : ℝ) + if b then x else 1 - x) / W.length)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M]
    (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = 3) →
    Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M) →
    ∃ W : List (ℕ × Bool ⊕ ℕ), 2 ≤ W.length ∧ (∀ l, lc l W = 0 ∨ lc l W = 2) ∧
      Nonempty (M ≃ₜ Quot (WR W))

/-- Homeomorphism of polygon spaces is an equivalence relation closed under the elementary polygon surgery moves. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let lc (l : ℕ) (W : List (ℕ × Bool ⊕ ℕ)) :=
    W.countP fun | .inl (k, _) => k == l | .inr _ => false
  let rv (W : List (ℕ × Bool ⊕ ℕ)) :=
    W.reverse.map fun | .inl (l, d) => .inl (l, !d) | .inr k => .inr k
  let fl (l : ℕ) (W : List (ℕ × Bool ⊕ ℕ)) :=
    W.map fun | .inl (k, d) => .inl (k, if k = l then !d else d) | .inr k => .inr k
  let WR (W : List (ℕ × Bool ⊕ ℕ)) (u v : D) :=
    ∃ (i j : Fin W.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
      W[i] = .inl (l, a) ∧ W[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
      u = z (((i.1 : ℝ) + if a then x else 1 - x) / W.length) ∧
      v = z (((j.1 : ℝ) + if b then x else 1 - x) / W.length)
  let E (A B : List (ℕ × Bool ⊕ ℕ)) := Nonempty (Quot (WR A) ≃ₜ Quot (WR B))
  (∀ W, E W W) ∧ (∀ A B, E A B → E B A) ∧ (∀ A B C, E A B → E B C → E A C) ∧
  (∀ U V, E (U ++ V) (V ++ U)) ∧ (∀ W, E W (rv W)) ∧ (∀ l W, E W (fl l W)) ∧
  (∀ a b U, 1 ≤ U.length → E (.inr a :: .inr b :: U) (.inr a :: U)) ∧
  (∀ U c d, 1 ≤ U.length → lc c U = 0 → E (U ++ [.inl (c, d), .inl (c, !d)]) U) ∧
  (∀ U₁ U₂ V₁ V₂ l c d, lc l (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → lc c (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → c ≠ l →
    E ((U₁ ++ [.inl (l, d)] ++ U₂) ++ (V₁ ++ [.inl (l, !d)] ++ V₂))
      (U₂ ++ [.inl (c, false)] ++ U₁ ++ V₂ ++ [.inl (c, true)] ++ V₁)) ∧
  (∀ U₁ U₂ V₁ V₂ l c d, lc l (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → lc c (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → c ≠ l →
    E ((U₁ ++ [.inl (l, d)] ++ U₂) ++ (V₁ ++ [.inl (l, d)] ++ V₂))
      (U₂ ++ [.inl (c, false)] ++ U₁ ++ rv V₁ ++ [.inl (c, false)] ++ rv V₂)) ∧
  (∀ W, (∀ e ∈ W, ∃ k, e = .inr k) → E W [.inl (0, true), .inr 0, .inl (0, false)]) ∧
  (∀ W (f : ℕ → ℕ), (∀ a b, 1 ≤ lc a W → 1 ≤ lc b W → f a = f b → a = b) →
    E W (W.map fun | .inl (l, d) => .inl (f l, d) | .inr _ => .inr 0))

/-- Any equivalence relation closed under the elementary polygon moves normalizes every valid surface word. -/
def H3 : Prop :=
  let L := List (ℕ × Bool ⊕ ℕ)
  let P (l : ℕ) (d : Bool) : ℕ × Bool ⊕ ℕ := .inl (l, d)
  let lc (l : ℕ) (W : L) := W.countP fun | .inl (k, _) => k == l | .inr _ => false
  let rv (W : L) := W.reverse.map fun | .inl (l, d) => P l (!d) | .inr k => .inr k
  let fl (l : ℕ) (W : L) := W.map fun | .inl (k, d) => P k (if k = l then !d else d) | .inr k => .inr k
  let cw (o : Bool) (p n : ℕ) : L :=
    (if o then (List.range p).flatMap fun k => [P (2 * k) true, P (2 * k + 1) true, P (2 * k) false, P (2 * k + 1) false]
      else (List.range p).flatMap fun k => [P k true, P k true]) ++
    (List.range n).flatMap fun j => [P (2 * p + j) true, .inr 0, P (2 * p + j) false]
  ∀ E : L → L → Prop,
    ((∀ W, E W W) ∧ (∀ A B, E A B → E B A) ∧ (∀ A B C, E A B → E B C → E A C) ∧
     (∀ U V, E (U ++ V) (V ++ U)) ∧ (∀ W, E W (rv W)) ∧ (∀ l W, E W (fl l W)) ∧
     (∀ a b U, 1 ≤ U.length → E (.inr a :: .inr b :: U) (.inr a :: U)) ∧
     (∀ U c d, 1 ≤ U.length → lc c U = 0 → E (U ++ [P c d, P c (!d)]) U) ∧
     (∀ U₁ U₂ V₁ V₂ l c d, lc l (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → lc c (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → c ≠ l →
       E ((U₁ ++ [P l d] ++ U₂) ++ (V₁ ++ [P l (!d)] ++ V₂))
         (U₂ ++ [P c false] ++ U₁ ++ V₂ ++ [P c true] ++ V₁)) ∧
     (∀ U₁ U₂ V₁ V₂ l c d, lc l (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → lc c (U₁ ++ U₂ ++ V₁ ++ V₂) = 0 → c ≠ l →
       E ((U₁ ++ [P l d] ++ U₂) ++ (V₁ ++ [P l d] ++ V₂))
         (U₂ ++ [P c false] ++ U₁ ++ rv V₁ ++ [P c false] ++ rv V₂)) ∧
     (∀ W, (∀ e ∈ W, ∃ k, e = .inr k) → E W [P 0 true, .inr 0, P 0 false]) ∧
     (∀ W (f : ℕ → ℕ), (∀ a b, 1 ≤ lc a W → 1 ≤ lc b W → f a = f b → a = b) →
       E W (W.map fun | .inl (l, d) => P (f l) d | .inr _ => .inr 0))) →
    ∀ W, 2 ≤ W.length → (∀ l, lc l W = 0 ∨ lc l W = 2) →
      E W [P 0 true, P 0 false] ∨ ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ E W (cw o p n)

/-- Canonical polygon quotients match the 2-sphere and the canonical boundary-identification models. -/
def H4 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let WR (W : List (ℕ × Bool ⊕ ℕ)) (u v : D) :=
    ∃ (i j : Fin W.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
      W[i] = .inl (l, a) ∧ W[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
      u = z (((i.1 : ℝ) + if a then x else 1 - x) / W.length) ∧
      v = z (((j.1 : ℝ) + if b then x else 1 - x) / W.length)
  let cw (o : Bool) (p n : ℕ) : List (ℕ × Bool ⊕ ℕ) :=
    (if o then (List.range p).flatMap fun k =>
        [.inl (2 * k, true), .inl (2 * k + 1, true), .inl (2 * k, false), .inl (2 * k + 1, false)]
      else (List.range p).flatMap fun k => [.inl (k, true), .inl (k, true)]) ++
    (List.range n).flatMap fun j => [.inl (2 * p + j, true), .inr 0, .inl (2 * p + j, false)]
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  Nonempty (Quot (WR [.inl (0, true), .inl (0, false)]) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
  ∀ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) →
    Nonempty (Quot (WR (cw o p n)) ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1.H2 := by
  intro hTri hMoves hNorm hCanon M _ _ _ _ _ _ V _ _ F hcard hM
  obtain ⟨W, hlen, hcnt, ⟨eW⟩⟩ := hTri M V F hcard hM
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let WR (W : List (ℕ × Bool ⊕ ℕ)) (u v : D) :=
    ∃ (i j : Fin W.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
      W[i] = .inl (l, a) ∧ W[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
      u = z (((i.1 : ℝ) + if a then x else 1 - x) / W.length) ∧
      v = z (((j.1 : ℝ) + if b then x else 1 - x) / W.length)
  rcases hNorm (fun A B => Nonempty (Quot (WR A) ≃ₜ Quot (WR B))) hMoves W hlen hcnt with
    hS | ⟨o, p, n, hcond, hC⟩
  · obtain ⟨eS⟩ := hS
    obtain ⟨eSph⟩ := hCanon.1
    exact Or.inl ⟨eW.trans (eS.trans eSph)⟩
  · obtain ⟨eC⟩ := hC
    obtain ⟨eQ⟩ := hCanon.2 o p n hcond
    exact Or.inr ⟨o, p, n, hcond, ⟨eW.trans (eC.trans eQ)⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2
