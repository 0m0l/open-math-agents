import Mathlib.Tactic.Ring

namespace OMA.S_mo_85469

/-- Thurston complexity chi_-(S_{g,b}) = max(0, 2g + b - 2) of a connected compact
    oriented surface of genus g with b boundary components. -/
def chiMinus (g b : Nat) : Nat := (2 * g + b) - 2

/-- Integer vector operations on H^1(M; Z) = Z^d. -/
def addVec {d : Nat} (u v : Fin d → Int) : Fin d → Int := fun i => u i + v i
def negVec {d : Nat} (u : Fin d → Int) : Fin d → Int := fun i => - u i
def smulVec {d : Nat} (k : Int) (u : Fin d → Int) : Fin d → Int := fun i => k * u i

/-- Standard bilinear pairing on Z^d. -/
def dot : {d : Nat} → (Fin d → Int) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | d + 1, u, v =>
    u ⟨d, Nat.lt_succ_self d⟩ * v ⟨d, Nat.lt_succ_self d⟩ +
    dot (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Polytope Thurston seminorm determined by a finite set V of dual integer vertices. -/
def thurstonNorm {d : Nat} (V : List (Fin d → Int)) (u : Fin d → Int) : Nat :=
  V.foldl (fun acc v => max acc (dot u v).natAbs) 0

/-- Closed cone over the dual face corresponding to vertex v in V. -/
def FaceCone {d : Nat} (V : List (Fin d → Int)) (v u : Fin d → Int) : Prop :=
  ∀ w ∈ V, dot u w ≤ dot u v

/-- Open cone over the top-dimensional (fibered) face corresponding to vertex v in V. -/
def OpenFaceCone {d : Nat} (V : List (Fin d → Int)) (v u : Fin d → Int) : Prop :=
  ∀ w ∈ V, w ≠ v → dot u w < dot u v

/-- Helper to construct vectors in Z^2. -/
def vec2 (a b : Int) : Fin 2 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Dual Thurston polytope vertices for the Whitehead link exterior (b_1 = 2). -/
def whiteheadVerts : List (Fin 2 → Int) :=
  [vec2 1 1, vec2 1 (-1), vec2 (-1) 1, vec2 (-1) (-1)]

/-- Basic properties of the Thurston norm and fibered face cones:
    (1) Surface complexity vanishing: chi_-(S_{g,b}) = 0 iff S_{g,b} is a sphere, disk,
        annulus, or torus;
    (2) Polytope Thurston seminorm axioms on Z^d: symmetry, positive homogeneity, and
        triangle inequality for any finite vertex set V;
    (3) Linearity on face cones: for symmetric V and v in V, every u in FaceCone V v
        satisfies 0 <= dot u v and thurstonNorm V u = dot u v, FaceCone V v is closed
        under addition and nonnegative scaling, and thurstonNorm is additive on FaceCone V v;
    (4) Openness / perturbation stability of fibered face cones: if u lies in OpenFaceCone V v,
        then for every w in Z^d, sufficiently large N satisfies m * u + w in OpenFaceCone V v
        for all m >= N;
    (5) Whitehead link exterior: the Thurston norm equals |u_0| + |u_1| (diamond unit ball),
        and the open fibered cone over (1,1) is precisely the open first quadrant u_0 > 0, u_1 > 0. -/
theorem main :
    (∀ g b : Nat, chiMinus g b = 0 ↔ (g = 0 ∧ b ≤ 2) ∨ (g = 1 ∧ b = 0)) ∧
    (∀ {d : Nat} (V : List (Fin d → Int)) (u w : Fin d → Int) (k : Int),
      thurstonNorm V (negVec u) = thurstonNorm V u ∧
      thurstonNorm V (smulVec k u) = k.natAbs * thurstonNorm V u ∧
      thurstonNorm V (addVec u w) ≤ thurstonNorm V u + thurstonNorm V w) ∧
    (∀ {d : Nat} (V : List (Fin d → Int)) (v : Fin d → Int),
      (∀ w ∈ V, negVec w ∈ V) →
      v ∈ V →
      (∀ u : Fin d → Int, FaceCone V v u →
        0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v) ∧
      (∀ u1 u2 : Fin d → Int, FaceCone V v u1 → FaceCone V v u2 →
        FaceCone V v (addVec u1 u2) ∧
        thurstonNorm V (addVec u1 u2) = thurstonNorm V u1 + thurstonNorm V u2) ∧
      (∀ (k : Int) (u : Fin d → Int), 0 ≤ k → FaceCone V v u →
        FaceCone V v (smulVec k u))) ∧
    (∀ {d : Nat} (V : List (Fin d → Int)) (v u w : Fin d → Int),
      OpenFaceCone V v u →
      ∃ N : Nat, ∀ m : Nat, N ≤ m → OpenFaceCone V v (addVec (smulVec (m : Int) u) w)) ∧
    (∀ u : Fin 2 → Int,
      thurstonNorm whiteheadVerts u = (u ⟨0, by decide⟩).natAbs + (u ⟨1, by decide⟩).natAbs ∧
      (OpenFaceCone whiteheadVerts (vec2 1 1) u ↔
        0 < u ⟨0, by decide⟩ ∧ 0 < u ⟨1, by decide⟩)) := by
  sorry

end OMA.S_mo_85469
