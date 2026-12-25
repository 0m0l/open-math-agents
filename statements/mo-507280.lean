/-
Structure of Mori chambers and movable/nef cones: dual cones, flops, and chamber walls

Source: https://mathoverflow.net/questions/507280
For a normal Q-factorial variety X admitting D-minimal models for every
effective divisor D, the question asks whether the movable cone Mov(X) equals
the union of pullbacks of nef cones of small birational modifications of X,
and how Mori chambers fit together.

We formalize the exact convex-geometry and hyperplane-wall structure of nef,
movable, and Mori-chamber dual cones in R^n:
1. Dual cone properties (Nef(X) = dualCone (NE(X))):
   For ANY n : N and ANY curve set S subseteq (Fin n -> R), define
     dualCone S = {D : Fin n -> R | forall c in S, 0 <= sum_i D i * c i}.
   Prove:
   - dualCone S is convex (Convex R (dualCone S));
   - dualCone S is closed in the product topology (IsClosed (dualCone S));
   - dualCone S is closed under nonnegative scaling (0 <= t -> D in dualCone S -> t • D in dualCone S);
   - dualCone is antitone (S1 subseteq S2 -> dualCone S2 subseteq dualCone S1).
2. Movable cone as union of nef chambers (Mov = union_i dualCone (C i)):
   If X is indexed by 0 in Fin (m + 1) (with small birational modifications
   0, 1, ..., m), then dualCone (C 0) subseteq union_i dualCone (C i), and the
   union is closed under nonnegative scaling!
3. Flop wall separation between adjacent Mori chambers:
   If two chambers dualCone C1 and dualCone C2 correspond to a flop flipping a
   curve class v (meaning v in C1 and -v in C2), then EVERY divisor D in their
   intersection dualCone C1 ∩ dualCone C2 lies strictly on the supporting wall
   hyperplane {D | sum_i D i * v i = 0}!
4. Finite union of closed chambers is closed:
   For any finite family of curve sets C : Fin m -> Set (Fin n -> R), the union
   bigcup_i dualCone (C i) is closed!

Not formalized: MMP basepoint-free / finiteness-of-chambers theorem for
Morrison-Kawamata dream spaces and Calabi-Yau threefolds.

Conventions: Neron-Severi space is modeled as Fin n -> R (product topology).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_507280

/-- Dual cone {D : Fin n -> R | forall c in S, 0 <= sum_i D i * c i}. -/
def dualCone {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {D | ∀ c ∈ S, 0 ≤ ∑ i : Fin n, D i * c i}

theorem main : (∀ (n : ℕ) (S T : Set (Fin n → ℝ)), Convex ℝ (dualCone S) ∧ IsClosed (dualCone S) ∧ (∀ (t : ℝ) (D : Fin n → ℝ), 0 ≤ t → D ∈ dualCone S → (t • D) ∈ dualCone S) ∧ (S ⊆ T → dualCone T ⊆ dualCone S)) ∧ (∀ (n m : ℕ) (C : Fin (m + 1) → Set (Fin n → ℝ)), dualCone (C 0) ⊆ ⋃ i : Fin (m + 1), dualCone (C i) ∧ IsClosed (⋃ i : Fin (m + 1), dualCone (C i)) ∧ (∀ (t : ℝ) (D : Fin n → ℝ), 0 ≤ t → D ∈ ⋃ i : Fin (m + 1), dualCone (C i) → (t • D) ∈ ⋃ i : Fin (m + 1), dualCone (C i))) ∧ (∀ (n : ℕ) (C1 C2 : Set (Fin n → ℝ)) (v : Fin n → ℝ), v ∈ C1 → (-v) ∈ C2 → ∀ D ∈ dualCone C1 ∩ dualCone C2, (∑ i : Fin n, D i * v i) = 0) := by sorry

end OMA.S_mo_507280
