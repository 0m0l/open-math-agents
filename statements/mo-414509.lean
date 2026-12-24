import Mathlib

/-!
# Orthogonal Group Inclusion into the Frame Bundle of `S^n` is a Homotopy Equivalence

Source: https://mathoverflow.net/q/414509 (question body)
Credit: @yhay81

The question recalls the fiber sequence `Diff_∂(D^n) → Diff(S^n) → Fr(S^n)` and
notes that, by Gram-Schmidt orthonormalization, the composite map
`O(n+1) ↪ Diff(S^n) → Fr(S^n)` into the total space of the frame bundle of `S^n`
is a homotopy equivalence.

Conventions in Mathlib:
- `E n := EuclideanSpace ℝ (Fin (n + 1))`.
- The total space `Fr(S^n)` of the frame bundle of `S^n ⊂ ℝ^{n+1}` is modeled as
  `SphereFrame n`, pairs `(x, v)` with `x ∈ E n`, `‖x‖ = 1`, `v : Fin n → E n`
  orthogonal to `x` (i.e., tangent vectors in `T_x S^n`), such that `Fin.cons x v`
  is `ℝ`-linearly independent (equivalently, `v` is a basis of `T_x S^n`), with the
  subspace topology from `E n × (Fin n → E n)`.
- `O(n+1)` is `Matrix.orthogonalGroup (Fin (n + 1)) ℝ` with the subspace topology.
- The inclusion `inclFrame n : O(n+1) → SphereFrame n` sends an orthogonal matrix `M`
  to its 0-th column `x` and remaining columns `v`.
- We prove that for every `n : ℕ`, there exists a `ContinuousMap.HomotopyEquiv`
  between `Matrix.orthogonalGroup (Fin (n + 1)) ℝ` and `SphereFrame n` whose
  forward map is `inclFrame n` (in fact, a strong deformation retraction).

We do not formalize `Diff(S^n)`, `Diff_∂(D^n)`, `ℝP^n`-bundles, mapping class groups,
or the long exact sequence of homotopy groups.
-/

namespace OMA.S_mo_414509

/-- Euclidean ambient space `ℝ^{n+1}`. -/
abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The total space `Fr(S^n)` of the frame bundle of `S^n ⊂ ℝ^{n+1}`:
a basepoint `x ∈ S^n` together with a linearly independent `n`-frame of vectors
tangent to `S^n` at `x` (orthogonal to `x`). -/
def SphereFrame (n : ℕ) : Type :=
  { p : Amb n × (Fin n → Amb n) //
    ‖p.1‖ = 1 ∧ (∀ i : Fin n, inner ℝ p.1 (p.2 i) = 0) ∧
    LinearIndependent ℝ (Fin.cons p.1 p.2) }

instance (n : ℕ) : TopologicalSpace (SphereFrame n) :=
  instTopologicalSpaceSubtype

/-- The `k`-th column of an `(n+1) × (n+1)` real matrix as a vector in `ℝ^{n+1}`. -/
def matCol {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1)) : Amb n :=
  WithLp.equiv 2 (Fin (n + 1) → ℝ) |>.symm (fun j => M j k)

/-- Every orthogonal matrix gives a point of `Fr(S^n)` via its columns. -/
noncomputable def inclFrame (n : ℕ)
    (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : SphereFrame n :=
  ⟨(matCol M.1 0, fun i => matCol M.1 i.succ), by
    have hM : M.1.transpose * M.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp M.2
    have hinner : ∀ a b : Fin (n + 1), inner ℝ (matCol M.1 a) (matCol M.1 b) =
        if a = b then 1 else 0 := by
      intro a b
      have h := congrFun (congrFun hM a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      change ∑ j : Fin (n + 1), M.1 j b * M.1 j a = if a = b then 1 else 0
      simpa only [mul_comm] using h
    have horth : Orthonormal ℝ (Fin.cons (matCol M.1 0) (fun i => matCol M.1 i.succ)) := by
      have hcons : Fin.cons (matCol M.1 0) (fun i => matCol M.1 i.succ) = matCol M.1 := by
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      rw [hcons]
      refine ⟨fun k => ?_, fun {a b} hab => ?_⟩
      · have hk := hinner k k
        rw [if_pos rfl, real_inner_self_eq_norm_sq] at hk
        nlinarith [norm_nonneg (matCol M.1 k)]
      · simpa only [if_neg hab] using hinner a b
    refine ⟨horth.1 0, fun i => horth.2 (Fin.succ_ne_zero i).symm, horth.linearIndependent⟩⟩

theorem main :
    ∀ n : ℕ,
      ∃ e : ContinuousMap.HomotopyEquiv
          (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (SphereFrame n),
        ∀ M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, e.toFun M = inclFrame n M := by
  sorry

end OMA.S_mo_414509
