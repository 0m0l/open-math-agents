import OMAReductions.R_mo_339013_R1
import Mathlib

/-!
# Recovering the highest-weight line by passing to a quotient
Step mo-339013.R1.H1. Credit: @samuelkahessay.

Energy need only preserve the given subspace W. In V/W the image of
any energy eigenvector remains in its eigenspace, possibly becoming zero.
Different eigenspaces are algebraically independent there. In particular
no nonzero image of the highest weight line can belong to the sum of
all the higher eigenspaces, even when W is not closed.
-/

open scoped InnerProductSpace
open OMA.S_mo_339013
namespace OMA.EnergyQuotient
noncomputable section

/-- Eigenvectors descend through any invariant subspace. -/
private lemma eigen_image {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {W : Submodule ℂ V} (hs : W ≤ W.comap T)
    {r : ℂ} {x : V} (he : T x = r • x) :
    W.mkQ x ∈ Module.End.eigenspace (W.mapQ W T hs) r := by
  apply Module.End.mem_eigenspace_iff.mpr
  change W.mkQ (T x) = r • W.mkQ x
  rw [he, map_smul]

/-- An eigenvector congruent to a sum of other energy components is
zero modulo the invariant subspace. -/
private lemma recover {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {W : Submodule ℂ V} (hs : W ≤ W.comap T)
    {r : ℂ} {x v : V} (hv : T v = r • v) (hx : x ∈ W)
    (h : W.mkQ (v - x) ∈ ⨆ (s : ℂ) (_ : s ≠ r), Module.End.eigenspace (W.mapQ W T hs) s) :
    v ∈ W := by
  have he : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
  rw [map_sub, he, sub_zero] at h
  exact (Submodule.Quotient.mk_eq_zero W).mp
    (Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep (W.mapQ W T hs) r) _
      (eigen_image hs hv) h)

-- Energy and orthogonality on descendants, from the proof by @xor2k.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/mo-339013.lean#L115 (via LTS Wiki)
private lemma inner_cons (X : HighestWeightModule) (n : ℕ) (w : List ℕ) :
    ⟪X.topVector, descendant X.L X.topVector (n :: w)⟫_ℂ = 0 := by
  rw [descendant, show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, ← X.adjoint,
    X.positive_kills _ (by omega), inner_zero_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/mo-339013.lean#L157 (via LTS Wiki)
private def level : List ℕ → ℕ
  | [] => 0
  | n :: w => n + 1 + level w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76002f1a5bf04546abcde4de081829462a2e5f13/proofs/mo-339013.lean#L161 (via LTS Wiki)
private lemma energy_desc (X : HighestWeightModule) (w : List ℕ) :
    X.L 0 (descendant X.L X.topVector w) =
      ((X.h : ℂ) + (level w : ℂ)) • descendant X.L X.topVector w := by
  induction w with
  | nil => simpa [descendant, level] using X.energy_top
  | cons n w ih =>
      let j : ℤ := -(n : ℤ) - 1
      have hj : j ≠ 0 := by dsimp [j]; omega
      change X.L 0 (X.L j (descendant X.L X.topVector w)) = _
      rw [sub_eq_iff_eq_add.mp (X.relations 0 j (descendant X.L X.topVector w)), ih]
      simp only [centralTerm, zero_add, hj, if_false, zero_mul, zero_smul, add_zero,
        Int.cast_zero, zero_sub, map_smul, ← add_smul, descendant, level, Nat.cast_add,
        Nat.cast_one, j, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      congr 1
      ring

/-- The (unnormalized) rank-one projection onto the top line
preserves every energy-invariant subspace. -/
theorem projection_mem (X : HighestWeightModule) (W : Submodule ℂ X.V)
    (hinv : ∀ x ∈ W, X.L 0 x ∈ W) (x : X.V) (hx : x ∈ W) :
    ⟪X.topVector, x⟫_ℂ • X.topVector ∈ W := by
  have hs : W ≤ W.comap (X.L 0) := fun y hy => hinv y hy
  let T : Module.End ℂ (X.V ⧸ W) := W.mapQ W (X.L 0) hs
  let U := ⨆ (s : ℂ) (_ : s ≠ (X.h : ℂ)), T.eigenspace s
  let v := X.topVector
  let d := ⟪v, v⟫_ℂ
  have haux (y : X.V) : W.mkQ (⟪v, y⟫_ℂ • v - d • y) ∈ U := by
    have hy : y ∈ cyclic X.L v := by rw [show v = X.topVector from rfl, X.generated]; trivial
    refine Submodule.span_induction
      (p := fun z _ => W.mkQ (⟪v, z⟫_ℂ • v - d • z) ∈ U) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, rfl⟩
      cases w with
      | nil => simp [descendant, d]
      | cons n w =>
          let z := descendant X.L v (n :: w)
          have hne : (X.h : ℂ) + (level (n :: w) : ℂ) ≠ (X.h : ℂ) := by
            have hpos : 0 < level (n :: w) := by simp [level]
            simpa using (show (level (n :: w) : ℂ) ≠ 0 by exact_mod_cast hpos.ne')
          have hmem : W.mkQ z ∈ U :=
            (le_iSup₂_of_le _ hne le_rfl : T.eigenspace _ ≤ U)
              (eigen_image hs (energy_desc X (n :: w)))
          change W.mkQ (⟪v, z⟫_ℂ • v - d • z) ∈ U
          rw [show ⟪v, z⟫_ℂ = 0 from inner_cons X n w, zero_smul, zero_sub, map_neg, map_smul]
          exact U.neg_mem (U.smul_mem d hmem)
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_right, add_smul, smul_add, add_sub_add_comm, map_add]
      exact U.add_mem ha hb
    · intro c a _ ha
      rw [inner_smul_right, mul_smul, smul_comm d c a, ← smul_sub, map_smul]
      exact U.smul_mem c ha
  apply recover hs (r := (X.h : ℂ)) _ (W.smul_mem d hx) (haux x)
  rw [map_smul, X.energy_top, smul_comm]

end
end OMA.EnergyQuotient

theorem OMA.solution : OMA.R_mo_339013_R1.H1 := by
  rintro X W h ⟨x, hx, hne⟩
  exact (W.smul_mem_iff hne).mp (OMA.EnergyQuotient.projection_mem X W h x hx)
