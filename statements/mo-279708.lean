import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Have there been further developments on this scheme for polytope approximations to the unit
# ball of $\ell_p^n$?

Source: https://mathoverflow.net/questions/279708

Following W. Timothy Gowers, *Polytope Approximations of the Unit Ball of $\ell_p^n$*, in *Convex
Geometric Analysis (Berkeley, CA, 1996)*, Math. Sci. Res. Inst. Publ., vol. 34, Cambridge Univ.
Press, Cambridge, 1999, pp. 89--109 (Section 2, pp. 90--92; Section 7(A), p. 107), starting from
`(ℝ, |·|)` one generates the family of discrete ST-spaces `(ℝ^n, ν)` by iterating the coordinate
restriction operation `T` and its dual operation `S(X) = (T(X^*))^*`. The question asks whether
ST-spaces are uniform small-constant renormings of Orlicz spaces.
-/

namespace OMA.S_mo_279708

/-- The dual norm on `ℝ^n` with respect to the standard coordinate pairing. -/
noncomputable def dualNorm {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, ν x ≤ 1 ∧ r = ∑ i : Fin n, x i * y i}

/-- Gowers's operation `T : F_n → F_{n+1}`, assigning to `ν` the smallest `1`-symmetric norm on
`ℝ^{n+1}` whose restriction to every `n` coordinates equals `ν`. -/
noncomputable def opT {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}

/-- Gowers's dual operation `S : F_n → F_{n+1}`, defined by `S(X) = (T(X^*))^*`. -/
noncomputable def opS {n : ℕ} (ν : (Fin n → ℝ) → ℝ) : (Fin (n + 1) → ℝ) → ℝ :=
  dualNorm (opT (dualNorm ν))

/-- Discrete ST-spaces `(ℝ^n, ν)` in the sense of Gowers (1999, Section 2), obtained from
`(ℝ, |·|)` by iterating the operations `T` and `S`. -/
inductive IsSTSpace : (n : ℕ) → ((Fin n → ℝ) → ℝ) → Prop
  | base : IsSTSpace 1 (fun x => |x 0|)
  | stepT {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opT ν)
  | stepS {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opS ν)

/-- A nondegenerate convex Orlicz function `Φ : [0, ∞) → [0, ∞)` (represented as a total function
`ℝ → ℝ` on `Set.Ici 0`): continuous and convex on `[0, ∞)` with `Φ(0) = 0` and `Φ(u) > 0` for all
`u > 0`. -/
def IsOrliczFunction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
    ∀ u : ℝ, 0 < u → 0 < Φ u

/-- The Luxemburg norm on `ℝ^n` associated with an Orlicz function `Φ`. -/
noncomputable def orliczNorm {n : ℕ} (Φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∑ i : Fin n, Φ (|x i| / r) ≤ 1}

/-- Are the ST-spaces of Gowers (1999) uniform small-constant renormings of Orlicz spaces, i.e.,
does there exist a universal constant `C ≥ 1` such that every ST-space norm on `ℝ^n` is
`C`-equivalent to the Luxemburg norm of some Orlicz function? -/
theorem main :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ,
            orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x := by
  sorry

end OMA.S_mo_279708
