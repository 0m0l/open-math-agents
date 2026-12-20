import OMAStatements.S_mo_507140
import Mathlib

/-!
Disproof. Credit: this is the asker's own remark that the orbit-type condition does not follow
from a stable framing "eg when M = G"; rick's MO answer gives a one-dimensional version
(`G = S^1` or `Z_4` acting on `S^1/Z_2`, `V = ℂ ⊕ ℝ`, `W = ℂ`).

Here: `G = Perm (Fin 2)` (the cyclic group of order 2) acts on the 0-dimensional manifold
`M = Fin 2` (discrete) by permutation, and `V = W = ℝ` carry the trivial representation. The
tangent spaces are `ℝ^0`, so `e x (v, w) = w` is an equivariant stable framing `T M ⊕ W ≅ V`.
Any equivariant `f : M → V × ℝ^n` satisfies `f (σ • x) = f x`, since the target action is
trivial, whereas the swap `σ` moves `0` to `1`; this contradicts injectivity of the embedding.
-/

open scoped ContDiff Manifold
open Manifold OMA.S_mo_507140

namespace OMA.P_mo_507140

/-- The group: permutations of two points. -/
abbrev G2 : Type := Equiv.Perm (Fin 2)

instance instUniqueE0 : Unique (E 0) := inferInstance

instance instChartedFin2 : ChartedSpace (E 0) (Fin 2) := ChartedSpace.ofDiscreteTopology

instance instManifoldFin2 : IsManifold 𝓘(ℝ, E 0) ∞ (Fin 2) :=
  IsManifold.of_discreteTopology ∞

/-- The fibrewise isomorphism `T_x M × ℝ ≃ ℝ`, `(v, w) ↦ w` (here `T_x M = ℝ^0`). -/
noncomputable def eqv (x : Fin 2) : (TangentSpace 𝓘(ℝ, E 0) x × ℝ) ≃L[ℝ] ℝ where
  toFun p := p.2
  invFun r := (0, r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext (@Subsingleton.elim (E 0) inferInstance _ _) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

/-- The equivariant stable framing of `Fin 2` with `V = W = ℝ` trivial. -/
noncomputable def framing :
    EquivStableFraming G2 0 (Fin 2) ℝ ℝ (Representation.trivial ℝ G2 ℝ)
      (Representation.trivial ℝ G2 ℝ) where
  e := eqv
  smooth := contMDiff_snd
  equivariant g x v w := by
    simp only [Representation.trivial_apply]
    rfl

theorem smoothAction : SmoothAction G2 0 (Fin 2) := fun _ => contMDiff_of_discreteTopology

end OMA.P_mo_507140

open OMA.P_mo_507140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  obtain ⟨n, f, hf, heq⟩ := h G2 0 (Fin 2) smoothAction ℝ ℝ (Representation.trivial ℝ G2 ℝ)
    (Representation.trivial ℝ G2 ℝ) ⟨framing⟩
  have h1 := heq (Equiv.swap 0 1) 0
  simp only [Representation.trivial_apply, Prod.mk.eta, Equiv.Perm.smul_def,
    Equiv.swap_apply_left] at h1
  exact absurd (hf.isEmbedding.injective h1) (by decide)
