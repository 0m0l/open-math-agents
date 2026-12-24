import Mathlib

/-!
# Do finite covers never delay the first Lee–Yang zero of a ferromagnetic Ising model?

Source: https://arxiv.org/abs/2612.02542
Credit: @SkylerIreland

Let `G = (V, E)` be a finite connected graph (multiple edges allowed, no loops) with ferromagnetic
couplings `J_e ∈ (0, ∞)`, and for complex fields `h` let
`Z_G(h) = ∑_{σ ∈ {±1}^V} exp(∑_{e = uv ∈ E} J_e σ_u σ_v + ∑_{v ∈ V} h_v σ_v)`. By the Lee–Yang
theorem, `t ↦ Z_G(it·1)` is real, even and positive at `t = 0`; let
`t_G = min {t > 0 : Z_G(it·1) = 0}` be its first zero. A covering `π : H → G` is a surjective graph
map restricting to a bijection between the edges at `x` and the edges at `π(x)` for every vertex
`x` of `H`; give `H` the pulled-back couplings `J_{ẽ} = J_{π(ẽ)}`. The cover is trivial if every
connected component of `H` maps isomorphically onto `G`. Conjecture (covering conjecture): for
every finite cover `H → G` with pulled-back couplings, `t_H ≤ t_G`, with equality only if the
cover is trivial.

A multigraph is a finite edge type with an endpoint map `E → Sym2 V`; spins are `Bool`, read as
`±1`. A graph map is a vertex map `p` with an edge map `pE` respecting endpoints. Connectivity and
components are those of the simple graph joining two vertices when some edge does. A component
maps isomorphically onto `G` when `p` and `pE` are bijective on its vertices and its edges.
-/

namespace OMA.S_lee_yang_first_zero_covering_conjecture

/-- The spin `±1` of `b`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- `Z(it·1) = ∑_σ exp(∑_{e = uv} J_e σ_u σ_v + i t ∑_v σ_v)`. -/
noncomputable def Z {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (J : E → ℝ) (t : ℝ) : ℂ :=
  ∑ σ : V → Bool, Complex.exp (((∑ e, J e * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v),
    fun u v => mul_comm _ _⟩ (ends e) : ℝ) : ℂ) + Complex.I * t * ((∑ v, spin (σ v) : ℝ) : ℂ))

/-- `t_G`: the first positive zero of `t ↦ Z(it·1)`. -/
noncomputable def firstZero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ Z ends J t = 0}

/-- The simple graph joining two vertices when some edge does. -/
def adj {V E : Type} (ends : E → Sym2 V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, ends e = s(u, v)

/-- `(p, pE)` is a covering map from the multigraph `ends'` onto the multigraph `ends`. -/
def IsCover {V E V' E' : Type} (ends : E → Sym2 V) (ends' : E' → Sym2 V') (p : V' → V)
    (pE : E' → E) : Prop :=
  (∀ e', ends (pE e') = Sym2.map p (ends' e')) ∧ Function.Surjective p ∧
    ∀ x : V', Set.BijOn pE {e' | x ∈ ends' e'} {e | p x ∈ ends e}

/-- Every connected component of the cover maps isomorphically onto the base. -/
def IsTrivial {V E V' E' : Type} (ends' : E' → Sym2 V') (p : V' → V) (pE : E' → E) : Prop :=
  ∀ x : V', Set.BijOn p {y | (adj ends').Reachable x y} Set.univ ∧
    Set.BijOn pE {e' | ∃ y, (adj ends').Reachable x y ∧ y ∈ ends' e'} Set.univ

theorem main : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (J : E → ℝ), (∀ e, ¬ (ends e).IsDiag) → (adj ends).Connected → (∀ e, 0 < J e) →
    ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] (ends' : E' → Sym2 V')
      (p : V' → V) (pE : E' → E), IsCover ends ends' p pE →
      firstZero ends' (J ∘ pE) ≤ firstZero ends J ∧
        (firstZero ends' (J ∘ pE) = firstZero ends J → IsTrivial ends' p pE) := by
  sorry

end OMA.S_lee_yang_first_zero_covering_conjecture
