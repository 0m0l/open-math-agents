import Mathlib

/-!
# Mayhew–Royle conjecture for vector configurations: every (m, r, N) with 1 ≤ N ≤ C(m,r) is realizable, except (6, 3, 11)

Source: https://arxiv.org/abs/1402.6048
Credit: @SkylerIreland

Let `K = ℂ`. For labelled vectors `v_1, …, v_m` in a `K`-vector space (repeated or parallel
vectors allowed, counted as distinct elements) put `r = dim_K ⟨v_1, …, v_m⟩` and let `N` be the
number of subsets `S ⊆ [m]` such that `{v_i : i ∈ S}` is linearly independent and maximal with
this property (the number of bases of the represented matroid). Trivially `0 ≤ r ≤ m` and
`1 ≤ N ≤ C(m, r)`.

Conjecture (Mayhew and Royle; Conjecture 1.3 of Fan–Wong, arXiv:1402.6048): for every `m, r, N`
with `0 ≤ r ≤ m` and `1 ≤ N ≤ C(m, r)`, if `(m, r, N) ≠ (6, 3, 11)`, then there exist a
`K`-vector space and labelled vectors `v_1, …, v_m` in it whose rank is `r` and which have
exactly `N` maximal linearly independent subsets. (de Mier proved that `(6, 3, 11)` is not
realizable.)

The vectors are indexed by `Fin m`, and `N` counts index sets `S`, so repeated vectors count as
distinct elements: a subfamily is linearly independent as a family indexed by `S`.
-/

namespace OMA.S_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099

/-- `S` indexes a maximal linearly independent subfamily of `v`. -/
def IsMaxIndep {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (v : Fin m → V)
    (S : Finset (Fin m)) : Prop :=
  LinearIndependent ℂ (fun i : S => v i) ∧
    ∀ T : Finset (Fin m), S ⊆ T → LinearIndependent ℂ (fun i : T => v i) → T = S

theorem main : ∀ m r N : ℕ, r ≤ m → 1 ≤ N → N ≤ m.choose r → (m, r, N) ≠ (6, 3, 11) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (v : Fin m → V),
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = r ∧
      Set.ncard {S : Finset (Fin m) | IsMaxIndep v S} = N := by
  sorry

end OMA.S_mayhew_royle_conjecture_for_vector_configurations_every_m_r_p_0099
