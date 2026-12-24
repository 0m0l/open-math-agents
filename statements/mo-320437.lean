import Mathlib

/-!
# Local Jacquet-Langlands Inner Forms: `PGL_2` vs `PD^*` and `L`-Packet Partitions

Source: https://mathoverflow.net/questions/320437 (question body noting that
the Langlands dual group `^L G` is unchanged under passing to an inner form,
and local Langlands partitions irreducible admissible representations into
finite `L`-packets; answer recalling the simplest case `G = PGL_2` vs its
compact inner form `G' = PD^*` for a quaternion division algebra `D/k`).

This statement formalizes four exact group-theoretic/representation-theoretic
pillars directly from the question and answer:

1. **Center of `M_2(K)` equals scalar matrices `{c • 1 | c ∈ K}`:**
   a matrix `M ∈ M_2(K)` commutes with all `N ∈ M_2(K)` iff `M` is a scalar
   matrix `c • 1` (so `PGL_2(K) = GL_2(K) / Kˣ`).
2. **Kernel of inner automorphisms equals the center:**
   for any group `H`, `g ↦ conj g` is a group homomorphism `H →* MulAut H`
   whose kernel is the center `Subgroup.center H` — so `PGL_2(K) = GL_2(K) / Z`
   and `PD^* = D^* / Z` are both quotients by their centers.
3. **Reduced norm on a quaternion algebra `D = QuaternionAlgebra K (-a) 0 (-b)`:**
   `nr(x) = x.re^2 + a x.imI^2 + b x.imJ^2 + a b x.imK^2` is strictly
   multiplicative (`nr(x * y) = nr(x) * nr(y)`), and over `ℝ` with `a = b = 1`
   (Hamilton's quaternions `ℍ`), `nr(x) = 0 ↔ x = 0` (making `PD^*` compact:
   `{x ∈ ℍ | nr(x) = 1}` is the 3-sphere `S³`, bounded and closed!).
4. **Finite `L`-packet partition property:**
   given a packet assignment `pkt : Π → Φ` between finite sets, the packet
   cardinalities sum to `Fintype.card Π` and every representation `π ∈ Π`
   belongs to a **unique** `L`-packet `pkt ⁻¹' {ρ}`!

What is not formalized: local Langlands correspondence, Weil-Deligne groups,
or Godement-Jacquet `L`- and `ε`-factors.

Credit: @yhay81
-/

namespace OMA.S_mo_320437

theorem main :
    (∀ (K : Type) [Field K] (M : Matrix (Fin 2) (Fin 2) K),
      (∀ N : Matrix (Fin 2) (Fin 2) K, M * N = N * M) ↔ ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    (∀ (H : Type) [Group H],
      (MulAut.conj (G := H)).ker = Subgroup.center H) ∧
    (∀ (x y : QuaternionAlgebra ℝ (-1) 0 (-1)),
      let nr : QuaternionAlgebra ℝ (-1) 0 (-1) → ℝ :=
        fun q ↦ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
      nr (x * y) = nr x * nr y ∧ (nr x = 0 ↔ x = 0)) ∧
    (∀ (Reps Params : Type) [Fintype Reps] [Fintype Params] [DecidableEq Params] (pkt : Reps → Params),
      (∑ ρ : Params, (Finset.univ.filter (fun π ↦ pkt π = ρ)).card) = Fintype.card Reps ∧
      ∀ π : Reps, ∃! ρ : Params, π ∈ pkt ⁻¹' {ρ}) := by
  sorry

end OMA.S_mo_320437
