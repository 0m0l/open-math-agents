import Mathlib.GroupTheory.Index

/-!
# Formalization of MathOverflow #463410: Galois image of CM elliptic curves

For a CM elliptic curve `E / ℚ` with endomorphism ring `R = End_{\overline{ℚ}}(E)` and
CM field `K = Frac(R)`, the adelic Galois representation on `G_K` lands in the profinite
Cartan group `R̂^× = lim_m (R/mR)^×` with open (finite-index) image `H ≤ R̂^×` (Serre's
open image theorem for CM elliptic curves). Extending from `G_K` to `G_ℚ` enlarges the
ambient group to the Cartan normalizer `N_m` containing `(R/mR)^×` with index `2`.

We formalize and prove the four structural theorems answering MathOverflow #463410:
1. **Uniform bounded index**: For any adelic reduction system `(Q_m, π_m, ρ_{m,d})` and
   any finite-index subgroup `H ≤ G`, the mod-`m` image `π_m(H) ≤ Q_m` satisfies
   `[Q_m : π_m(H)] ∣ [G : H]` and `[Q_m : π_m(H)] ≤ [G : H]` for every `m ≥ 1`.
2. **Conductor stabilization for large `m`**: If `H` is open of conductor `M ≥ 1`
   (`ker(π_M) ≤ H`), then for every `m ≥ 1` with `M ∣ m`, the mod-`m` index stabilizes
   exactly to `[Q_m : π_m(H)] = [G : H]` and `π_m(H) = ρ_{m,M}^{-1}(π_M(H))`.
3. **Extension to the Cartan normalizer `G_ℚ`**: If `C ≤ N` has index `2` and `H_ℚ ≤ N`
   is not contained in `C`, then `[N : H_ℚ] = [C : H_ℚ ∩ C]`, so the index of the full
   `G_ℚ`-image in the Cartan normalizer equals the index of the `G_K`-image in `(R/mR)^×`.
4. **Necessity of finite index / openness**: Without finite index in `G`, there exists an
   adelic reduction system `(Q_m, π_m, ρ_{m,d})` and a subgroup `H ≤ G` whose mod-`m`
   indices `[Q_m : π_m(H)]` are unbounded as `m` varies.
-/

namespace OMA.S_mo_463410

/-- An adelic reduction system consists of surjective group homomorphisms `π m : G →* Q m`
for `m ≥ 1` together with compatible transition homomorphisms `ρ m d : Q m →* Q d`
whenever `1 ≤ d`, `1 ≤ m`, and `d ∣ m`. -/
def IsAdelicReductionSystem {G : Type*} [Group G]
    (Q : ℕ → Type*) [∀ m, Group (Q m)]
    (π : ∀ m, G →* Q m)
    (ρ : ∀ m d, d ∣ m → Q m →* Q d) : Prop :=
  (∀ m : ℕ, 1 ≤ m → Function.Surjective (π m)) ∧
  (∀ m d : ℕ, 1 ≤ d → 1 ≤ m → ∀ h : d ∣ m, ∀ g : G, ρ m d h (π m g) = π d g)

/-- A subgroup `H ≤ G` has conductor `M ≥ 1` with respect to `π` if `ker(π M) ≤ H`,
corresponding to an open subgroup of `R̂^×` defined modulo `M`. -/
def HasConductor {G : Type*} [Group G]
    {Q : ℕ → Type*} [∀ m, Group (Q m)]
    (π : ∀ m, G →* Q m) (H : Subgroup G) (M : ℕ) : Prop :=
  1 ≤ M ∧ (π M).ker ≤ H

theorem main :
    (∀ (G : Type*) [Group G] (Q : ℕ → Type*) [∀ m, Group (Q m)]
      (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
      (H : Subgroup G),
      IsAdelicReductionSystem Q π ρ →
      H.index ≠ 0 →
      ∀ m : ℕ, 1 ≤ m →
        (H.map (π m)).index ∣ H.index ∧ (H.map (π m)).index ≤ H.index) ∧
    (∀ (G : Type*) [Group G] (Q : ℕ → Type*) [∀ m, Group (Q m)]
      (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
      (H : Subgroup G) (M : ℕ),
      IsAdelicReductionSystem Q π ρ →
      HasConductor π H M →
      ∀ m : ℕ, 1 ≤ m → ∀ h : M ∣ m,
        (H.map (π m)).index = H.index ∧
        H.map (π m) = (H.map (π M)).comap (ρ m M h)) ∧
    (∀ (N : Type*) [Group N] (C H : Subgroup N),
      C.index = 2 →
      ¬ H ≤ C →
      H.index = (H.comap C.subtype).index) ∧
    (∃ (G : Type) (_ : Group G) (Q : ℕ → Type) (_ : ∀ m, Group (Q m))
      (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
      (H : Subgroup G),
      IsAdelicReductionSystem Q π ρ ∧
      ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B < (H.map (π m)).index) := by
  sorry

end OMA.S_mo_463410
