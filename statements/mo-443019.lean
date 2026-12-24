import Mathlib

/-!
# Short Exact Sequences for `sl₂` Verma and Dual Verma Modules

Source: https://mathoverflow.net/q/443019 (question body, example for `sl₂`,
and answer noting the common central character `χ_λ = χ_{v · λ}`).

Statement: Over any field `k` of characteristic zero, the standard `sl₂(k)`
Verma modules `M_λ` (`λ ∈ k`), restricted (contragredient) dual Verma module
`M_λ^∨`, and trivial 1-dimensional module `L_0` satisfy:
1. Both `M_0`, `M_0^∨`, and `M_{-2}` are annihilated by the Casimir element
   `C = 4 F E + H² + 2 H` (corresponding to `χ_0 = χ_{-2}`), and the weight
   decomposition of `M_0^∨` pairs nondegenerately with `M_0` under the Chevalley
   transpose (`⟨H φ, u⟩ = ⟨φ, H u⟩`, `⟨E φ, u⟩ = ⟨φ, F u⟩`, `⟨F φ, u⟩ = ⟨φ, E u⟩`).
2. `M_λ` satisfies the universal property of highest-weight Verma modules: for
   any `sl₂(k)`-module `V` and vector `w ∈ V` with `H w = λ • w` and `E w = 0`,
   there exists a unique `sl₂(k)`-module homomorphism `M_λ → V` sending `v_0 ↦ w`.
3. There exist `sl₂(k)`-module short exact sequences
   `0 → M_{-2} → M_0 → L_0 → 0` and `0 → L_0 → M_0^∨ → M_{-2} → 0`.
4. `M_{-2}` is irreducible (no proper nonzero `sl₂(k)`-submodule), and
   `M_0` is not isomorphic to `M_0^∨` as an `sl₂(k)`-module (their spaces of
   singular vectors `ker E` have different behavior: `v_1 ≠ 0` lies in
   `ker E` of `M_0` and is killed by `E` while `F v_0 = v_1`, whereas in `M_0^∨`
   every nonzero element of `ker E` lies in the submodule `k · δ_0` killed by `F`).

Conventions:
- `Sl2Mod k V` packages linear operators `E, F, H : V →ₗ[k] V` satisfying the
  `sl₂(k)` commutation relations `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`.
- `Sl2Hom S T` packages `k`-linear maps intertwining `E, F, H`.
- `vermaMod k λ` has underlying space `ℕ →₀ k` with basis `v_n = Finsupp.single n 1`.
- `dualVermaMod k λ` has underlying space `ℕ →₀ k` representing the restricted
  dual `⨁_n (M_λ[λ - 2n])*` with Chevalley-transpose `sl₂(k)` action.
- `trivialMod k` has underlying space `k` with `E = F = H = 0`.
- Not formalized: general simple Lie algebras, Beilinson-Bernstein D-module
  localization, or classification of morphisms between general twisted Verma modules.

Credit: @yhay81
-/

namespace OMA.S_mo_443019

open scoped Classical

/-- A representation of the Lie algebra `sl₂(k)` on a `k`-vector space `V`. -/
structure Sl2Mod (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] where
  E : V →ₗ[k] V
  F : V →ₗ[k] V
  H : V →ₗ[k] V
  bracket_HE : H.comp E - E.comp H = (2 : k) • E
  bracket_HF : H.comp F - F.comp H = (-2 : k) • F
  bracket_EF : E.comp F - F.comp E = H

/-- A homomorphism of `sl₂(k)`-modules. -/
structure Sl2Hom {k : Type} [Field k] {V W : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (S : Sl2Mod k V) (T : Sl2Mod k W) where
  toLinearMap : V →ₗ[k] W
  map_E : ∀ v, toLinearMap (S.E v) = T.E (toLinearMap v)
  map_F : ∀ v, toLinearMap (S.F v) = T.F (toLinearMap v)
  map_H : ∀ v, toLinearMap (S.H v) = T.H (toLinearMap v)

/-- The scaled Casimir operator `4 F E + H² + 2 H` on an `sl₂(k)`-module. -/
def casimir {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (S : Sl2Mod k V) : V →ₗ[k] V :=
  (4 : k) • (S.F.comp S.E) + S.H.comp S.H + (2 : k) • S.H

/-- `Sl2Mod`-submodules of `V`. -/
def IsSl2Submodule {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (S : Sl2Mod k V) (U : Submodule k V) : Prop :=
  (∀ v ∈ U, S.E v ∈ U) ∧ (∀ v ∈ U, S.F v ∈ U) ∧ (∀ v ∈ U, S.H v ∈ U)

/-- Standard Verma module `M_λ` on `ℕ →₀ k` with `v_n = Finsupp.single n 1`. -/
noncomputable def vermaMod (k : Type) [Field k] (lam : k) : Sl2Mod k (ℕ →₀ k) where
  E := Finsupp.lsum k fun n =>
    if n = 0 then 0 else ((n : k) * (lam - ((n - 1 : ℕ) : k))) • Finsupp.lsingle (n - 1)
  F := Finsupp.lsum k fun n => Finsupp.lsingle (n + 1)
  H := Finsupp.lsum k fun n => (lam - 2 * (n : k)) • Finsupp.lsingle n
  bracket_HE := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, LinearMap.zero_apply, map_zero, smul_zero, zero_sub, neg_eq_zero,
        Finsupp.smul_single, Finsupp.lsum_single]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, LinearMap.smul_apply,
        Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
      rw [← Finsupp.single_sub]
      refine congrArg (Finsupp.single m) ?_
      push_cast; ring
  bracket_HF := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
    rw [← Finsupp.single_sub]
    refine congrArg (Finsupp.single (n + 1)) ?_
    push_cast; ring
  bracket_EF := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, LinearMap.zero_apply, map_zero, sub_zero, Finsupp.smul_single, smul_eq_mul]
      rw [if_neg (Nat.succ_ne_zero 0)]
      simp only [Nat.add_sub_cancel, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
      refine congrArg (Finsupp.single 0) ?_
      push_cast; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, LinearMap.smul_apply,
        Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
      rw [← Finsupp.single_sub]
      refine congrArg (Finsupp.single (m + 1)) ?_
      push_cast; ring

/-- Restricted (contragredient) dual Verma module `M_λ^∨` on `ℕ →₀ k` with Chevalley-transpose action. -/
noncomputable def dualVermaMod (k : Type) [Field k] (lam : k) : Sl2Mod k (ℕ →₀ k) where
  E := Finsupp.lsum k fun n => if n = 0 then 0 else Finsupp.lsingle (n - 1)
  F := Finsupp.lsum k fun n => (((n + 1 : ℕ) : k) * (lam - (n : k))) • Finsupp.lsingle (n + 1)
  H := Finsupp.lsum k fun n => (lam - 2 * (n : k)) • Finsupp.lsingle n
  bracket_HE := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, LinearMap.zero_apply, map_zero, smul_zero, zero_sub, neg_eq_zero,
        Finsupp.smul_single, Finsupp.lsum_single]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, LinearMap.smul_apply,
        Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
      rw [← Finsupp.single_sub]
      refine congrArg (Finsupp.single m) ?_
      push_cast; ring
  bracket_HF := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
    rw [← Finsupp.single_sub]
    refine congrArg (Finsupp.single (n + 1)) ?_
    push_cast; ring
  bracket_EF := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsum_single, Finsupp.lsingle_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, LinearMap.zero_apply, map_zero, sub_zero, Finsupp.smul_single, smul_eq_mul]
      rw [Finsupp.lsum_single, if_neg (Nat.succ_ne_zero 0)]
      simp only [Nat.add_sub_cancel, Finsupp.lsingle_apply]
      refine congrArg (Finsupp.single 0) ?_
      push_cast; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, LinearMap.smul_apply,
        Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
      rw [← Finsupp.single_sub]
      refine congrArg (Finsupp.single (m + 1)) ?_
      push_cast; ring

/-- The trivial 1-dimensional `sl₂(k)`-module `L_0`. -/
def trivialMod (k : Type) [Field k] : Sl2Mod k k where
  E := 0
  F := 0
  H := 0
  bracket_HE := by simp
  bracket_HF := by simp
  bracket_EF := by simp

/-- The canonical weight-wise nondegenerate bilinear pairing between `M_λ^∨` and `M_λ`. -/
noncomputable def weightPair (k : Type) [Field k] (φ u : ℕ →₀ k) : k :=
  φ.sum fun n a => a * u n

theorem main : ∀ (k : Type) [Field k] [CharZero k],
    -- (1) Casimir eigenvalue 0 on M_0, M_0^∨, M_{-2} and nondegenerate Chevalley-transpose pairing
    (casimir (vermaMod k 0) = 0 ∧
     casimir (dualVermaMod k 0) = 0 ∧
     casimir (vermaMod k (-2)) = 0 ∧
     (∀ φ u : ℕ →₀ k,
       weightPair k ((dualVermaMod k 0).H φ) u = weightPair k φ ((vermaMod k 0).H u) ∧
       weightPair k ((dualVermaMod k 0).E φ) u = weightPair k φ ((vermaMod k 0).F u) ∧
       weightPair k ((dualVermaMod k 0).F φ) u = weightPair k φ ((vermaMod k 0).E u)) ∧
     (∀ φ : ℕ →₀ k, (∀ u : ℕ →₀ k, weightPair k φ u = 0) → φ = 0)) ∧
    -- (2) Universal property of Verma modules M_λ
    (∀ (lam : k) (V : Type) [AddCommGroup V] [Module k V] (S : Sl2Mod k V) (w : V),
      S.H w = lam • w → S.E w = 0 →
      ∃! f : Sl2Hom (vermaMod k lam) S, f.toLinearMap (Finsupp.single 0 1) = w) ∧
    -- (3) Short exact sequences 0 → M_{-2} → M_0 → L_0 → 0 and 0 → L_0 → M_0^∨ → M_{-2} → 0
    (∃ (ι : Sl2Hom (vermaMod k (-2)) (vermaMod k 0))
       (π : Sl2Hom (vermaMod k 0) (trivialMod k)),
       Function.Injective ι.toLinearMap ∧
       Function.Surjective π.toLinearMap ∧
       LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap) ∧
    (∃ (j : Sl2Hom (trivialMod k) (dualVermaMod k 0))
       (q : Sl2Hom (dualVermaMod k 0) (vermaMod k (-2))),
       Function.Injective j.toLinearMap ∧
       Function.Surjective q.toLinearMap ∧
       LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap) ∧
    -- (4) M_{-2} is irreducible and M_0 is not isomorphic to M_0^∨
    (∀ U : Submodule k (ℕ →₀ k), IsSl2Submodule (vermaMod k (-2)) U → U = ⊥ ∨ U = ⊤) ∧
    (¬ ∃ e : Sl2Hom (vermaMod k 0) (dualVermaMod k 0), Function.Bijective e.toLinearMap) := by
  sorry

end OMA.S_mo_443019
