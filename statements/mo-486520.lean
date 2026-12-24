import Mathlib.Algebra.Group.Basic

namespace OMA.S_mo_486520

/-!
# Explicit cocycle formulas for the unramified local Tate–Nakayama isomorphism (`mo-486520`)

Source: https://mathoverflow.net/questions/486520

MathOverflow question 486520 asks for explicit cocycle formulas for the local fundamental class
`α_{E/F} ∈ H²(Γ, Eˣ)` and the local Tate–Nakayama isomorphism
`[m] ↦ [m] ∪ α_{E/F} : H⁻¹(Γ, M) → H¹(Γ, M ⊗ Eˣ)`, highlighting Kaletha's explicit inhomogeneous
2-cocycle `z(a, b) = (if a + b < d then 1 else π_F)` in the unramified cyclic case `Γ ≅ ℤ/dℤ`.

We formalize from first principles (writing abelian groups additively, so `1 ∈ Eˣ` is `0` and
multiplication in `Eˣ` is `+`) for any `d ≥ 1` and any `ℤ/dℤ`-module:
1. **Kaletha's 2-cocycle & exact norm coboundary criterion**: For any `Γ`-invariant `π ∈ A`,
   `kalethaCocycle π (a, b) = if a + b < d then 0 else π` is an inhomogeneous 2-cocycle in
   `Z²(ℤ/dℤ, A)`, and it is a 2-coboundary iff `π` lies in the image of the norm map
   `N_Γ(u) = ∑_{j=0}^{d-1} σ^j(u)`.
2. **Non-triviality of the fundamental class**: For `d ≥ 2`, if `v : A → ℤ` is any `Γ`-invariant
   homomorphism with `v(π) = 1` (such as the normalized valuation on `Eˣ`), then
   `kalethaCocycle π` is not a 2-coboundary.
3. **Explicit Tate–Nakayama 1-cocycle map**: For any `Γ`-equivariant bilinear pairing
   `⟨·, ·⟩ : M × A → T` and `Γ`-invariant `π ∈ A`, the map `m ↦ (a ↦ ∑_{j=0}^{a-1} σ^j(⟨m, π⟩))`
   sends `ker(N_Γ : M → M)` additively into `Z¹(ℤ/dℤ, T)` and maps `(σ - 1)M` into `B¹(ℤ/dℤ, T)`,
   inducing a well-defined homomorphism `Ĥ⁻¹(ℤ/dℤ, M) → H¹(ℤ/dℤ, T)`.
4. **Exact two-sided Tate–Nakayama isomorphism `Ĥ⁻¹(ℤ/dℤ, M) ≃ H¹(ℤ/dℤ, M)`**: Every 1-cocycle
   `c ∈ Z¹(ℤ/dℤ, M)` is represented uniquely as `c(a) = ∑_{j=0}^{a-1} σ^j(m)` for a unique
   `m ∈ ker(N_Γ)`, and `c ∈ B¹(ℤ/dℤ, M)` iff `m ∈ (σ - 1)M`.
-/

/-- A `ℤ/dℤ`-module structure on an additive commutative group `M`, given by an automorphism `act`
whose `d`-fold iterate is the identity. -/
structure CyclicMod (d : ℕ) (M : Type) [AddCommGroup M] where
  act : M → M
  map_add : ∀ x y : M, act (x + y) = act x + act y
  iter_d : ∀ x : M, Nat.iterate act d x = x

/-- The `k`-fold action `σ^k(x)` of the generator of `ℤ/dℤ`. -/
def iterAct {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x : M) : M :=
  Nat.iterate S.act k x

/-- Partial norm sum `∑_{j=0}^{k-1} σ^j(x)`. For `k = d`, this is the norm `N_Γ(x)`. -/
def normSum {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) : ℕ → M → M
  | 0, _ => 0
  | k + 1, x => normSum S k x + iterAct S k x

/-- Inhomogeneous 1-cocycle condition for `c : ℤ/dℤ → M`. -/
def IsCocycle1 {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (c : Fin d → M) : Prop :=
  ∀ a b : Fin d,
    c ⟨(a.1 + b.1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩ =
      c a + iterAct S a.1 (c b)

/-- Inhomogeneous 1-coboundary condition for `c : ℤ/dℤ → M`. -/
def IsCoboundary1 {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (c : Fin d → M) : Prop :=
  ∃ x : M, ∀ a : Fin d, c a = iterAct S a.1 x - x

/-- Inhomogeneous 2-cocycle condition for `z : (ℤ/dℤ) × (ℤ/dℤ) → A`. -/
def IsCocycle2 {d : ℕ} {A : Type} [AddCommGroup A] (S : CyclicMod d A)
    (z : Fin d → Fin d → A) : Prop :=
  ∀ a b c : Fin d,
    iterAct S a.1 (z b c) +
      z a ⟨(b.1 + c.1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩ =
    z ⟨(a.1 + b.1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩ c + z a b

/-- Inhomogeneous 2-coboundary condition for `z : (ℤ/dℤ) × (ℤ/dℤ) → A`. -/
def IsCoboundary2 {d : ℕ} {A : Type} [AddCommGroup A] (S : CyclicMod d A)
    (z : Fin d → Fin d → A) : Prop :=
  ∃ f : Fin d → A, ∀ a b : Fin d,
    z a b =
      iterAct S a.1 (f b) -
        f ⟨(a.1 + b.1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩ + f a

/-- Kaletha's explicit unramified fundamental 2-cocycle `z(a, b) = (if a + b < d then 0 else π)`. -/
def kalethaCocycle {d : ℕ} {A : Type} [Zero A] (π : A) : Fin d → Fin d → A :=
  fun a b => if a.1 + b.1 < d then 0 else π

/-- A `ℤ/dℤ`-equivariant bilinear pairing `M × A → T` (modeling `M × Eˣ → M ⊗ Eˣ`). -/
structure EquivPairing {d : ℕ} {M A T : Type}
    [AddCommGroup M] [AddCommGroup A] [AddCommGroup T]
    (SM : CyclicMod d M) (SA : CyclicMod d A) (ST : CyclicMod d T) where
  pair : M → A → T
  map_add_left : ∀ m₁ m₂ : M, ∀ u : A, pair (m₁ + m₂) u = pair m₁ u + pair m₂ u
  map_add_right : ∀ m : M, ∀ u₁ u₂ : A, pair m (u₁ + u₂) = pair m u₁ + pair m u₂
  equivariant : ∀ m : M, ∀ u : A, ST.act (pair m u) = pair (SM.act m) (SA.act u)

/-- Explicit 1-cocycle formula `a ↦ ∑_{j=0}^{a-1} σ^j(⟨m, π⟩)` for the local Tate–Nakayama
cup product `m ∪ α_{E/F}`. -/
def explicitTN {d : ℕ} {M A T : Type}
    [AddCommGroup M] [AddCommGroup A] [AddCommGroup T]
    {SM : CyclicMod d M} {SA : CyclicMod d A} {ST : CyclicMod d T}
    (P : EquivPairing SM SA ST) (π : A) (m : M) : Fin d → T :=
  fun a => normSum ST a.1 (P.pair m π)

/-- Main theorem for `mo-486520`:
1. Kaletha's `kalethaCocycle π` is a 2-cocycle for any `Γ`-invariant `π`, and is a 2-coboundary
   iff `π` is a norm `normSum SA d u`.
2. For `d ≥ 2`, if there exists a `Γ`-invariant additive homomorphism `v : A → ℤ` with `v(π) = 1`,
   then `kalethaCocycle π` is not a 2-coboundary.
3. For any `Γ`-equivariant pairing `P : M × A → T` and `Γ`-invariant `π ∈ A`, `explicitTN P π`
   sends `ker(N_Γ)` additively into `Z¹(ℤ/dℤ, T)` and maps `(σ - 1)M` into `B¹(ℤ/dℤ, T)`.
4. Exact two-sided Tate–Nakayama isomorphism `Ĥ⁻¹(ℤ/dℤ, M) ≃ H¹(ℤ/dℤ, M)`: every 1-cocycle
   `c ∈ Z¹(ℤ/dℤ, M)` is uniquely of the form `a ↦ normSum SM a.1 m` with `normSum SM d m = 0`,
   and such a 1-cocycle is a 1-coboundary iff `m ∈ (σ - 1)M`. -/
theorem main :
    (∀ (d : ℕ), 0 < d →
      ∀ (A : Type) [AddCommGroup A] (SA : CyclicMod d A) (π : A),
        SA.act π = π →
        IsCocycle2 SA (kalethaCocycle π) ∧
        (IsCoboundary2 SA (kalethaCocycle π) ↔ ∃ u : A, normSum SA d u = π)) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ∀ (A : Type) [AddCommGroup A] (SA : CyclicMod d A) (π : A) (v : A → ℤ),
        (∀ x y : A, v (x + y) = v x + v y) →
        (∀ x : A, v (SA.act x) = v x) →
        v π = 1 →
        ¬ IsCoboundary2 SA (kalethaCocycle π)) ∧
    (∀ (d : ℕ), 0 < d →
      ∀ (M A T : Type) [AddCommGroup M] [AddCommGroup A] [AddCommGroup T]
        (SM : CyclicMod d M) (SA : CyclicMod d A) (ST : CyclicMod d T)
        (P : EquivPairing SM SA ST) (π : A),
        SA.act π = π →
        (∀ m : M, normSum SM d m = 0 → IsCocycle1 ST (explicitTN P π m)) ∧
        (∀ m₁ m₂ : M, ∀ a : Fin d,
          explicitTN P π (m₁ + m₂) a = explicitTN P π m₁ a + explicitTN P π m₂ a) ∧
        (∀ x : M, IsCoboundary1 ST (explicitTN P π (SM.act x - x)))) ∧
    (∀ (d : ℕ), 0 < d →
      ∀ (M : Type) [AddCommGroup M] (SM : CyclicMod d M),
        (∀ m : M, normSum SM d m = 0 → IsCocycle1 SM (fun a => normSum SM a.1 m)) ∧
        (∀ c : Fin d → M, IsCocycle1 SM c →
          ∃! m : M, normSum SM d m = 0 ∧ ∀ a : Fin d, c a = normSum SM a.1 m) ∧
        (∀ m : M, normSum SM d m = 0 →
          (IsCoboundary1 SM (fun a => normSum SM a.1 m) ↔ ∃ x : M, m = SM.act x - x))) := by
  sorry

end OMA.S_mo_486520
