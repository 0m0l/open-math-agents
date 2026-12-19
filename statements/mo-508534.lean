import Mathlib

/-!
# Associativity of the Baer sum of extensions of modules
Source: https://mathoverflow.net/questions/508534
The asker wants to prove that the Baer sum on extensions `0 -> M' -> M -> M'' -> 0` of
`R`-modules is associative (Berrick-Keating, Exercise 2.1.7).  We define the Baer sum
concretely as the pullback of `M1 x M2` along the diagonal of `M''` modulo the antidiagonal image
of `M'` (this is `Sigma_* Delta^* (E1 + E2)`), and prove: for short exact sequences
`E1, E2, E3`, the sums `(E1 + E2) + E3` and `E1 + (E2 + E3)` are equivalent extensions, i.e.
there is a linear isomorphism of the middle modules commuting with the maps from `M'` and to `M''`.
-/

namespace OMA.S_mo_508534

/-- A sequence `A -> M -> C` of modules with composite zero. -/
structure Pre (R A C M : Type) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup C]
    [Module R C] [AddCommGroup M] [Module R M] where
  α : A →ₗ[R] M
  β : M →ₗ[R] C
  comp : β ∘ₗ α = 0

/-- `E` is a short exact sequence `0 -> A -> M -> C -> 0`. -/
def IsSES {R A C M : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup C]
    [Module R C] [AddCommGroup M] [Module R M] (E : Pre R A C M) : Prop :=
  Function.Injective E.α ∧ Function.Surjective E.β ∧ LinearMap.range E.α = LinearMap.ker E.β

variable {R A C M1 M2 : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup C]
  [Module R C] [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]

/-- The pullback `{(x, y) | β₁ x = β₂ y}`. -/
def pb (E : Pre R A C M1) (F : Pre R A C M2) : Submodule R (M1 × M2) :=
  LinearMap.ker (E.β ∘ₗ LinearMap.fst R M1 M2 - F.β ∘ₗ LinearMap.snd R M1 M2)

/-- The relations `(α₁ a, -α₂ a)` inside the pullback. -/
def rel (E : Pre R A C M1) (F : Pre R A C M2) : Submodule R (pb E F) :=
  (LinearMap.range (E.α.prod (-F.α))).comap (pb E F).subtype

/-- Middle module of the Baer sum. -/
abbrev BaerX (E : Pre R A C M1) (F : Pre R A C M2) : Type := pb E F ⧸ rel E F

/-- The Baer sum `Sigma_* Delta^* (E ⊕ F)` of two extensions. -/
def baer (E : Pre R A C M1) (F : Pre R A C M2) : Pre R A C (BaerX E F) where
  α := (rel E F).mkQ ∘ₗ LinearMap.codRestrict (pb E F) (E.α.prod 0) (fun a => by
    have h : E.β (E.α a) = 0 := LinearMap.congr_fun E.comp a
    simp [pb, LinearMap.mem_ker, h])
  β := (rel E F).liftQ (E.β ∘ₗ LinearMap.fst R M1 M2 ∘ₗ (pb E F).subtype) (by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    have h1 : x.1.1 = E.α a := by
      have := congrArg Prod.fst ha
      simpa using this.symm
    have h : E.β (E.α a) = 0 := LinearMap.congr_fun E.comp a
    simp [h1, h])
  comp := by
    ext a
    exact LinearMap.congr_fun E.comp a

theorem main : ∀ (R A C M1 M2 M3 : Type) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C] [AddCommGroup M1] [Module R M1] [AddCommGroup M2]
    [Module R M2] [AddCommGroup M3] [Module R M3]
    (E1 : Pre R A C M1) (E2 : Pre R A C M2) (E3 : Pre R A C M3),
    IsSES E1 → IsSES E2 → IsSES E3 →
    ∃ χ : BaerX (baer E1 E2) E3 ≃ₗ[R] BaerX E1 (baer E2 E3),
      (∀ a, χ ((baer (baer E1 E2) E3).α a) = (baer E1 (baer E2 E3)).α a) ∧
      (∀ x, (baer E1 (baer E2 E3)).β (χ x) = (baer (baer E1 E2) E3).β x) := by
  sorry

end OMA.S_mo_508534
