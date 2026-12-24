import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Picard group of symmetric product of curve

Source: https://mathoverflow.net/questions/308897
-/

namespace OMA.S_mo_308897

/-- The `S₂`-action on `Pic(C) × Pic(C) × End(Jac(C))` induced by swapping the two factors
of `C × C`: the transposition swaps the two `Pic(C)` factors and applies the Rosati
involution `star` on `End(Jac(C))`. -/
def s2Act {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (σ : Equiv.Perm (Fin 2)) (x : P × P × E) : P × P × E :=
  if σ 0 = 0 then x else (x.2.1, x.1, star x.2.2)

/-- The additive subgroup `(P × P × E)^{S₂}` of `S₂`-invariant classes in
`Pic(C × C) ≅ Pic(C) × Pic(C) × End(Jac(C))`. -/
def s2Invariants (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    AddSubgroup (P × P × E) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin 2), s2Act σ x = x}
  zero_mem' := by
    intro σ
    dsimp [s2Act]
    split_ifs <;> simp
  add_mem' := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ ha hb σ
    have h1 := ha σ
    have h2 := hb σ
    dsimp [s2Act] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with h
    · rfl
    · simp only [Prod.mk.injEq] at h1 h2 ⊢
      exact ⟨by rw [h1.1, h2.1], by rw [h1.2.1, h2.2.1], by rw [star_add, h1.2.2, h2.2.2]⟩
  neg_mem' := by
    rintro ⟨a₁, a₂, a₃⟩ ha σ
    have h1 := ha σ
    dsimp [s2Act] at h1 ⊢
    split_ifs at h1 ⊢ with h
    · rfl
    · simp only [Prod.mk.injEq] at h1 ⊢
      exact ⟨congrArg Neg.neg h1.1, congrArg Neg.neg h1.2.1,
        by rw [star_neg, h1.2.2]⟩

/-- The pullback homomorphism `π* : Pic(C) × End^{sym}(Jac(C)) →+ Pic(C) × Pic(C) × End(Jac(C))`
sending `(L, ψ) ↦ (L, L, ψ)`. -/
def picPullback (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    (P × selfAdjoint E) →+ (P × P × E) where
  toFun y := (y.1, y.1, y.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The norm / pushforward homomorphism `π_* : Pic(C) × Pic(C) × End(Jac(C)) →+ Pic(C) × End^{sym}(Jac(C))`
sending `(L₁, L₂, φ) ↦ (L₁ + L₂, φ + φ†)`. -/
def picNorm (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    (P × P × E) →+ (P × selfAdjoint E) where
  toFun x :=
    (x.1 + x.2.1,
      ⟨x.2.2 + star x.2.2, by
        show star (x.2.2 + star x.2.2) = x.2.2 + star x.2.2
        rw [star_add, star_star, add_comm]⟩)
  map_zero' := by
    apply Prod.ext
    · exact add_zero 0
    · apply Subtype.ext
      simp
  map_add' a b := by
    apply Prod.ext
    · exact add_add_add_comm a.1 b.1 a.2.1 b.2.1
    · apply Subtype.ext
      change (a.2.2 + b.2.2) + star (a.2.2 + b.2.2) =
        (a.2.2 + star a.2.2) + (b.2.2 + star b.2.2)
      rw [star_add, add_add_add_comm]

/-- Computation of the `S₂`-invariants of `Pic(C × C) ≅ Pic(C) × Pic(C) × End(Jac(C))`
and the Picard group of the second symmetric product `Sym²(C)`:
1. `s2Act` defines an `S₂`-action by additive automorphisms on `P × P × E`, and its
   invariant subgroup `(P × P × E)^{S₂}` is isomorphic to `P × selfAdjoint E`
   (i.e. `Pic(C) × End^{sym}(Jac(C))`).
2. `picPullback` is injective with range `s2Invariants P E`, and satisfies the projection
   identities `π_* ∘ π* = 2` and `π* ∘ π_* = 1 + τ*`.
3. Over any field `k` with `char k ≠ 2`, `Hom(S₂, kˣ)` has two distinct characters
   (trivial and sign), and for every diagonal sign `ε ∈ kˣ` with `ε² = 1`, there is a
   unique character `χ : S₂ →* kˣ` with `χ(swap 0 1) * ε = 1` (so every `S₂`-invariant
   line bundle admits a unique `S₂`-linearization trivial on the diagonal `Δ`, giving
   `Pic(Sym² C) ≅ Pic(C × C)^{S₂}` by Kempf descent).
4. Whenever `2` is invertible in `E` (e.g. `End⁰(Jac(C))`), every endomorphism decomposes
   uniquely as the sum of a Rosati-symmetric (`selfAdjoint E`) and a Rosati-skew-symmetric
   (`skewAdjoint E`) endomorphism. -/
theorem main :
    (∀ (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E],
      (∀ σ τ x, s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x)) ∧
      (∀ x, s2Act (P := P) (E := E) 1 x = x) ∧
      (∀ σ x y, s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y) ∧
      Nonempty (s2Invariants P E ≃+ P × selfAdjoint E)) ∧
    (∀ (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E],
      Function.Injective (picPullback P E) ∧
      Set.range (picPullback P E) = (s2Invariants P E : Set (P × P × E)) ∧
      (∀ y : P × selfAdjoint E, picNorm P E (picPullback P E y) = y + y) ∧
      (∀ x : P × P × E, picPullback P E (picNorm P E x) = x + s2Act (Equiv.swap 0 1) x)) ∧
    (∀ (k : Type 0) [Field k], (2 : k) ≠ 0 →
      (∃ χ₁ χ₂ : Equiv.Perm (Fin 2) →* kˣ, χ₁ ≠ χ₂) ∧
      ∀ ε : kˣ, ε * ε = 1 →
        ∃! χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * ε = 1) ∧
    (∀ (E : Type 0) [Ring E] [StarRing E] [Invertible (2 : E)] (φ : E),
      ∃! p : selfAdjoint E × skewAdjoint E, (p.1 : E) + (p.2 : E) = φ) := by
  sorry

end OMA.S_mo_308897
