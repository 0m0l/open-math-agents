import Mathlib.Data.Finsupp.Basic

/-!
# Finite generation of the Picard group over a finite field

Source: https://mathoverflow.net/questions/293777

MathOverflow 293777 asks whether the Picard group `Pic(X)` of a smooth projective
variety `X` over a finite field `k` (not assumed separably closed) is finitely
generated, and whether this is equivalent to `Pic⁰(X)` being finitely generated.

We formalize three core components of the affirmative answer:
1. For any short exact sequence `0 → Pic⁰ → Pic → NS → 0` of abelian groups with
   finitely generated Néron–Severi group `NS`, `Pic` is finitely generated if and
   only if `Pic⁰` is finitely generated.
2. Under Galois descent over a finite field `k` (without assuming `k` separably
   closed), if `Pic⁰` injects into a finite type (the `k`-rational points of the
   Picard variety) and `NS` injects into a finitely generated abelian group
   (`NS(X_{\bar k})`), then `Pic⁰` is finite and `Pic` is finitely generated.
3. For a curve / global function field over a finite field—modeled by a nonempty
   set of places `P` with positive degrees and finitely many places of bounded
   degree, together with a subgroup of degree-0 principal divisors satisfying a
   Riemann–Roch effective-representative bound—the set of effective divisors of
   any fixed degree `d` is finite, `Pic⁰` is finite, `Pic` is finitely generated,
   and `Pic` splits as `ℤ ⊕ Pic⁰`.
-/

namespace OMA.S_mo_293777
noncomputable section

/-- A type is finite if it admits a surjection from `Fin n` for some `n : ℕ`. -/
def IsFiniteType (α : Type) : Prop :=
  ∃ (n : ℕ) (e : Fin n → α), Function.Surjective e

/-- An abelian group is finitely generated if it is a quotient of `Fin n → ℤ`. -/
def IsFinitelyGenerated (G : Type) [AddCommGroup G] : Prop :=
  ∃ (n : ℕ) (f : (Fin n → ℤ) →+ G), Function.Surjective f

/-- Exactness of a short sequence `0 → A → B → C → 0` of abelian groups. -/
def IsShortExact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (p : B →+ C) : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ ∀ b : B, p b = 0 ↔ ∃ a : A, i a = b

/-- The degree homomorphism on the free abelian group of divisors `P →₀ ℤ`. -/
def divDegree {P : Type} (deg : P → ℕ) : (P →₀ ℤ) →+ ℤ where
  toFun D := D.sum (fun v n => n * (deg v : ℤ))
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

/-- A divisor is effective if all its multiplicities are non-negative. -/
def IsEffective {P : Type} (D : P →₀ ℤ) : Prop :=
  ∀ v : P, 0 ≤ D v

/-- The type of effective divisors of fixed degree `d`. -/
def EffDiv {P : Type} (deg : P → ℕ) (d : ℕ) : Type :=
  { D : P →₀ ℤ // IsEffective D ∧ divDegree deg D = (d : ℤ) }

/-- A subgroup of principal divisors, each of degree zero. -/
structure PrincipalSubgroup {P : Type} (deg : P → ℕ) where
  mem : (P →₀ ℤ) → Prop
  zero_mem : mem 0
  add_mem : ∀ {D₁ D₂}, mem D₁ → mem D₂ → mem (D₁ + D₂)
  neg_mem : ∀ {D}, mem D → mem (-D)
  deg_eq_zero : ∀ {D}, mem D → divDegree deg D = 0

/-- Linear equivalence of divisors modulo `Prin`. -/
def linEquivSetoid {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Setoid (P →₀ ℤ) where
  r D₁ D₂ := Prin.mem (D₁ - D₂)
  iseqv :=
    { refl := fun D => by
        rw [sub_self]
        exact Prin.zero_mem
      symm := fun {D₁ D₂} h => by
        rw [← neg_sub D₁ D₂]
        exact Prin.neg_mem h
      trans := fun {D₁ D₂ D₃} h₁₂ h₂₃ => by
        rw [← sub_add_sub_cancel D₁ D₂ D₃]
        exact Prin.add_mem h₁₂ h₂₃ }

/-- The Picard group `Div / Prin` of linear equivalence classes of divisors. -/
def PicardGroup {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) : Type :=
  Quotient (linEquivSetoid Prin)

instance instZeroPicardGroup {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Zero (PicardGroup Prin) :=
  ⟨Quotient.mk (linEquivSetoid Prin) 0⟩

instance instAddPicardGroup {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Add (PicardGroup Prin) :=
  ⟨Quotient.lift₂
    (fun D₁ D₂ => Quotient.mk (linEquivSetoid Prin) (D₁ + D₂))
    (fun D₁ D₂ E₁ E₂ h₁ h₂ => Quotient.sound <| by
      change Prin.mem ((D₁ + D₂) - (E₁ + E₂))
      rw [add_sub_add_comm]
      exact Prin.add_mem h₁ h₂)⟩

instance instNegPicardGroup {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Neg (PicardGroup Prin) :=
  ⟨Quotient.lift
    (fun D => Quotient.mk (linEquivSetoid Prin) (-D))
    (fun D₁ D₂ h => Quotient.sound <| by
      change Prin.mem (-D₁ - -D₂)
      rw [← neg_sub' D₁ D₂]
      exact Prin.neg_mem h)⟩

instance instAddCommGroupPicardGroup {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    AddCommGroup (PicardGroup Prin) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun D₁ D₂ D₃ =>
    congrArg (Quotient.mk (linEquivSetoid Prin)) (add_assoc D₁ D₂ D₃)
  zero_add a := Quotient.inductionOn a fun D =>
    congrArg (Quotient.mk (linEquivSetoid Prin)) (zero_add D)
  add_zero a := Quotient.inductionOn a fun D =>
    congrArg (Quotient.mk (linEquivSetoid Prin)) (add_zero D)
  add_comm a b := Quotient.inductionOn₂ a b fun D₁ D₂ =>
    congrArg (Quotient.mk (linEquivSetoid Prin)) (add_comm D₁ D₂)
  neg_add_cancel a := Quotient.inductionOn a fun D =>
    congrArg (Quotient.mk (linEquivSetoid Prin)) (neg_add_cancel D)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The degree homomorphism induced on the Picard group `Div / Prin`. -/
def picDegree {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    PicardGroup Prin →+ ℤ where
  toFun := Quotient.lift (divDegree deg) fun D₁ D₂ h => by
    have h0 : divDegree deg (D₁ - D₂) = 0 := Prin.deg_eq_zero h
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  map_zero' := map_zero (divDegree deg)
  map_add' a b := Quotient.inductionOn₂ a b fun D₁ D₂ => map_add (divDegree deg) D₁ D₂

/-- The degree-zero Picard group `Pic⁰ = ker(picDegree)`. -/
def PicardZero {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) : Type :=
  { x : PicardGroup Prin // picDegree Prin x = 0 }

instance instZeroPicardZero {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Zero (PicardZero Prin) :=
  ⟨⟨0, map_zero (picDegree Prin)⟩⟩

instance instAddPicardZero {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Add (PicardZero Prin) :=
  ⟨fun x y => ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩⟩

instance instNegPicardZero {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    Neg (PicardZero Prin) :=
  ⟨fun x => ⟨-x.1, by rw [map_neg, x.2, neg_zero]⟩⟩

instance instAddCommGroupPicardZero {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    AddCommGroup (PicardZero Prin) where
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_zero x := Subtype.ext (add_zero x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.1)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Riemann–Roch effective-representative bound of genus `g`: every divisor of degree
at least `g` is linearly equivalent to an effective divisor. -/
def HasRiemannRochBound {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) (g : ℕ) : Prop :=
  ∀ D : P →₀ ℤ, (g : ℤ) ≤ divDegree deg D → ∃ E : P →₀ ℤ, IsEffective E ∧ Prin.mem (D - E)

theorem main :
    (∀ {Pic0 Pic NS : Type} [AddCommGroup Pic0] [AddCommGroup Pic] [AddCommGroup NS]
        (i : Pic0 →+ Pic) (p : Pic →+ NS),
      IsShortExact i p → IsFinitelyGenerated NS →
        (IsFinitelyGenerated Pic ↔ IsFinitelyGenerated Pic0)) ∧
    (∀ {Pic0 Pic NS A_k NS_bar : Type}
        [AddCommGroup Pic0] [AddCommGroup Pic] [AddCommGroup NS] [AddCommGroup NS_bar]
        (i : Pic0 →+ Pic) (p : Pic →+ NS) (j₀ : Pic0 → A_k) (j₁ : NS →+ NS_bar),
      IsShortExact i p →
      Function.Injective j₀ → IsFiniteType A_k →
      Function.Injective j₁ → IsFinitelyGenerated NS_bar →
        IsFiniteType Pic0 ∧ IsFinitelyGenerated Pic) ∧
    (∀ {P : Type} (deg : P → ℕ) (Prin : PrincipalSubgroup deg),
      (∀ v : P, 0 < deg v) →
      (∀ d : ℕ, ∃ S : Finset P, ∀ v : P, deg v ≤ d → v ∈ S) →
        (∀ d : ℕ, IsFiniteType (EffDiv deg d)) ∧
        (∀ (v₀ : P) (g : ℕ), HasRiemannRochBound Prin g →
          IsFiniteType (PicardZero Prin) ∧
          IsFinitelyGenerated (PicardGroup Prin) ∧
          ∃ e : PicardGroup Prin, ∀ x : PicardGroup Prin,
            ∃ (k : ℤ) (t : PicardZero Prin),
              x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t)) := by
  sorry

end
end OMA.S_mo_293777
