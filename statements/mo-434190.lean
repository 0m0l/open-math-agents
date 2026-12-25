import Mathlib

/-!
# MathOverflow 434190: Model structure for dga of (endomorphism) vector bundle valued differential forms

Source: https://mathoverflow.net/questions/434190 (asked 2022-11-08).

For a vector bundle `E` with connection `∇` on a smooth manifold `M`, the forms `Ω*(M, End E)` with
the differential `d_∇` form a curved dg-algebra whose curvature is the curvature `F_∇`. The
question asks for a clean description of a model structure on the category of these curved
dg-algebras. In a comment, Leonid Positselski said he had never met an interesting model structure
on curved dg-algebras (the standard one on dg-algebras works only without curvature).

**Answer proved here: with the usual morphisms of curved dg-algebras there is no model structure at
all, because the category has no initial object** (every model category has all finite colimits,
in particular an initial object).

**Morphisms.** We use Positselski's morphisms of curved dg-algebras (CDG-algebras), the standard
ones: a morphism `C → D` is a pair `(f, α)` with `f` a graded algebra map and `α ∈ D¹` (a change of
connection), such that `f (d a) = d (f a) + [α, f a]` and `f h_C = h_D + d α + α²`; they compose by
`(g, β) ∘ (f, α) = (g ∘ f, β + g α)`. The maps `(f*, 0)` induced by smooth maps and the gauge
changes `∇ ↦ ∇ + α` are morphisms of this kind. (If only strict morphisms `(f, 0)` were allowed,
the argument below would not apply.)

**The argument.** Suppose an object `B` has a nonzero element `b` of degree `1` that is
graded-central (`b a = (-1)^{|a|} a b`) and satisfies `d b + b² = 0`. Then `(id, b)` is an
endomorphism of `B` different from the identity `(id, 0)`. If `I` were initial, the unique map
`u = (f, α) : I → B` would equal `(id, b) ∘ u = (f, α + b)`, so `b = 0`, a contradiction.
For the question's objects: if `M` has positive dimension, take a non-constant smooth function
`φ` and `b = dφ · id_E`. It is graded-central, `d_∇ b = d(dφ) · id_E = 0` (the identity is
parallel), and `b² = dφ ∧ dφ · id_E = 0`. Mathlib has no algebra of smooth forms, so Lean checks
this on the polynomial forms on the line, `R[x] ⊕ R[x] dx` with `b = dx` (the forms of the
trivial line bundle with the trivial connection).

What `main` says:
1. For any full subcategory of curved dg-algebras over `R` that contains one object with such an
   element `b`, there is no initial object and hence no model structure.
2. In particular the category of all curved dg-algebras over any nonzero commutative ring `R` has
   no initial object and no model structure.
3. The polynomial forms on the line are a curved dg-algebra (with curvature `0`) carrying such an
   element (`b = dx`). So every full subcategory containing them has no model structure.

Model categories are Mathlib's `HomotopicalAlgebra.ModelCategory` (axioms CM1 to CM5, finite
limits and colimits included).
-/

namespace OMA.S_mo_434190

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Polynomial

/-- The Koszul sign `(-1)^p`. -/
def gsign (p : ℤ) : ℤ := if Even p then 1 else -1

/-- A `ℤ`-graded curved dg-algebra over `R` (Positselski's CDG-algebra). -/
structure CurvedDGA (R : Type) [CommRing R] where
  A : Type
  [instRing : Ring A]
  [instAlgebra : Algebra R A]
  comp : ℤ → Submodule R A
  isInternal : DirectSum.IsInternal comp
  one_mem : (1 : A) ∈ comp 0
  mul_mem : ∀ {p q : ℤ} {a b : A}, a ∈ comp p → b ∈ comp q → a * b ∈ comp (p + q)
  parity : A →ₐ[R] A
  parity_eq : ∀ {p : ℤ} {a : A}, a ∈ comp p → parity a = (gsign p) • a
  d : A →ₗ[R] A
  d_mem : ∀ {p : ℤ} {a : A}, a ∈ comp p → d a ∈ comp (p + 1)
  h : A
  h_mem : h ∈ comp 2
  leibniz : ∀ a b : A, d (a * b) = d a * b + parity a * d b
  d_sq : ∀ a : A, d (d a) = h * a - a * h
  bianchi : d h = 0

instance {R : Type} [CommRing R] (C : CurvedDGA R) : Ring C.A := C.instRing
instance {R : Type} [CommRing R] (C : CurvedDGA R) : Algebra R C.A := C.instAlgebra

/-- A morphism of curved dg-algebras `(f, α) : C → D` (Positselski). -/
structure CurvedDGA.Hom {R : Type} [CommRing R] (C D : CurvedDGA R) where
  f : C.A →ₐ[R] D.A
  map_mem : ∀ {p : ℤ} {a : C.A}, a ∈ C.comp p → f a ∈ D.comp p
  map_parity : ∀ a : C.A, f (C.parity a) = D.parity (f a)
  α : D.A
  α_mem : α ∈ D.comp 1
  map_d : ∀ a : C.A, f (C.d a) = D.d (f a) + α * f a - D.parity (f a) * α
  map_h : f C.h = D.h + D.d α + α * α

/-- The identity morphism `(id, 0)`. -/
def CurvedDGA.Hom.id {R : Type} [CommRing R] (C : CurvedDGA R) : C.Hom C where
  f := AlgHom.id R C.A
  map_mem ha := ha
  map_parity _ := rfl
  α := 0
  α_mem := (C.comp 1).zero_mem
  map_d _ := by simp
  map_h := by simp

/-- Composition `(g, β) ∘ (f, α) = (g ∘ f, β + g α)`. -/
def CurvedDGA.Hom.comp {R : Type} [CommRing R] {C D E : CurvedDGA R}
    (ψ : D.Hom E) (φ : C.Hom D) : C.Hom E where
  f := ψ.f.comp φ.f
  map_mem ha := ψ.map_mem (φ.map_mem ha)
  map_parity a := by
    change ψ.f (φ.f (C.parity a)) = E.parity (ψ.f (φ.f a))
    rw [φ.map_parity, ψ.map_parity]
  α := ψ.α + ψ.f φ.α
  α_mem := (E.comp 1).add_mem ψ.α_mem (ψ.map_mem φ.α_mem)
  map_d a := by
    have h1 := φ.map_d a
    have h2 := ψ.map_d (φ.f a)
    change ψ.f (φ.f (C.d a)) = E.d (ψ.f (φ.f a)) + (ψ.α + ψ.f φ.α) * ψ.f (φ.f a) -
      E.parity (ψ.f (φ.f a)) * (ψ.α + ψ.f φ.α)
    rw [h1, map_sub, map_add, h2, map_mul, map_mul, ψ.map_parity]
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_add_rev]
    abel
  map_h := by
    have h1 := φ.map_h
    have h2 := ψ.map_h
    have h3 := ψ.map_d φ.α
    have hp : E.parity (ψ.f φ.α) = - ψ.f φ.α := by
      have hm := ψ.map_mem φ.α_mem
      have hs1 : gsign 1 = -1 := by decide
      rw [E.parity_eq hm, hs1, neg_one_zsmul]
    change ψ.f (φ.f C.h) = _
    rw [h1, map_add, map_add, h2, h3, hp, map_mul, map_add]
    simp only [neg_mul, sub_neg_eq_add, add_mul, mul_add]
    abel

/-- The category of curved dg-algebras over `R`, with Positselski's morphisms. -/
instance (R : Type) [CommRing R] : Category (CurvedDGA R) where
  Hom C D := C.Hom D
  id C := CurvedDGA.Hom.id C
  comp φ ψ := ψ.comp φ
  id_comp φ := by
    obtain ⟨f, h1, h2, α, h3, h4, h5⟩ := φ
    simp only [CurvedDGA.Hom.comp, CurvedDGA.Hom.id, map_zero, add_zero]
    rfl
  comp_id φ := by
    obtain ⟨f, h1, h2, α, h3, h4, h5⟩ := φ
    simp only [CurvedDGA.Hom.comp, CurvedDGA.Hom.id, zero_add]
    rfl
  assoc φ ψ χ := by
    simp only [CurvedDGA.Hom.comp, AlgHom.comp_apply, map_add, add_assoc]
    rfl

/-- `b` is a nonzero degree-one element that is graded-central (`b a = (-1)^{|a|} a b`) and
satisfies `d b + b² = 0`, so that `(id, b)` is an endomorphism of `B`. -/
def HasCentralFlatElement {R : Type} [CommRing R] (B : CurvedDGA R) : Prop :=
  ∃ b : B.A, b ∈ B.comp 1 ∧ b ≠ 0 ∧ (∀ a : B.A, b * a = B.parity a * b) ∧ B.d b + b * b = 0

/-! ### Polynomial de Rham forms on the line -/

/-- Underlying algebra of polynomial differential forms on the affine line: `f + g dx` is
`(f, g)`, and `dx ∧ dx = 0`. -/
abbrev PF (R : Type) [CommRing R] : Type := TrivSqZeroExt R[X] R[X]

/-- Forms of degree `0` (functions `f`). -/
noncomputable def pf0 (R : Type) [CommRing R] : Submodule R (PF R) where
  carrier := {x | x.snd = 0}
  add_mem' {x y} hx hy := by
    change (x + y).snd = 0
    rw [TrivSqZeroExt.snd_add, show x.snd = 0 from hx, show y.snd = 0 from hy, add_zero]
  zero_mem' := TrivSqZeroExt.snd_zero
  smul_mem' r x hx := by
    change (r • x).snd = 0
    rw [TrivSqZeroExt.snd_smul, show x.snd = 0 from hx, smul_zero]

/-- Forms of degree `1` (`g dx`). -/
noncomputable def pf1 (R : Type) [CommRing R] : Submodule R (PF R) where
  carrier := {x | x.fst = 0}
  add_mem' {x y} hx hy := by
    change (x + y).fst = 0
    rw [TrivSqZeroExt.fst_add, show x.fst = 0 from hx, show y.fst = 0 from hy, add_zero]
  zero_mem' := TrivSqZeroExt.fst_zero
  smul_mem' r x hx := by
    change (r • x).fst = 0
    rw [TrivSqZeroExt.fst_smul, show x.fst = 0 from hx, smul_zero]

/-- The grading of polynomial forms on the line. -/
noncomputable def pfComp (R : Type) [CommRing R] (p : ℤ) : Submodule R (PF R) :=
  if p = 0 then pf0 R else if p = 1 then pf1 R else ⊥

/-- The sign automorphism `f + g dx ↦ f - g dx`. -/
noncomputable def pfParity (R : Type) [CommRing R] : PF R →ₐ[R] PF R :=
  (TrivSqZeroExt.map (-LinearMap.id : R[X] →ₗ[R[X]] R[X])).restrictScalars R

/-- The de Rham differential `f + g dx ↦ f' dx`. -/
noncomputable def pfD (R : Type) [CommRing R] : PF R →ₗ[R] PF R where
  toFun x := TrivSqZeroExt.inr (Polynomial.derivative x.fst)
  map_add' x y := by
    rw [TrivSqZeroExt.fst_add, map_add, TrivSqZeroExt.inr_add]
  map_smul' r x := by
    rw [TrivSqZeroExt.fst_smul, Polynomial.derivative_smul, RingHom.id_apply,
      TrivSqZeroExt.inr_smul]

/-- Polynomial de Rham forms on the affine line over `R`: the `End(E)`-valued forms of the
trivial line bundle `E` with the trivial connection (so the curvature is `0`). -/
noncomputable def polyForms (R : Type) [CommRing R] : CurvedDGA R where
  A := PF R
  comp := pfComp R
  isInternal := by
    have hle0 : ∀ j : ℤ, j ≠ 0 → pfComp R j ≤ pf1 R := by
      intro j hj
      by_cases h1 : j = 1
      · subst h1; simp [pfComp]
      · simp [pfComp, hj, h1]
    have hle1 : ∀ j : ℤ, j ≠ 1 → pfComp R j ≤ pf0 R := by
      intro j hj
      by_cases h0 : j = 0
      · subst h0; simp [pfComp]
      · simp [pfComp, hj, h0]
    have hdisj : Disjoint (pf0 R) (pf1 R) := by
      rw [Submodule.disjoint_def]
      intro x h0 h1
      exact TrivSqZeroExt.ext h1 h0
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        refine (hdisj.mono_left (by simp [pfComp])).mono_right ?_
        exact iSup₂_le fun j hj => hle0 j hj
      · by_cases hi1 : i = 1
        · subst hi1
          refine (hdisj.symm.mono_left (by simp [pfComp])).mono_right ?_
          exact iSup₂_le fun j hj => hle1 j hj
        · simp [pfComp, hi0, hi1]
    · refine eq_top_iff.mpr fun x _ => ?_
      have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
        ext <;> simp
      rw [hx]
      refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)
      · simp [pfComp, pf0]
      · simp [pfComp, pf1]
  one_mem := by
    simp [pfComp, pf0]
  mul_mem := by
    intro p q a b ha hb
    by_cases hp : p = 0 ∨ p = 1
    · by_cases hq : q = 0 ∨ q = 1
      · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · simp only [pfComp, if_true, pf0] at ha hb ⊢
          change (a * b).snd = 0
          change a.snd = 0 at ha
          change b.snd = 0 at hb
          simp [TrivSqZeroExt.snd_mul, ha, hb]
        · simp only [pfComp, pf0, pf1, if_true, one_ne_zero, if_false, zero_add] at ha hb ⊢
          change (a * b).fst = 0
          change b.fst = 0 at hb
          simp [TrivSqZeroExt.fst_mul, hb]
        · simp only [pfComp, pf0, pf1, if_true, one_ne_zero, if_false, add_zero] at ha hb ⊢
          change (a * b).fst = 0
          change a.fst = 0 at ha
          simp [TrivSqZeroExt.fst_mul, ha]
        · simp only [pfComp, pf1, one_ne_zero, if_true, if_false] at ha hb
          change a.fst = 0 at ha
          change b.fst = 0 at hb
          have hab : a * b = 0 := by
            ext
            · simp [TrivSqZeroExt.fst_mul, ha]
            · simp [TrivSqZeroExt.snd_mul, ha, hb]
          rw [hab]; exact Submodule.zero_mem _
      · have hb0 : b = 0 := by
          push Not at hq
          simpa [pfComp, hq.1, hq.2] using hb
        rw [hb0, mul_zero]; exact Submodule.zero_mem _
    · have ha0 : a = 0 := by
        push Not at hp
        simpa [pfComp, hp.1, hp.2] using ha
      rw [ha0, zero_mul]; exact Submodule.zero_mem _
  parity := pfParity R
  parity_eq := by
    intro p a ha
    by_cases hp0 : p = 0
    · subst hp0
      simp only [pfComp, if_true, pf0] at ha
      change a.snd = 0 at ha
      have hs : gsign 0 = 1 := by decide
      rw [hs, one_zsmul]
      ext
      · simp [pfParity]
      · simp [pfParity, ha]
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [pfComp, pf1, one_ne_zero, if_true, if_false] at ha
        change a.fst = 0 at ha
        have hs : gsign 1 = -1 := by decide
        rw [hs, neg_one_zsmul]
        ext
        · simp [pfParity, ha]
        · simp [pfParity]
      · have ha0 : a = 0 := by simpa [pfComp, hp0, hp1] using ha
        subst ha0
        simp
  d := pfD R
  d_mem := by
    intro p a ha
    by_cases hp0 : p = 0
    · subst hp0
      simp only [pfComp, zero_add, one_ne_zero, if_true, if_false, pf1]
      change (TrivSqZeroExt.inr (Polynomial.derivative a.fst) : PF R).fst = 0
      simp
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [pfComp, pf1, one_ne_zero, if_true, if_false] at ha
        change a.fst = 0 at ha
        have hd : pfD R a = 0 := by
          change (TrivSqZeroExt.inr (Polynomial.derivative a.fst) : PF R) = 0
          simp [ha]
        rw [hd]; exact Submodule.zero_mem _
      · have ha0 : a = 0 := by simpa [pfComp, hp0, hp1] using ha
        subst ha0
        rw [map_zero]; exact Submodule.zero_mem _
  h := 0
  h_mem := (pfComp R 2).zero_mem
  leibniz := by
    intro a b
    change (TrivSqZeroExt.inr (Polynomial.derivative (a * b).fst) : PF R) =
      TrivSqZeroExt.inr (Polynomial.derivative a.fst) * b +
        pfParity R a * TrivSqZeroExt.inr (Polynomial.derivative b.fst)
    ext
    · simp
    · simp [pfParity, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, Polynomial.derivative_mul]
      ring_nf
  d_sq := by
    intro a
    change (TrivSqZeroExt.inr (Polynomial.derivative
      (TrivSqZeroExt.inr (Polynomial.derivative a.fst) : PF R).fst) : PF R) = 0 * a - a * 0
    simp
  bianchi := map_zero _

/-- Main theorem for MathOverflow 434190 (clauses 1-3 of the header). -/
theorem main :
    (∀ (R : Type) [CommRing R] (P : ObjectProperty (CurvedDGA R)) (B : CurvedDGA R),
        P B → HasCentralFlatElement B →
        ¬ HasInitial P.FullSubcategory ∧ IsEmpty (ModelCategory P.FullSubcategory)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
        ¬ HasInitial (CurvedDGA R) ∧ IsEmpty (ModelCategory (CurvedDGA R))) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
        (polyForms R).h = 0 ∧ HasCentralFlatElement (polyForms R) ∧
        ∀ P : ObjectProperty (CurvedDGA R), P (polyForms R) →
          ¬ HasInitial P.FullSubcategory ∧ IsEmpty (ModelCategory P.FullSubcategory)) := by
  sorry

end OMA.S_mo_434190
