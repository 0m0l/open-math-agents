import Mathlib

/-!
# Spectral Sequence Indexing for a Filtered Object in a Pretriangulated Category

Source: https://mathoverflow.net/q/135533 (comments [3] and [0] on the question)
Credit: @yhay81

The question asks about the differential indexing `d_r : E_r^{p,q} → E_r^{p+1,q+r}`
in homotopy spectral sequences. In comments [3] and [0], Marc Hoyois explains that
this indexing arises naturally from a filtered object `f_q : F_{q+1} → F_q` (`q ∈ ℤ`)
in a triangulated category equipped with a homological functor `H` (such as `[X, -]`):
setting `E_1^{p,q} = H(Σ^p cofib(f_q))`, the first differential is induced by the
composite `Σ^p cofib(f_q) → Σ^{p+1} F_{q+1} → Σ^{p+1} cofib(f_{q+1})`, and the
`r`-th derived page carries a differential `d_r : E_r^{p,q} → E_r^{p+1,q+r}`.

Conventions in Mathlib:
- `C` is a preadditive category with zero object, `ℤ`-shift, additive shift functors,
  and `Pretriangulated C`.
- `H : C ⥤ AddCommGrpCat` satisfies `H.IsHomological`.
- A filtered object with cofibers consists of `F : ℤ → C`, `f : ∀ q, F (q + 1) ⟶ F q`,
  `cofib : ℤ → C`, `g : ∀ q, F q ⟶ cofib q`, and `h : ∀ q, cofib q ⟶ (F (q + 1))⟦1⟧`
  such that each `Triangle.mk (f q) (g q) (h q)` is in `distTriang C`.
- Setting `D₁ p q := H.obj ((F q)⟦p⟧)` and `E₁ p q := H.obj ((cofib q)⟦p⟧)`, the
  derived exact couple pages are indexed by `m : ℕ` (representing page `r = m + 1`):
  `Z m p q = (k p q)⁻¹' (iPow m (p + 1) (q + 1)).range`,
  `B m p q = (iPow m p (q - m)).ker.map (j p q)`, and
  `E m p q = Z m p q ⧸ (B m p q).addSubgroupOf (Z m p q)`.
- `theorem main` proves that for every `m : ℕ` (so `r = m + 1 ≥ 1`) and all `p, q : ℤ`:
  1. `B m p q ≤ Z m p q`.
  2. At `m = 0` (`r = 1`), `Z 0 p q = ⊤` and `B 0 p q = ⊥`.
  3. There exists a differential `d : ∀ m p q, E m p q →+ E m (p + 1) (q + (m + 1))`
     satisfying the exact-couple rule (for `x ∈ Z m p q` and `y ∈ D₁ (p + 1) (q + (m + 1))`
     with `iPow m (p + 1) (q + 1) y = k p q x`, `d [x] = [j (p + 1) (q + (m + 1)) y]`),
     which at `m = 0` matches the composite `Σ^p cofib(f_q) → Σ^{p+1} F_{q+1} → Σ^{p+1} cofib(f_{q+1})`.
  4. `d_{p+1, q+(m+1)} (d_{p, q} u) = 0`.
  5. There is a surjective additive homomorphism `φ : (d m p q).ker →+ E (m + 1) p q`
     whose kernel consists precisely of the elements of `ker(d_{p,q})` lying in the
     image of `d_{p-1, q-(m+1)}` (transported along `(p-1)+1 = p` and `(q-(m+1))+(m+1) = q`),
     hence `H(E_r, d_r)^{p,q} ≃+ E_{r+1}^{p,q}`.

We do not formalize motivic homotopy theory, the Postnikov tower, or convergence of
the spectral sequence.
-/

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace OMA.S_mo_135533

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `p`-shifted connecting morphism `cofib q ⟦p⟧ ⟶ (F (q + 1))⟦p + 1⟧`. -/
noncomputable def kMor {F : ℤ → C} {cofib : ℤ → C}
    (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧) (p q : ℤ) :
    (cofib q)⟦p⟧ ⟶ (F (q + 1))⟦p + 1⟧ :=
  (h q)⟦p⟧' ≫ (shiftFunctorComm C 1 p).hom.app (F (q + 1)) ≫
    (shiftFunctorAdd' C p 1 (p + 1) rfl).inv.app (F (q + 1))

/-- The exact-couple map `i : H((F (q + 1))⟦p⟧) →+ H((F q)⟦p⟧)`. -/
noncomputable def iMap (H : C ⥤ AddCommGrpCat) {F : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q) (p q : ℤ) :
    H.obj ((F (q + 1))⟦p⟧) →+ H.obj ((F q)⟦p⟧) :=
  (H.map ((f q)⟦p⟧')).hom

/-- The exact-couple map `j : H((F q)⟦p⟧) →+ H((cofib q)⟦p⟧)`. -/
noncomputable def jMap (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (g : ∀ q : ℤ, F q ⟶ cofib q) (p q : ℤ) :
    H.obj ((F q)⟦p⟧) →+ H.obj ((cofib q)⟦p⟧) :=
  (H.map ((g q)⟦p⟧')).hom

/-- The exact-couple map `k : H((cofib q)⟦p⟧) →+ H((F (q + 1))⟦p + 1⟧)`. -/
noncomputable def kMap (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧) (p q : ℤ) :
    H.obj ((cofib q)⟦p⟧) →+ H.obj ((F (q + 1))⟦p + 1⟧) :=
  (H.map (kMor h p q)).hom

/-- The `m`-fold iterate of `iMap`, mapping `H((F (q + m))⟦p⟧) →+ H((F q)⟦p⟧)`. -/
noncomputable def iPow (H : C ⥤ AddCommGrpCat) {F : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q) (p : ℤ) :
    ∀ (m : ℕ) (q : ℤ), H.obj ((F (q + m))⟦p⟧) →+ H.obj ((F q)⟦p⟧)
  | 0, q => (H.map (eqToHom (by simp))).hom
  | m + 1, q =>
    (iPow H f p m q).comp
      ((iMap H f p (q + m)).comp (H.map (eqToHom (by congr 2; omega))).hom)

/-- The `r`-cycles subgroup `Z_r^{p,q}` (with `r = m + 1`). -/
noncomputable def ZSub (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q)
    (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧)
    (m : ℕ) (p q : ℤ) : AddSubgroup (H.obj ((cofib q)⟦p⟧)) :=
  (iPow H f (p + 1) m (q + 1)).range.comap (kMap H h p q)

/-- The `r`-boundaries subgroup `B_r^{p,q}` (with `r = m + 1`). -/
noncomputable def BSub (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q)
    (g : ∀ q : ℤ, F q ⟶ cofib q)
    (m : ℕ) (p q : ℤ) : AddSubgroup (H.obj ((cofib q)⟦p⟧)) :=
  ((iPow H f p m (q - m)).ker.map (H.map (eqToHom (by congr 2; omega))).hom).map (jMap H g p q)

/-- The `r`-th page `E_r^{p,q} = Z_r^{p,q} / B_r^{p,q}` (with `r = m + 1`). -/
abbrev EPage (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q)
    (g : ∀ q : ℤ, F q ⟶ cofib q)
    (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧)
    (m : ℕ) (p q : ℤ) : Type _ :=
  ZSub H f h m p q ⧸ (BSub H f g m p q).addSubgroupOf (ZSub H f h m p q)

/-- Transport an element of `EPage` across equalities of bidegrees. -/
noncomputable def castEPage (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
    (f : ∀ q : ℤ, F (q + 1) ⟶ F q)
    (g : ∀ q : ℤ, F q ⟶ cofib q)
    (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧)
    {m : ℕ} {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    EPage H f g h m p₁ q₁ ≃+ EPage H f g h m p₂ q₂ := by
  subst hp; subst hq; exact AddEquiv.refl _

theorem main : ∀ {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (H : C ⥤ AddCommGrpCat) [H.IsHomological] (F cofib : ℤ → C) (f : ∀ q : ℤ, F (q + 1) ⟶ F q) (g : ∀ q : ℤ, F q ⟶ cofib q) (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧), (∀ q : ℤ, Triangle.mk (f q) (g q) (h q) ∈ distTriang C) → (∀ (p q : ℤ), ZSub H f h 0 p q = ⊤ ∧ BSub H f g 0 p q = ⊥) ∧ (∀ (m : ℕ) (p q : ℤ), BSub H f g m p q ≤ ZSub H f h m p q) ∧ (∃ d : ∀ (m : ℕ) (p q : ℤ), EPage H f g h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)), (∀ (m : ℕ) (p q : ℤ) (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)), iPow H f (p + 1) m (q + 1) (H.map (eqToHom (by congr 2; omega)) y) = kMap H h p q x.1 → ∀ (hx' : jMap H g (p + 1) (q + (m + 1)) y ∈ ZSub H f h m (p + 1) (q + (m + 1))), d m p q (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨jMap H g (p + 1) (q + (m + 1)) y, hx'⟩) ∧ (∀ (p q : ℤ) (x : H.obj ((cofib q)⟦p⟧)) (hx : x ∈ ZSub H f h 0 p q) (hx' : (H.map (kMor h p q ≫ (g (q + 1))⟦p + 1⟧')) x ∈ ZSub H f h 0 (p + 1) (q + 1)), d 0 p q (QuotientAddGroup.mk ⟨x, hx⟩) = QuotientAddGroup.mk ⟨(H.map (kMor h p q ≫ (g (q + 1))⟦p + 1⟧')) x, hx'⟩) ∧ (∀ (m : ℕ) (p q : ℤ) (u : EPage H f g h m p q), d m (p + 1) (q + (m + 1)) (d m p q u) = 0) ∧ (∀ (m : ℕ) (p q : ℤ), ∃ φ : (d m p q).ker →+ EPage H f g h (m + 1) p q, Function.Surjective φ ∧ ∀ u : (d m p q).ker, φ u = 0 ↔ ∃ v : EPage H f g h m (p - 1) (q - (m + 1)), castEPage H f g h (by omega) (by omega) (d m (p - 1) (q - (m + 1)) v) = u.1)) := by sorry

end OMA.S_mo_135533
