import Mathlib

/-!
# Kodaira vanishing for Du Bois singularities

Source: https://mathoverflow.net/questions/159800
Credit: @qadmium
Conventions: complex projective varieties, with no normality hypothesis. On affine charts use Schwede, arXiv:0903.4125, Theorem 4.6: for the reduced inverse image E the map on global functions is an isomorphism and the higher cohomology of O_E vanishes. The finite affine covers compute sheaf cohomology by Stacks, Lemma 30.2.6. For a fixed ample A use ampleness of A ⊗ L^m for every m ≥ 0 and a nonzero section of L^m ⊗ A⁻¹ for some m > 0.
-/

namespace OMA.S_mo_159800

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

abbrev Ground := Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} {r : ℕ}

def Cover (U : Fin r → X.Opens) : Prop :=
  (∀ i, IsAffineOpen (U i)) ∧ ∀ x : X, ∃ i, x ∈ U i

abbrev Glue (U : Fin r → X.Opens) := ∀ i j, (Γ(X, U i ⊓ U j))ˣ

def res {V W : X.Opens} (h : V ≤ W) (a : Γ(X, W)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op a

def tr {U : Fin r → X.Opens} (g : Glue U) {V : X.Opens}
    (i j : Fin r) (hi : V ≤ U i) (hj : V ≤ U j) : Γ(X, V) :=
  res (le_inf hi hj) (g i j).val

def Line {U : Fin r → X.Opens} (g : Glue U) : Prop :=
  ∀ (i j k : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
    tr g i j hi hj * tr g j k hj hk = tr g i k hi hk

abbrev Family (U : Fin r → X.Opens) := ∀ i, Γ(X, U i)

def Compatible {U : Fin r → X.Opens} (g : Glue U) (s : Family U) : Prop :=
  ∀ (i j : Fin r) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
    res hi (s i) = tr g i j hi hj * res hj (s j)

def Ample {U : Fin r → X.Opens} (g : Glue U) : Prop :=
  ∀ x : X, ∃ (m : ℕ) (s : Family U) (V : X.Opens),
    0 < m ∧ Compatible (fun i j => g i j ^ m) s ∧ x ∈ V ∧ IsAffineOpen V ∧
    ∀ y : X, y ∈ V ↔ ∃ (i : Fin r) (h : y ∈ U i), IsUnit (X.presheaf.germ (U i) y h (s i))

def BigNef {U : Fin r → X.Opens} (L A : Glue U) : Prop :=
  (∀ m : ℕ, Ample (U := U) (fun i j => A i j * L i j ^ m)) ∧
    ∃ (m : ℕ) (s : Family U), 0 < m ∧
      Compatible (fun i j => L i j ^ m * (A i j)⁻¹) s ∧ ∃ i, s i ≠ 0

def overlap (U : Fin r → X.Opens) {n : ℕ} (a : Fin n → Fin r) : X.Opens :=
  ⨅ j, U (a j)

abbrev Cochain (U : Fin r → X.Opens) (k : ℕ) :=
  ∀ a : Fin (k + 1) → Fin r, Γ(X, overlap U a)

def cob {U : Fin r → X.Opens} (g : Glue U) (k : ℕ)
    (s : Cochain U k) : Cochain U (k + 1) :=
  fun a => ∑ j : Fin (k + 2),
    let b := a ∘ j.succAbove
    let h : overlap U a ≤ overlap U b :=
      le_iInf fun t => iInf_le (fun i => U (a i)) (j.succAbove t)
    let e := tr g (a 0) (b 0) (iInf_le _ 0) (h.trans (iInf_le _ 0))
    (-1 : Γ(X, overlap U a)) ^ j.val * e * res h (s b)

def Vanishes {U : Fin r → X.Opens} (g : Glue U) : ℕ → Prop
  | 0 => ∀ s : Family U, Compatible g s → ∀ i, s i = 0
  | k + 1 => ∀ s : Cochain U (k + 1), cob g (k + 1) s = 0 →
      ∃ t : Cochain U k, cob g k t = s

def CohenMacaulay (X : Scheme.{0}) : Prop :=
  ∀ x : X, ∃ l : List (X.presheaf.stalk x),
    RingTheory.Sequence.IsRegular (X.presheaf.stalk x) l ∧
    (l.length : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x)

def NormalCrossingIdeal {T : Scheme.{0}} (I : T.IdealSheafData) : Prop :=
  ∀ t : T, ∃ (W : T.affineOpens) (h : t ∈ W.1) (n : ℕ)
    (v : Fin n → Γ(T, W.1)) (e : Fin n → ℕ),
    (n : WithBot ℕ∞) = ringKrullDim (T.presheaf.stalk t) ∧
    Ideal.span (Set.range (fun j => T.presheaf.germ W.1 t h (v j))) =
      IsLocalRing.maximalIdeal (T.presheaf.stalk t) ∧
    I.ideal W = Ideal.span {∏ j, v j ^ e j}

def AcyclicStructure (E : Scheme.{0}) : Prop :=
  ∃ (n : ℕ) (V : Fin n → E.Opens), Cover V ∧
    ∀ i : ℕ, Vanishes (U := V) (fun _ _ => 1) (i + 1)

def DuBoisChart {Z : Scheme.{0}} (p : Z ⟶ Ground) : Prop :=
  ∃ (Y T : Scheme.{0}) (q : Y ⟶ Ground) (j : Z ⟶ Y) (π : T ⟶ Y),
    AlgebraicGeometry.IsIntegral Y ∧ IsSeparated q ∧ Smooth q ∧ QuasiCompact q ∧
    AlgebraicGeometry.IsIntegral T ∧ Smooth (π ≫ q) ∧ IsProper π ∧
    IsClosedImmersion j ∧ j ≫ q = p ∧
    (∃ V : Y.Opens, (V : Set Y) = (Set.range j)ᶜ ∧ Dense (V : Set Y) ∧
      IsIso (π ∣_ V)) ∧
    NormalCrossingIdeal (j.ker.comap π) ∧
    let E := Scheme.IdealSheafData.vanishingIdeal (j.ker.comap π).support
    ∃ h : E.subscheme ⟶ Z, h ≫ j = E.subschemeι ≫ π ∧
      Function.Bijective h.appTop.hom ∧ AcyclicStructure E.subscheme

def DuBois {X : Scheme.{0}} (p : X ⟶ Ground) : Prop :=
  ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ DuBoisChart (V.ι ≫ p)

theorem main :
    ∀ (X : Scheme.{0}) (p : X ⟶ Ground), IsProper p → AlgebraicGeometry.IsIntegral X →
      CohenMacaulay X → DuBois p →
      ∀ (r : ℕ) (U : Fin r → X.Opens), Cover U →
        ∀ A L : Glue U, Line A → Ample A → Line L → BigNef L A →
          ∀ i : ℕ, (i : WithBot ℕ∞) < topologicalKrullDim X →
            Vanishes (U := U) (fun a b => (L a b)⁻¹) i := by
  sorry

end

end OMA.S_mo_159800
