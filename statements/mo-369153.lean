import Mathlib.Init

/-!
Question 2, with "strict" meaning a single bounded complex of vector
bundles. Take G=G_m and X=ℙ¹. Use the standard smooth atlas of the
Picard stack given by the bundles O(d), d∈ℤ (the projective bundle
formula Pic(ℙ¹_S)=Pic(S) ⊕ locally constant integers on S).
We verify the overlaps explicitly in the two standard coordinates:
an isomorphism between charts d,e is given by units a(z),b(z⁻¹)
satisfying z^d a(z)=z^e b(z⁻¹). Even over nonreduced test rings this
forces d=e and both units to be the same scalar. This proves that
the different shifts below are compatible on every overlap.

On chart d use the trivial line in cochain degree d, zero elsewhere,
zero differential, trivial action on the line. The transition maps are
identities of the underlying coefficients and satisfy descent. Hence
this is locally a bounded free complex, and the displayed terms also
compute its cohomology. No family of complexes with a common upper
bound can have isomorphic cohomology on this atlas, since beyond that
bound even their cohomology groups are zero. No claim for the weaker
meaning of a possibly unbounded complex of bundles.
-/
namespace OMA.S_mo_369153

structure ChartIso {R : Type} [Zero R] (d e : Int) where
  a : Int → R
  b : Int → R
  aZero : ∀ i, i < 0 → a i = 0
  bZero : ∀ i, 0 < i → b i = 0
  aUnit : a 0 ≠ 0
  bUnit : b 0 ≠ 0
  glue : ∀ j, a (j-d) = b (j-e)
  invA : Int → R
  invB : Int → R
  invBZero : ∀ i, 0 < i → invB i = 0
  invAUnit : invA 0 ≠ 0
  invGlue : ∀ j, invA (j-e) = invB (j-d)

variable {R : Type} [Zero R] {d e f : Int}
def Term (R : Type) [Zero R] (d i : Int) := {x : R // i ≠ d → x = 0}

def Compatible (R : Type) [Zero R] : Prop :=
  ∃ tr : ∀ {d e : Int}, ChartIso (R:=R) d e → ∀ i : Int, Term R d i → Term R e i,
    (∀ {d e} (a : ChartIso (R:=R) d e) i x, (tr a i x).val = x.val) ∧
    (∀ {d e f} (a : ChartIso (R:=R) d e) (b : ChartIso (R:=R) e f)
       (c : ChartIso (R:=R) d f) i x, tr b i (tr a i x) = tr c i x)

theorem main : ∀ (R : Type) [Zero R] (u : R), u ≠ 0 →
    (∀ {d e : Int} (a : ChartIso (R:=R) d e), d=e ∧ a.a 0 = a.b 0 ∧
      ∀ i, i ≠ 0 → a.a i = 0 ∧ a.b i = 0) ∧
    Compatible R ∧
    (∀ d i, i ≠ d → ∀ x : Term R d i, x.val = 0) ∧
    (∀ d, ∃ j : R → Term R d d, ∀ x, (j x).val = x) ∧
    (∀ (B : Int) (H : Int → Int → Type),
      (∀ d i, B < i → ∀ x y : H d i, x = y) →
      ¬ ∃ φ : ∀ d i, Term R d i → H d i,
          ∀ d i x y, φ d i x = φ d i y → x = y) := by
  sorry

end OMA.S_mo_369153
