import Mathlib

/-!
# Finiteness of crystalline cohomology of singular varieties

Source: https://mathoverflow.net/questions/496035
Credit: @qadmium
Variety means integral (Stacks, 020C); singular means not smooth over the perfect ground field.
Use the small crystalline site with its canonical base divided powers (Stacks, 07HL, 07IF).
The cochains below are the Čech–Alexander model of Bhatt–de Jong, arXiv:1110.5001,
§1, Notation 2.1, Lemma 2.4 and Remarks 2.5–2.6, using the disjoint union of
the polynomial presentations of a finite affine cover. On each chart tuple, the
intersection is closed in the product by separatedness. Its divided power envelope
modulo p^e represents simultaneous coordinate lifts on thickenings killed by p^e.
Thus compatible evaluations give the inverse limit of the envelope rings; the
transition maps are surjective. Faces omit one lift. Clear denominators in
cohomology, allowing a different exponent for each integral cocycle.
-/

namespace OMA.S_mo_496035

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

variable (R : Type) [CommRing R]

noncomputable abbrev Space (n : ℕ) : Scheme.{0} :=
  let A := homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Proj A

noncomputable def projection (n : ℕ) : Space R n ⟶ Spec (CommRingCat.of R) :=
  let A := homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥(A 0)))

def ProjectiveOver {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ Space R n), IsClosedImmersion j ∧ j ≫ projection R n = p

structure Coordinates (X : Scheme.{0}) where
  size : ℕ
  dim : ℕ
  R : Fin size → CommRingCat.{0}
  chart : ∀ i, Spec (R i) ⟶ X
  affine : ∀ i, IsOpenImmersion (chart i)
  covers : ∀ x : X, ∃ i, x ∈ Set.range (chart i)
  coord : ∀ i, Fin dim → R i
  generates : ∀ i, Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom (R i)) (coord i))

structure Thickening (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) where
  A : CommRingCat.{0}
  B : CommRingCat.{0}
  inclusion : Spec A ⟶ X
  openPart : IsOpenImmersion inclusion
  red : B →+* A
  onto : Function.Surjective red
  nil : IsNilpotent (p : B)
  divs : DividedPowers (RingHom.ker red)
  baseMap : ℤ_[p] →+* B
  compatible : (PadicInt.dividedPowers p).IsDPMorphism divs baseMap

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}

def Vertex (C : Coordinates X) (T : Thickening p X) :=
  {w : Fin C.size × (Fin C.dim → T.B) //
    ∃ u : C.R w.1 →+* T.A,
      Spec.map (CommRingCat.ofHom u) ≫ C.chart w.1 = T.inclusion ∧
      ∀ j, T.red (w.2 j) = u (C.coord w.1 j)}

abbrev Cochain (p : ℕ) [Fact p.Prime] (C : Coordinates X) (n : ℕ) :=
  ∀ T : Thickening p X, (Fin (n + 1) → Vertex C T) → T.B

variable {C : Coordinates X} {n : ℕ}

def Compatible (z : Cochain p C n) : Prop :=
  ∀ (T S : Thickening p X) (f : T.A →+* S.A) (g : T.B →+* S.B),
    Spec.map (CommRingCat.ofHom f) ≫ T.inclusion = S.inclusion →
    S.red.comp g = f.comp T.red →
    g.comp T.baseMap = S.baseMap →
    T.divs.IsDPMorphism S.divs g →
    ∀ (v : Fin (n + 1) → Vertex C T) (w : Fin (n + 1) → Vertex C S),
      (∀ j, (w j).val = ((v j).val.1, g ∘ (v j).val.2)) → g (z T v) = z S w

noncomputable def delta (z : Cochain p C n) : Cochain p C (n + 1) :=
  fun T v => ∑ j : Fin (n + 2), (-1 : T.B) ^ j.val * z T (v ∘ j.succAbove)

def Cocycle (z : Cochain p C n) : Prop :=
  Compatible z ∧ ∀ T v, delta z T v = 0

def Boundary : ∀ n : ℕ, Cochain p C n → Prop
  | 0, z => ∀ T v, z T v = 0
  | n + 1, z => ∃ b : Cochain p C n, Compatible b ∧ z = delta b

def FiniteAfterInverting (p : ℕ) [Fact p.Prime] (C : Coordinates X) (n : ℕ) : Prop :=
  ∃ (r : ℕ) (b : Fin r → Cochain p C n), (∀ j, Cocycle (b j)) ∧
    ∀ z : Cochain p C n, Cocycle z →
      ∃ (e : ℕ) (a : Fin r → ℤ_[p]), Boundary (p := p) (C := C) n
        (fun T v => (p : T.B) ^ e * z T v - ∑ j, T.baseMap (a j) * b j T v)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) (s : X ⟶ Spec (CommRingCat.of (ZMod p))),
      IsIntegral X → ProjectiveOver (ZMod p) s → ¬ Smooth s →
      ∀ (C : Coordinates X) (n : ℕ), FiniteAfterInverting p C n := by
  sorry

end OMA.S_mo_496035
