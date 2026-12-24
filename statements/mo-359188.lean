import Mathlib

/-!
# The existence of a fiber sequence involving $\mathrm{Spin}(9)$ and $\mathrm{SU}(2)$

Source: https://mathoverflow.net/questions/359188
Credit: @qadmium
Conventions: The integral question. In ℝ ⊕ 𝕆 use the connected lift of Aut(𝕆) to Spin(9)
(Baez, arXiv:math/0105155, §4.1). SU(2) fixes ℍ pointwise (arXiv:2609.15497, Lemma 2.1).
Fiber uses paths ending at the identity coset. The map on homotopy fibers must agree up to
homotopy with this specific inclusion, viewed via constant paths.
-/

namespace OMA.S_mo_359188

noncomputable section
open scoped Quaternion unitInterval

abbrev Oct := ℍ × ℍ

def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

abbrev V := Fin 9 → ℝ

def Q : QuadraticForm ℝ V :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 9 => (1 : ℝ))

abbrev Spin9 := ↥(spinGroup Q)

local instance : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ _

def vec (r : ℝ) (x : Oct) : CliffordAlgebra Q :=
  CliffordAlgebra.ι Q ![r, x.1.re, x.1.imI, x.1.imJ, x.1.imK,
    x.2.re, x.2.imI, x.2.imJ, x.2.imK]

def rotate (g : Spin9) (r : ℝ) (x : Oct) : CliffordAlgebra Q :=
  g.val * vec r x * (g⁻¹).val

def lifts : Set Spin9 :=
  {g | ∃ a : Oct ≃ₗ[ℝ] Oct, (∀ x y, a (octMul x y) = octMul (a x) (a y)) ∧
    ∀ r x, rotate g r x = vec r (a x)}

def G2 : Set Spin9 := pathComponentIn lifts 1

abbrev SU2 := {g : Spin9 // g ∈ G2 ∧ ∀ q : ℍ, rotate g 0 (q, 0) = vec 0 (q, 0)}

def sameCoset (a b : Spin9) : Prop := a⁻¹ * b ∈ G2

abbrev Base := Quot sameCoset

def project : C(Spin9, Base) := ⟨Quot.mk sameCoset, continuous_quot_mk⟩

def origin : Base := project 1

abbrev Fiber {Y : Type} [TopologicalSpace Y] (p : C(Y, Base)) :=
  {z : Y × C(I, Base) // z.2 0 = p z.1 ∧ z.2 1 = origin}

def inclusion : C(SU2, Fiber project) where
  toFun g := ⟨(g.val, ContinuousMap.const I origin),
    Quot.sound (r := sameCoset) (a := 1) (b := g.val) (by simpa [sameCoset] using g.property.1),
    rfl⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def onFiber {Y : Type} [TopologicalSpace Y] (f : C(Y, Spin9)) :
    C(Fiber (project.comp f), Fiber project) where
  toFun z := ⟨(f z.val.1, z.val.2), z.property⟩
  continuous_toFun :=
    ((f.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _

theorem main :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Y, Spin9))
      (e : ContinuousMap.HomotopyEquiv SU2 (Fiber (project.comp f))),
      ((onFiber f).comp e.toFun).Homotopic inclusion := by
  sorry

end

end OMA.S_mo_359188
