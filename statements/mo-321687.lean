import Mathlib

/-!
# Holonomic D-module is locally artinian, what about the other implication?

Source: https://mathoverflow.net/questions/321687
Credit: @qadmium
Conventions: Both properties are local. Each row of the finite presentation gives
a relation in normal order on the same coordinate open. At a stalk, the submodules
of the quotient correspond to the O-submodules above the rows stable under left
partial derivatives. Take principal symbols of ALL generated relations, with one
order per vector, for the induced good filtration. See P. Schapira, An introduction
to D-modules, §§1.2–1.3 (Theorem 1.2.3, Definition 1.3.3).
-/

namespace OMA.S_mo_321687

noncomputable section

open Filter Topology MvPolynomial
open scoped Classical

abbrev Coord (n : ℕ) := Fin n → ℂ

variable {n m r : ℕ}

def Hol (U : Set (Coord n)) : Subring (Coord n → ℂ) where
  carrier := {f | ∀ x ∈ U, AnalyticAt ℂ f x}
  one_mem' := fun _ _ => analyticAt_const
  mul_mem' := fun hf hg x hx => (hf x hx).mul (hg x hx)
  zero_mem' := fun _ _ => analyticAt_const
  add_mem' := fun hf hg x hx => (hf x hx).add (hg x hx)
  neg_mem' := fun hf x hx => (hf x hx).neg

def LocalHol (x : Coord n) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : Coord n → ℂ, AnalyticAt ℂ f x ∧ Germ.ofFun f = g}
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def atPoint {U : Set (Coord n)} (x : U) : Hol U →+* LocalHol x.val where
  toFun f := ⟨Germ.ofFun f.val, f.val, f.property x x.property, rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {x : Coord n}

def diffCoeff (i : Fin n) (a : LocalHol x) : LocalHol x :=
  let f := Classical.choose a.property
  have hf : AnalyticAt ℂ f x := (Classical.choose_spec a.property).1
  let ev := ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))
  ⟨Germ.ofFun (ev ∘ fderiv ℂ f), _, (ev.analyticAt _).comp hf.fderiv, rfl⟩

abbrev Symbols (x : Coord n) := MvPolynomial (Fin n) (LocalHol x)
abbrev Free (x : Coord n) (m : ℕ) := Fin m → Symbols x

def leftPartial (i : Fin n) (p : Symbols x) : Symbols x :=
  X i * p + ∑ d ∈ p.support, monomial d (diffCoeff i (coeff d p))

def overRelations (P : Fin r → Free x m) : Set (Submodule (LocalHol x) (Free x m)) :=
  {N | (∀ j, P j ∈ N) ∧ ∀ v ∈ N, ∀ i : Fin n, (fun k => leftPartial i (v k)) ∈ N}

def principal (v : Free x m) : Free x m :=
  let d := Finset.univ.sup fun k => (v k).totalDegree
  fun k => homogeneousComponent d (v k)

def Holonomic (P : Fin r → Free x m) : Prop :=
  let relations := sInf (overRelations P)
  let initial := Submodule.span (Symbols x) (principal '' (relations : Set (Free x m)))
  ringKrullDim (Symbols x ⧸ Module.annihilator (Symbols x) (Free x m ⧸ initial)) ≤ n

def stalkRows {U : Set (Coord n)}
    (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)) (x : U) : Fin r → Free x.val m :=
  fun j k => MvPolynomial.map (atPoint x) (A j k)

theorem main :
    ∀ (n : ℕ) (U : Set (Coord n)), IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
        ∀ x : U, Holonomic (stalkRows A x) := by
  sorry

end

end OMA.S_mo_321687
