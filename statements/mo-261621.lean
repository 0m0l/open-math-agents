import Mathlib

/-!
Source: https://mathoverflow.net/questions/261621

Question 1 asks whether, over a field of characteristic zero, the coend of the
polynomial forms on the standard cubes tensored with a cocubical nonnegatively
graded cochain complex is quasi-isomorphic to the total normalized cochain
complex. Here the cube category has the usual faces and degeneracies, and the
coend is taken literally. Normalization uses the intersection of the kernels
of the codegeneracies. The tensor product and the total complex use direct sums.

The statement compares the cohomology modules in every degree. Over a field,
this is equivalent to quasi-isomorphism of cochain complexes, since each
complex splits as its cohomology with zero differential and a contractible
complex.

For the separate question about smooth cubical manifolds, the file also defines
the degree-one comparison for the constant cubical point. Its fat realization
retains the degenerate cubes, while the normalized cochains discard them.
-/

namespace OMA.S_mo_261621

open CategoryTheory
open scoped DirectSum TensorProduct

noncomputable section

/-- The ordinary cube category, realized on the Boolean vertices. -/
structure Cube where
  dim : ℕ

def faceFun {n : ℕ} (i : Fin (n + 1)) (e : Bool) :
    (Fin n → Bool) → (Fin (n + 1) → Bool) :=
  fun v => Fin.insertNth (α := fun _ => Bool) i e v

def degFun {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → Bool) → (Fin n → Bool) := i.removeNth

inductive IsCubeMap : {n m : ℕ} → ((Fin n → Bool) → (Fin m → Bool)) → Prop
  | identity (n : ℕ) : IsCubeMap (id : (Fin n → Bool) → (Fin n → Bool))
  | face {n : ℕ} (i : Fin (n + 1)) (e : Bool) : IsCubeMap (faceFun i e)
  | deg {n : ℕ} (i : Fin (n + 1)) : IsCubeMap (degFun i)
  | comp {n m l : ℕ} {f : (Fin n → Bool) → (Fin m → Bool)}
      {g : (Fin m → Bool) → (Fin l → Bool)} :
      IsCubeMap f → IsCubeMap g → IsCubeMap (g ∘ f)

instance : Category Cube where
  Hom a b := {f : (Fin a.dim → Bool) → (Fin b.dim → Bool) // IsCubeMap f}
  id a := ⟨id, IsCubeMap.identity a.dim⟩
  comp f g := ⟨g.val ∘ f.val, IsCubeMap.comp f.property g.property⟩

def face {n : ℕ} (i : Fin (n + 1)) (e : Bool) : (⟨n⟩ : Cube) ⟶ ⟨n + 1⟩ :=
  ⟨faceFun i e, IsCubeMap.face i e⟩

def deg {n : ℕ} (i : Fin (n + 1)) : (⟨n + 1⟩ : Cube) ⟶ ⟨n⟩ :=
  ⟨degFun i, IsCubeMap.deg i⟩

variable (k : Type) [Field k]

abbrev CoCubical := Cube ⥤ CochainComplex (ModuleCat.{0} k) ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) k
abbrev Wedge (n p : ℕ) := {s : Finset (Fin n) // s.card = p}

/-- A form has one polynomial coefficient per increasing exterior monomial. -/
abbrev Forms (n p : ℕ) := Wedge n p → Poly k n

def faceEval {n : ℕ} (i : Fin (n + 1)) (e : Bool) : Poly k (n + 1) →ₐ[k] Poly k n :=
  MvPolynomial.aeval (i.insertNth (if e then 1 else 0) MvPolynomial.X)

def faceForm {n : ℕ} (p : ℕ) (i : Fin (n + 1)) (e : Bool) :
    Forms k (n + 1) p →ₗ[k] Forms k n p :=
  LinearMap.pi fun s =>
    (faceEval k i e).toLinearMap.comp
      (LinearMap.proj ⟨s.val.map i.succAboveEmb, by simpa using s.property⟩)

def degForm {n : ℕ} (p : ℕ) (i : Fin (n + 1)) :
    Forms k n p →ₗ[k] Forms k (n + 1) p :=
  LinearMap.pi fun t =>
    ∑ s : Wedge n p, if s.val.map i.succAboveEmb = t.val then
      (MvPolynomial.rename i.succAbove).toLinearMap.comp (LinearMap.proj s)
    else 0

def formDiff (n p : ℕ) : Forms k n p →ₗ[k] Forms k n (p + 1) :=
  LinearMap.pi fun t =>
    ∑ i ∈ t.val.attach,
      let s : Wedge n p := ⟨t.val.erase i.val, by
        rw [Finset.card_erase_of_mem i.property, t.property]
        omega⟩
      (-1 : k) ^ (t.val.filter (· < i.val)).card •
        ((MvPolynomial.pderiv i.val).toLinearMap.comp (LinearMap.proj s))

abbrev Grade (r : ℕ) := {a : ℕ × ℕ // a.1 + a.2 = r}


def hNext {r : ℕ} (a : Grade r) : Grade (r + 1) :=
  ⟨(a.val.1 + 1, a.val.2), by have := a.property; omega⟩

def vNext {r : ℕ} (a : Grade r) : Grade (r + 1) :=
  ⟨(a.val.1, a.val.2 + 1), by have := a.property; omega⟩

abbrev Total (V : ℕ → ℕ → ModuleCat.{0} k) (r : ℕ) :=
  ⨁ a : Grade r, V a.val.1 a.val.2

def totalDiff (V : ℕ → ℕ → ModuleCat.{0} k)
    (h : ∀ p q, V p q →ₗ[k] V (p + 1) q)
    (v : ∀ p q, V p q →ₗ[k] V p (q + 1)) (r : ℕ) :
    Total k V r →ₗ[k] Total k V (r + 1) :=
  DirectSum.toModule k _ _ fun a =>
    (DirectSum.lof k _ _ (hNext a)).comp (h _ _) +
    (-1 : k) ^ a.val.1 • (DirectSum.lof k _ _ (vNext a)).comp (v _ _)

variable (A : CoCubical k)

abbrev Coeff (n q : ℕ) : ModuleCat.{0} k := (A.obj ⟨n⟩).X q

def faceCoeff {n : ℕ} (q : ℕ) (i : Fin (n + 1)) (e : Bool) :
    Coeff k A n q →ₗ[k] Coeff k A (n + 1) q :=
  ((A.map (face i e)).f q).hom

def degCoeff {n : ℕ} (q : ℕ) (i : Fin (n + 1)) :
    Coeff k A (n + 1) q →ₗ[k] Coeff k A n q :=
  ((A.map (deg i)).f q).hom

def normSub (r : ℕ) : Submodule k (Total k (Coeff k A) r) where
  carrier := {x | ∀ (n q : ℕ) (h : n + 1 + q = r) (i : Fin (n + 1)),
    degCoeff k A q i (x ⟨(n + 1, q), h⟩) = 0}
  zero_mem' := by
    intro n q h i
    rw [DFinsupp.zero_apply, map_zero]
  add_mem' hx hy n q h i := by
    rw [DFinsupp.add_apply, map_add, hx n q h i, hy n q h i, add_zero]
  smul_mem' c x hx n q h i := by
    rw [DFinsupp.smul_apply, map_smul, hx n q h i, smul_zero]

def normDiff (r : ℕ) : Total k (Coeff k A) r →ₗ[k] Total k (Coeff k A) (r + 1) :=
  totalDiff k (Coeff k A)
    (fun p q => ∑ i : Fin (p + 1), (-1 : k) ^ i.val •
      (faceCoeff k A q i true - faceCoeff k A q i false))
    (fun p q => ((A.obj ⟨p⟩).d q (q + 1)).hom) r

abbrev FormTensor (n p q : ℕ) : ModuleCat.{0} k :=
  ModuleCat.of k (Forms k n p ⊗[k] Coeff k A n q)

abbrev CoendFree (r : ℕ) := ⨁ n : ℕ, Total k (FormTensor k A n) r

def coendIn (r n : ℕ) (a : Grade r) :
    FormTensor k A n a.val.1 a.val.2 →ₗ[k] CoendFree k A r :=
  (DirectSum.lof k ℕ (fun m => Total k (FormTensor k A m) r) n).comp
    (DirectSum.lof k (Grade r) (fun b => FormTensor k A n b.val.1 b.val.2) a)

def coendDiff (r : ℕ) : CoendFree k A r →ₗ[k] CoendFree k A (r + 1) :=
  DirectSum.lmap fun n => totalDiff k (FormTensor k A n)
    (fun p _ => TensorProduct.map (formDiff k n p) LinearMap.id)
    (fun _ q => TensorProduct.map LinearMap.id ((A.obj ⟨n⟩).d q (q + 1)).hom) r

def coendRels (r : ℕ) : Submodule k (CoendFree k A r) :=
  Submodule.span k
    ({z | ∃ (n : ℕ) (a : Grade r) (i : Fin (n + 1)) (e : Bool)
        (w : Forms k (n + 1) a.val.1) (b : Coeff k A n a.val.2),
      z = coendIn k A r n a (faceForm k _ i e w ⊗ₜ[k] b) -
        coendIn k A r (n + 1) a (w ⊗ₜ[k] faceCoeff k A _ i e b)} ∪
     {z | ∃ (n : ℕ) (a : Grade r) (i : Fin (n + 1))
        (w : Forms k n a.val.1) (b : Coeff k A (n + 1) a.val.2),
      z = coendIn k A r (n + 1) a (degForm k _ i w ⊗ₜ[k] b) -
        coendIn k A r n a (w ⊗ₜ[k] degCoeff k A _ i b)})

def coendCycles (r : ℕ) : Submodule k (CoendFree k A r) :=
  (coendRels k A (r + 1)).comap (coendDiff k A r)

def coendBoundaries (r : ℕ) : Submodule k (CoendFree k A r) :=
  coendRels k A r ⊔ match r with
    | 0 => ⊥
    | d + 1 => LinearMap.range (coendDiff k A d)

def presentedH {V : Type} [AddCommGroup V] [Module k V] (Z B : Submodule k V) :
    ModuleCat.{0} k :=
  ModuleCat.of k (Z ⧸ B.comap Z.subtype)

def CoendH (r : ℕ) : ModuleCat.{0} k :=
  presentedH k (coendCycles k A r) (coendBoundaries k A r)

def normCycles (r : ℕ) : Submodule k (Total k (Coeff k A) r) :=
  normSub k A r ⊓ LinearMap.ker (normDiff k A r)

def normBoundaries (r : ℕ) : Submodule k (Total k (Coeff k A) r) :=
  match r with
  | 0 => ⊥
  | d + 1 => (normSub k A d).map (normDiff k A d)

abbrev NormH (r : ℕ) :=
  normCycles k A r ⧸ (normBoundaries k A r).comap (normCycles k A r).subtype

/-- The disjoint union of the geometric cubes of the constant cubical point. -/
abbrev PointCubes := Σ n : ℕ, Fin n → Set.Icc (0 : ℝ) 1

/-- The fat realization imposes face relations only. -/
inductive FatPointRel : PointCubes → PointCubes → Prop
  | face {n : ℕ} (x : Fin n → Set.Icc (0 : ℝ) 1) (i : Fin (n + 1)) (e : Bool) :
      FatPointRel ⟨n, x⟩ ⟨n + 1, i.insertNth (if e then 1 else 0) x⟩

abbrev FatPoint := Quot FatPointRel

abbrev Sing (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

def singEdge {X : Type} [TopologicalSpace X] (s : Sing X 2) (i : Fin 3) : Sing X 1 :=
  s.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

def singD0 (X : Type) [TopologicalSpace X] : (X → ℝ) →ₗ[ℝ] (Sing X 1 → ℝ) :=
  let ev : X → (X → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  LinearMap.pi fun s => ev (s (stdSimplex.vertex 1)) - ev (s (stdSimplex.vertex 0))

def singD1 (X : Type) [TopologicalSpace X] : (Sing X 1 → ℝ) →ₗ[ℝ] (Sing X 2 → ℝ) :=
  let ev : Sing X 1 → (Sing X 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  LinearMap.pi fun s => ev (singEdge s 0) - ev (singEdge s 1) + ev (singEdge s 2)

/-- Ordinary real singular cohomology in degree one. -/
abbrev SingularH1 (X : Type) [TopologicalSpace X] :=
  LinearMap.ker (singD1 X) ⧸
    (LinearMap.range (singD0 X)).comap (LinearMap.ker (singD1 X)).subtype

/-- The de Rham complex of the constant cubical smooth point. -/
abbrev pointForms : CoCubical ℝ :=
  (Functor.const Cube).obj
    ((CochainComplex.single₀ (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ))

/-- Question 2 specialized to the constant cubical smooth point, in degree one. -/
def FatPointComparison : Prop := Nonempty (SingularH1 FatPoint ≃ₗ[ℝ] NormH ℝ pointForms 1)


theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (A : CoCubical k) (r : ℕ),
      Nonempty (CoendH k A r ≃ₗ[k] NormH k A r) := by
  sorry

end

end OMA.S_mo_261621
