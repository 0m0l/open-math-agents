import Mathlib

/-!
# Building conilpotent coalgebras from co-square-zero extensions

Source: https://mathoverflow.net/questions/295512 (Hadrian Heine, 2018)

Let `K` be a field of characteristic `0`. For a chain complex `X` over `K`, let `E(X)` denote
the trivial co-square-zero extension on `X`, namely the conilpotent cocommutative non-counital
differential graded coalgebra with underlying chain complex `X` and zero comultiplication.
Equip the category of conilpotent cocommutative non-counital dg-coalgebras over `K` with the
model structure lifted from chain complexes over `K` (Drummond-Cole and Hirsh), in which the
weak equivalences are the quasi-isomorphisms and the cofibrations are the degreewise injective
morphisms (so every object is cofibrant).

Question: does every conilpotent cocommutative non-counital dg-coalgebra over `K` belong to the
smallest full subcategory containing all `E(X)` and closed under weak equivalences, homotopy
pushouts, and filtered colimits?

## Formalization notes

* `ChainCx K` models unbounded `ℤ`-graded chain complexes of `K`-vector spaces with homological
  differential of degree `-1`, `ChainHom` models degree-`0` chain maps, and `ChainHom.IsQuasiIso`
  requires the induced linear map on `H_n` to be bijective for every `n : ℤ`.
* `GradedTensor`, `tensorDiff`, `tensorBraid`, and `tensorAssoc` define the symmetric monoidal
  graded tensor product of chain complexes over `K` with Koszul signs `(-1)^p` in the Leibniz
  differential and `(-1)^(p * q)` in the symmetry braiding.
* `ConilDGCoalg K` is the category of conilpotent cocommutative non-counital dg-coalgebras over
  `K`, where conilpotency requires every homogeneous element to be annihilated by some iterated
  comultiplication `Δ^[k + 1] : C → C^{⊗ (k + 2)}`.
* `coSquareZero X` is `E(X)`, `IsHomotopyPushout` characterizes homotopy pushout squares in the
  lifted model structure (commutative squares receiving an objectwise quasi-isomorphism from a
  categorical pushout square with a cofibrant span leg), and `BuiltFromCoSquareZero` is the
  smallest object predicate containing every `coSquareZero X` and closed under
  quasi-isomorphisms, homotopy pushouts, and small filtered colimits.
-/

namespace OMA.S_mo_295512

open CategoryTheory

universe u

/-- A `ℤ`-graded vector space over a field `K`. -/
structure GradedVec (K : Type u) [Field K] : Type (u + 1) where
  V : ℤ → Type u
  [instAddCommGroup : ∀ n : ℤ, AddCommGroup (V n)]
  [instModule : ∀ n : ℤ, Module K (V n)]

instance instGradedVecAddCommGroup {K : Type u} [Field K] (U : GradedVec.{u} K) (n : ℤ) :
    AddCommGroup (U.V n) :=
  U.instAddCommGroup n

instance instGradedVecModule {K : Type u} [Field K] (U : GradedVec.{u} K) (n : ℤ) :
    Module K (U.V n) :=
  U.instModule n

/-- An unbounded `ℤ`-graded chain complex of vector spaces over `K` (homological grading). -/
structure ChainCx (K : Type u) [Field K] : Type (u + 1) extends GradedVec.{u} K where
  d : ∀ {m n : ℤ}, m = n + 1 → V m →ₗ[K] V n
  d_sq : ∀ {l m n : ℤ} (h1 : l = m + 1) (h2 : m = n + 1) (x : V l), d h2 (d h1 x) = 0

/-- Degree-`n` cycles `ker (d : X_n → X_{n - 1})`. -/
def ChainCx.cycles {K : Type u} [Field K] (X : ChainCx.{u} K) (n : ℤ) : Submodule K (X.V n) :=
  LinearMap.ker (X.d (sub_add_cancel n 1).symm)

/-- Degree-`n` boundaries `im (d : X_{n + 1} → X_n)`. -/
def ChainCx.boundaries {K : Type u} [Field K] (X : ChainCx.{u} K) (n : ℤ) :
    Submodule K (X.V n) :=
  LinearMap.range (X.d rfl)

/-- Degree-`n` homology `H_n(X) = Z_n(X) / B_n(X)`. -/
abbrev ChainCx.Homology {K : Type u} [Field K] (X : ChainCx.{u} K) (n : ℤ) : Type u :=
  X.cycles n ⧸ (X.boundaries n).comap (X.cycles n).subtype

/-- A degree-`0` chain map between chain complexes over `K`. -/
structure ChainHom {K : Type u} [Field K] (X Y : ChainCx.{u} K) : Type u where
  f : ∀ n : ℤ, X.V n →ₗ[K] Y.V n
  comm : ∀ {m n : ℤ} (h : m = n + 1) (x : X.V m), Y.d h (f m x) = f n (X.d h x)

/-- Identity chain map. -/
def ChainHom.id {K : Type u} [Field K] (X : ChainCx.{u} K) : ChainHom X X where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of chain maps. -/
def ChainHom.comp {K : Type u} [Field K] {X Y Z : ChainCx.{u} K}
    (ψ : ChainHom Y Z) (φ : ChainHom X Y) : ChainHom X Z where
  f n := (ψ.f n).comp (φ.f n)
  comm h x := (ψ.comm h (φ.f _ x)).trans (congrArg (ψ.f _) (φ.comm h x))

/-- Linear map on degree-`n` cycles induced by a chain map. -/
def ChainHom.cyclesMap {K : Type u} [Field K] {X Y : ChainCx.{u} K}
    (φ : ChainHom X Y) (n : ℤ) : X.cycles n →ₗ[K] Y.cycles n :=
  LinearMap.restrict (φ.f n) fun x (hx : X.d (sub_add_cancel n 1).symm x = 0) =>
    show Y.d (sub_add_cancel n 1).symm (φ.f n x) = 0 from
      (φ.comm (sub_add_cancel n 1).symm x).trans
        ((congrArg (φ.f (n - 1)) hx).trans (map_zero _))

/-- Linear map on degree-`n` homology `H_n(X) → H_n(Y)` induced by a chain map. -/
def ChainHom.homologyMap {K : Type u} [Field K] {X Y : ChainCx.{u} K}
    (φ : ChainHom X Y) (n : ℤ) : X.Homology n →ₗ[K] Y.Homology n :=
  Submodule.mapQ
    ((X.boundaries n).comap (X.cycles n).subtype)
    ((Y.boundaries n).comap (Y.cycles n).subtype)
    (φ.cyclesMap n)
    fun _ hx =>
      Exists.elim hx fun z hz =>
        ⟨φ.f (n + 1) z, (φ.comm rfl z).trans (congrArg (φ.f n) hz)⟩

/-- A chain map is a quasi-isomorphism if it induces a bijection on `H_n` for every `n : ℤ`. -/
def ChainHom.IsQuasiIso {K : Type u} [Field K] {X Y : ChainCx.{u} K}
    (φ : ChainHom X Y) : Prop :=
  ∀ n : ℤ, Function.Bijective (φ.homologyMap n)

/-- The Koszul sign `(-1)^p` in `K` for `p : ℤ`. -/
def koszulSign (K : Type u) [Field K] (p : ℤ) : K :=
  ((Int.negOnePow p : ℤ) : K)

/-- Bidegree index set `{(p, q) ∈ ℤ × ℤ | p + q = n}`. -/
abbrev TensorIdx (n : ℤ) : Type :=
  {pq : ℤ × ℤ // pq.1 + pq.2 = n}

/-- Graded tensor product `(U ⊗ W)_n = ⨁_{p + q = n} (U_p ⊗_K W_q)` of graded vector spaces. -/
abbrev GradedTensor {K : Type u} [Field K] (U W : GradedVec.{u} K) : GradedVec.{u} K where
  V n := DirectSum (TensorIdx n) fun pq => TensorProduct K (U.V pq.1.1) (W.V pq.1.2)

/-- Inclusion of the `(p, q)`-summand `U_p ⊗_K W_q → (U ⊗ W)_n` for `p + q = n`. -/
noncomputable def tensorIncl {K : Type u} [Field K] (U W : GradedVec.{u} K)
    {p q n : ℤ} (h : p + q = n) :
    TensorProduct K (U.V p) (W.V q) →ₗ[K] (GradedTensor U W).V n :=
  DirectSum.lof K (TensorIdx n)
    (fun pq => TensorProduct K (U.V pq.1.1) (W.V pq.1.2)) ⟨(p, q), h⟩

/-- Tensor product `φ ⊗ ψ : (U ⊗ W)_n → (U' ⊗ W')_n` of degree-`0` graded linear maps. -/
noncomputable def tensorMap {K : Type u} [Field K] {U U' W W' : GradedVec.{u} K}
    (φ : ∀ k : ℤ, U.V k →ₗ[K] U'.V k) (ψ : ∀ k : ℤ, W.V k →ₗ[K] W'.V k) (n : ℤ) :
    (GradedTensor U W).V n →ₗ[K] (GradedTensor U' W').V n :=
  DirectSum.toModule K (TensorIdx n) ((GradedTensor U' W').V n) fun pq =>
    (tensorIncl U' W' pq.2).comp (TensorProduct.map (φ pq.1.1) (ψ pq.1.2))

/-- Koszul Leibniz differential `d(x ⊗ y) = dx ⊗ y + (-1)^p x ⊗ dy` on `X ⊗ Y`. -/
noncomputable def tensorDiff {K : Type u} [Field K] (X Y : ChainCx.{u} K) {m n : ℤ}
    (hm : m = n + 1) :
    (GradedTensor X.toGradedVec Y.toGradedVec).V m →ₗ[K]
      (GradedTensor X.toGradedVec Y.toGradedVec).V n :=
  DirectSum.toModule K (TensorIdx m) ((GradedTensor X.toGradedVec Y.toGradedVec).V n) fun pq =>
    TensorProduct.lift
      (LinearMap.compl₁₂
          (LinearMap.compr₂ (TensorProduct.mk K (X.V (pq.1.1 - 1)) (Y.V pq.1.2))
            (tensorIncl X.toGradedVec Y.toGradedVec
              (add_right_cancel (b := (1 : ℤ))
                ((add_right_comm (pq.1.1 - 1) pq.1.2 1).trans
                  ((congrArg (· + pq.1.2) (sub_add_cancel pq.1.1 1)).trans
                    (pq.2.trans hm))))))
          (X.d (sub_add_cancel pq.1.1 1).symm) LinearMap.id +
        koszulSign K pq.1.1 •
          LinearMap.compl₁₂
            (LinearMap.compr₂ (TensorProduct.mk K (X.V pq.1.1) (Y.V (pq.1.2 - 1)))
              (tensorIncl X.toGradedVec Y.toGradedVec
                (add_right_cancel (b := (1 : ℤ))
                  ((add_assoc pq.1.1 (pq.1.2 - 1) 1).trans
                    ((congrArg (pq.1.1 + ·) (sub_add_cancel pq.1.2 1)).trans
                      (pq.2.trans hm))))))
            LinearMap.id (Y.d (sub_add_cancel pq.1.2 1).symm))

/-- Koszul symmetry braiding `τ : (U ⊗ W)_n → (W ⊗ U)_n`, `x ⊗ y ↦ (-1)^(p * q) y ⊗ x`. -/
noncomputable def tensorBraid {K : Type u} [Field K] (U W : GradedVec.{u} K) (n : ℤ) :
    (GradedTensor U W).V n →ₗ[K] (GradedTensor W U).V n :=
  DirectSum.toModule K (TensorIdx n) ((GradedTensor W U).V n) fun pq =>
    koszulSign K (pq.1.1 * pq.1.2) •
      (tensorIncl W U ((add_comm pq.1.2 pq.1.1).trans pq.2)).comp
        (TensorProduct.comm K (U.V pq.1.1) (W.V pq.1.2)).toLinearMap

/-- Monoidal associator `α : ((U ⊗ V) ⊗ W)_n → (U ⊗ (V ⊗ W))_n`,
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
noncomputable def tensorAssoc {K : Type u} [Field K] (U V W : GradedVec.{u} K) (n : ℤ) :
    (GradedTensor (GradedTensor U V) W).V n →ₗ[K] (GradedTensor U (GradedTensor V W)).V n :=
  DirectSum.toModule K (TensorIdx n) ((GradedTensor U (GradedTensor V W)).V n) fun uv =>
    TensorProduct.lift
      (DirectSum.toModule K (TensorIdx uv.1.1)
        (W.V uv.1.2 →ₗ[K] (GradedTensor U (GradedTensor V W)).V n) fun pq =>
        TensorProduct.lift
          { toFun := fun x =>
              LinearMap.compr₂ (TensorProduct.mk K (V.V pq.1.2) (W.V uv.1.2))
                ((tensorIncl U (GradedTensor V W)
                    ((add_assoc pq.1.1 pq.1.2 uv.1.2).symm.trans
                      ((congrArg (· + uv.1.2) pq.2).trans uv.2))).comp
                  ((TensorProduct.mk K (U.V pq.1.1) ((GradedTensor V W).V (pq.1.2 + uv.1.2))
                      x).comp (tensorIncl V W rfl)))
            map_add' := fun x₁ x₂ =>
              LinearMap.ext fun y => LinearMap.ext fun z =>
                (congrArg (tensorIncl U (GradedTensor V W) _)
                    (TensorProduct.add_tmul x₁ x₂ (tensorIncl V W rfl (y ⊗ₜ[K] z)))).trans
                  (map_add _ _ _)
            map_smul' := fun r x =>
              LinearMap.ext fun y => LinearMap.ext fun z =>
                let t := tensorIncl V W rfl (y ⊗ₜ[K] z)
                let hidx := (add_assoc pq.1.1 pq.1.2 uv.1.2).symm.trans
                  ((congrArg (· + uv.1.2) pq.2).trans uv.2)
                (congrArg (tensorIncl U (GradedTensor V W) hidx)
                    (TensorProduct.smul_tmul' r x t)).trans
                  ((tensorIncl U (GradedTensor V W) hidx).map_smul r (x ⊗ₜ[K] t)) })

/-- Right-associated `(k + 1)`-fold graded tensor power `U^{⊗ (k + 1)}`. -/
def TensorPow {K : Type u} [Field K] (U : GradedVec.{u} K) : ℕ → GradedVec.{u} K
  | 0 => U
  | k + 1 => GradedTensor U (TensorPow U k)

/-- Iterated comultiplication `Δ^[k] : U → U^{⊗ (k + 1)}`, with `Δ^[0] = id` and
`Δ^[k + 1] = (id ⊗ Δ^[k]) ∘ Δ`. -/
noncomputable def iterComul {K : Type u} [Field K] (U : GradedVec.{u} K)
    (comul : ∀ n : ℤ, U.V n →ₗ[K] (GradedTensor U U).V n) :
    ∀ (k : ℕ) (n : ℤ), U.V n →ₗ[K] (TensorPow U k).V n
  | 0, _ => LinearMap.id
  | k + 1, n => (tensorMap (fun _ => LinearMap.id) (iterComul U comul k) n).comp (comul n)

/-- A conilpotent cocommutative non-counital differential graded coalgebra over `K`. -/
structure ConilDGCoalg (K : Type u) [Field K] : Type (u + 1) where
  X : ChainCx.{u} K
  comul : ∀ n : ℤ, X.V n →ₗ[K] (GradedTensor X.toGradedVec X.toGradedVec).V n
  comul_d : ∀ {m n : ℤ} (h : m = n + 1) (x : X.V m),
    tensorDiff X X h (comul m x) = comul n (X.d h x)
  coassoc : ∀ (n : ℤ) (x : X.V n),
    tensorAssoc X.toGradedVec X.toGradedVec X.toGradedVec n
      (tensorMap comul (fun _ => LinearMap.id) n (comul n x)) =
      tensorMap (fun _ => LinearMap.id) comul n (comul n x)
  cocomm : ∀ (n : ℤ) (x : X.V n),
    tensorBraid X.toGradedVec X.toGradedVec n (comul n x) = comul n x
  conilpotent : ∀ (n : ℤ) (x : X.V n),
    ∃ k : ℕ, iterComul X.toGradedVec comul (k + 1) n x = 0

/-- A morphism of conilpotent cocommutative non-counital dg-coalgebras over `K`. -/
structure CoalgHom {K : Type u} [Field K] (C D : ConilDGCoalg.{u} K) : Type u where
  toChainHom : ChainHom C.X D.X
  map_comul : ∀ (n : ℤ) (x : C.X.V n),
    tensorMap toChainHom.f toChainHom.f n (C.comul n x) = D.comul n (toChainHom.f n x)

/-- Category structure on `ConilDGCoalg K`. -/
noncomputable instance instCategoryConilDGCoalg (K : Type u) [Field K] :
    Category (ConilDGCoalg.{u} K) where
  Hom := CoalgHom
  id C :=
    { toChainHom := ChainHom.id C.X
      map_comul := fun n x =>
        have hid : tensorMap (ChainHom.id C.X).f (ChainHom.id C.X).f n = LinearMap.id :=
          DirectSum.linearMap_ext K fun pq : TensorIdx n =>
            LinearMap.ext fun t =>
              (DirectSum.toModule_lof K (φ := fun ij : TensorIdx n =>
                  (tensorIncl C.X.toGradedVec C.X.toGradedVec ij.2).comp
                    (TensorProduct.map LinearMap.id LinearMap.id)) pq t).trans
                (congrArg (tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2)
                  (DFunLike.congr_fun TensorProduct.map_id t))
        DFunLike.congr_fun hid (C.comul n x) }
  comp {A B C} φ ψ :=
    { toChainHom := ψ.toChainHom.comp φ.toChainHom
      map_comul := fun n x =>
        let gAC := tensorMap (ψ.toChainHom.comp φ.toChainHom).f
          (ψ.toChainHom.comp φ.toChainHom).f n
        let gAB := tensorMap φ.toChainHom.f φ.toChainHom.f n
        let gBC := tensorMap ψ.toChainHom.f ψ.toChainHom.f n
        have hcomp : gAC = gBC.comp gAB :=
          DirectSum.linearMap_ext K fun pq : TensorIdx n =>
            LinearMap.ext fun t =>
              let p := pq.1.1
              let q := pq.1.2
              let iA := tensorIncl A.X.toGradedVec A.X.toGradedVec pq.2
              let iB := tensorIncl B.X.toGradedVec B.X.toGradedVec pq.2
              let iC := tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2
              let mAC := TensorProduct.map ((ψ.toChainHom.f p).comp (φ.toChainHom.f p))
                ((ψ.toChainHom.f q).comp (φ.toChainHom.f q))
              let mAB := TensorProduct.map (φ.toChainHom.f p) (φ.toChainHom.f q)
              let mBC := TensorProduct.map (ψ.toChainHom.f p) (ψ.toChainHom.f q)
              have e1 : gAC (iA t) = iC (mAC t) :=
                DirectSum.toModule_lof K (φ := fun ij : TensorIdx n =>
                  (tensorIncl C.X.toGradedVec C.X.toGradedVec ij.2).comp
                    (TensorProduct.map ((ψ.toChainHom.f ij.1.1).comp (φ.toChainHom.f ij.1.1))
                      ((ψ.toChainHom.f ij.1.2).comp (φ.toChainHom.f ij.1.2)))) pq t
              have hmap : mAC = mBC.comp mAB :=
                TensorProduct.ext' fun u v =>
                  let fp := φ.toChainHom.f p; let fq := φ.toChainHom.f q
                  let gp := ψ.toChainHom.f p; let gq := ψ.toChainHom.f q
                  have r1 : mAC (u ⊗ₜ[K] v) = gp (fp u) ⊗ₜ[K] gq (fq v) :=
                    TensorProduct.map_tmul (gp.comp fp) (gq.comp fq) u v
                  have r2 : mAB (u ⊗ₜ[K] v) = fp u ⊗ₜ[K] fq v :=
                    TensorProduct.map_tmul fp fq u v
                  have r3 : mBC (fp u ⊗ₜ[K] fq v) = gp (fp u) ⊗ₜ[K] gq (fq v) :=
                    TensorProduct.map_tmul gp gq (fp u) (fq v)
                  r1.trans ((congrArg mBC r2).trans r3).symm
              have e2 : mAC t = mBC (mAB t) := DFunLike.congr_fun hmap t
              have e3 : gAB (iA t) = iB (mAB t) :=
                DirectSum.toModule_lof K (φ := fun ij : TensorIdx n =>
                  (tensorIncl B.X.toGradedVec B.X.toGradedVec ij.2).comp
                    (TensorProduct.map (φ.toChainHom.f ij.1.1) (φ.toChainHom.f ij.1.2))) pq t
              have e4 : gBC (iB (mAB t)) = iC (mBC (mAB t)) :=
                DirectSum.toModule_lof K (φ := fun ij : TensorIdx n =>
                  (tensorIncl C.X.toGradedVec C.X.toGradedVec ij.2).comp
                    (TensorProduct.map (ψ.toChainHom.f ij.1.1) (ψ.toChainHom.f ij.1.2))) pq
                  (mAB t)
              show gAC (iA t) = gBC (gAB (iA t)) from
                (e1.trans (congrArg iC e2)).trans ((congrArg gBC e3).trans e4).symm
        (DFunLike.congr_fun hcomp (A.comul n x)).trans
          ((congrArg (tensorMap ψ.toChainHom.f ψ.toChainHom.f n) (φ.map_comul n x)).trans
            (ψ.map_comul n (φ.toChainHom.f n x))) }
  id_comp φ :=
    match φ with
    | ⟨⟨_, _⟩, _⟩ => rfl
  comp_id φ :=
    match φ with
    | ⟨⟨_, _⟩, _⟩ => rfl
  assoc φ ψ χ :=
    match φ, ψ, χ with
    | ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩ => rfl

/-- The trivial co-square-zero extension `E(X)` on a chain complex `X` over `K`: the
conilpotent cocommutative non-counital dg-coalgebra structure on `X` with zero comultiplication. -/
noncomputable def coSquareZero {K : Type u} [Field K] (X : ChainCx.{u} K) :
    ConilDGCoalg.{u} K where
  X := X
  comul _ := 0
  comul_d _ _ := map_zero _
  coassoc _ _ := (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)
  cocomm _ _ := map_zero _
  conilpotent n _ := ⟨0, map_zero (tensorMap (fun _ => LinearMap.id) (fun _ => LinearMap.id) n)⟩

/-- Weak equivalences in the lifted model structure on `ConilDGCoalg K`: quasi-isomorphisms. -/
def IsQuasiIso {K : Type u} [Field K] {C D : ConilDGCoalg.{u} K} (φ : C ⟶ D) : Prop :=
  (CoalgHom.toChainHom (C := C) (D := D) φ).IsQuasiIso

/-- Cofibrations in the lifted model structure on `ConilDGCoalg K`: degreewise injections. -/
def IsCofibration {K : Type u} [Field K] {C D : ConilDGCoalg.{u} K} (φ : C ⟶ D) : Prop :=
  ∀ n : ℤ, Function.Injective ((CoalgHom.toChainHom (C := C) (D := D) φ).f n)

/-- A commutative square in `ConilDGCoalg K` is a homotopy pushout in the lifted model
structure (where every object is cofibrant) if it receives an objectwise quasi-isomorphism
from a categorical pushout square in which at least one leg of the span is a cofibration. -/
def IsHomotopyPushout {K : Type u} [Field K] {A B C P : ConilDGCoalg.{u} K}
    (f : A ⟶ B) (g : A ⟶ C) (iB : B ⟶ P) (iC : C ⟶ P) : Prop :=
  f ≫ iB = g ≫ iC ∧
  ∃ (A' B' C' P' : ConilDGCoalg.{u} K)
    (f' : A' ⟶ B') (g' : A' ⟶ C') (iB' : B' ⟶ P') (iC' : C' ⟶ P')
    (wA : A' ⟶ A) (wB : B' ⟶ B) (wC : C' ⟶ C) (wP : P' ⟶ P),
    (IsCofibration f' ∨ IsCofibration g') ∧ IsPushout f' g' iB' iC' ∧
    IsQuasiIso wA ∧ IsQuasiIso wB ∧ IsQuasiIso wC ∧ IsQuasiIso wP ∧
    f' ≫ wB = wA ≫ f ∧ g' ≫ wC = wA ≫ g ∧
    iB' ≫ wP = wB ≫ iB ∧ iC' ≫ wP = wC ≫ iC

/-- The smallest full subcategory (as a predicate on objects) of `ConilDGCoalg K` containing
all trivial co-square-zero extensions `E(X)` and closed under quasi-isomorphisms, homotopy
pushouts, and small filtered colimits. -/
inductive BuiltFromCoSquareZero {K : Type u} [Field K] : ConilDGCoalg.{u} K → Prop
  | coSquareZero (X : ChainCx.{u} K) : BuiltFromCoSquareZero (coSquareZero X)
  | ofQuasiIsoRight {C D : ConilDGCoalg.{u} K} (w : C ⟶ D) :
      IsQuasiIso w → BuiltFromCoSquareZero C → BuiltFromCoSquareZero D
  | ofQuasiIsoLeft {C D : ConilDGCoalg.{u} K} (w : C ⟶ D) :
      IsQuasiIso w → BuiltFromCoSquareZero D → BuiltFromCoSquareZero C
  | ofHomotopyPushout {A B C P : ConilDGCoalg.{u} K}
      (f : A ⟶ B) (g : A ⟶ C) (iB : B ⟶ P) (iC : C ⟶ P) :
      IsHomotopyPushout f g iB iC →
      BuiltFromCoSquareZero A → BuiltFromCoSquareZero B → BuiltFromCoSquareZero C →
      BuiltFromCoSquareZero P
  | ofFilteredColimit (J : Type u) [SmallCategory J] [IsFiltered J]
      (F : J ⥤ ConilDGCoalg.{u} K) (c : Limits.Cocone F) :
      Limits.IsColimit c →
      (∀ j : J, BuiltFromCoSquareZero (F.obj j)) →
      BuiltFromCoSquareZero c.pt

/-- Every conilpotent cocommutative non-counital dg-coalgebra over a field `K` of
characteristic `0` can be iteratively built from trivial co-square-zero extensions `E(X)`
using homotopy pushouts and filtered colimits (up to quasi-isomorphism). -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (C : ConilDGCoalg.{u} K),
      BuiltFromCoSquareZero C := by
  sorry

end OMA.S_mo_295512
