import Mathlib

/-!
# Splitting of normal bundle sequence for the blowup of a projective space

Source: https://mathoverflow.net/questions/507056

Let `Z` be a smooth closed subvariety of `ℙ^n_ℂ`, let `π : X → ℙ^n_ℂ` be the blowup of `ℙ^n_ℂ`
along `Z` with exceptional divisor `E = ℙ(N_{Z/ℙ^n})`, and let `Y = ℙ(F) ⊆ E` be a projective
subbundle (so `F ⊆ N_{Z/ℙ^n}` is a vector subbundle with locally free quotient `N_{Z/ℙ^n} / F`).
Consider the short exact sequence of normal bundles on `Y`:

  0 → N_{Y/E} → N_{Y/X} → N_{E/X}|_Y → 0.

The question asks whether this normal bundle sequence always splits (as suggested by a geometric
interpretation of an argument on page 8 of Aluffi and Faber, arXiv:alg-geom/9206001).

## Formalization

* `ℙ^n_ℂ` is represented by its homogeneous coordinate ring `HomogRing n = ℂ[T₀, ..., Tₙ]`, its
  standard affine charts `Uᵢ = Spec(AffineRing n i)` with dehomogenization maps `dehomog n i`,
  and its function field `FuncField n = Frac(HomogRing n)` into which each chart embeds via
  `chartToFuncField n i` sending `x_k ↦ T_k / T_i`.
* A smooth closed subvariety `Z = V(I) ⊂ ℙ^n_ℂ` of codimension `p + q` (`p, q ≥ 1`) equipped with
  a rank-`p` subbundle `F ⊆ N_{Z/ℙ^n}` having locally free rank-`q` quotient `G = N_{Z/ℙ^n} / F`
  is given by a homogeneous prime ideal `I` with a nonempty zero locus in `ℙ^n(ℂ)`, covered
  scheme-theoretically and set-theoretically by finitely many principal affine opens
  `D(g_α) ⊆ U_{i_α}` on which `Z ∩ D(g_α)` is formally smooth of finite presentation
  (`Algebra.Smooth ℂ`), cut out by `p + q` polynomial equations `(x_α, y_α)` of full Jacobian
  rank `p + q` at every closed point of `Z ∩ D(g_α)`, with the `y_α` generating the conormal
  subbundle `G* ⊆ I_Z / I_Z^2` compatibly on all overlaps.
* The blowup `X = Bl_Z(ℙ^n_ℂ)` is covered along `Y = ℙ(F) ⊆ E` by the standard affine Rees-algebra
  charts `blowupAlg d α m ⊆ FuncField n` (adjoining `x_{α,k} / x_{α,m}` and `y_{α,l} / x_{α,m}`),
  on which `E` is cut out by `idealE = (x_{α,m})` and `Y` by `idealY = (x_{α,m}, y_{α,l}/x_{α,m})`.
  Since `X` is separated and integral, the coordinate ring of the overlap of two affine blowup
  charts is their supremum `R_ov = blowupAlg c ⊔ blowupAlg c'` inside `FuncField n`.
* On each affine chart `Y_c = Spec(R_c / I_{Y,c})`, the normal bundles are canonically
  `N_{Y/X}(Y_c) = Hom_{R_c}(I_{Y,c}, R_c / I_{Y,c})`,
  `N_{E/X}|_Y(Y_c) = Hom_{R_c}(I_{E,c}, R_c / I_{Y,c})`,
  and `N_{Y/E}(Y_c) = ker(normalProj_c)`, with `normalProj_c : N_{Y/X}(Y_c) → N_{E/X}|_Y(Y_c)`
  given by restriction along `I_{E,c} ⊆ I_{Y,c}`.
* `NormalSequenceSplits d` asserts the existence of a global `O_Y`-linear (equivalently
  `R_c`-linear, since `R_c ↠ O_Y(Y_c)` is surjective) splitting `s : N_{E/X}|_Y → N_{Y/X}` of
  `normalProj` compatible on all chart overlaps.
-/

namespace OMA.S_mo_507056

/-- Homogeneous coordinate ring `ℂ[T₀, ..., Tₙ]` of `ℙ^n_ℂ`. -/
abbrev HomogRing (n : ℕ) : Type := MvPolynomial (Fin (n + 1)) ℂ

/-- Affine coordinates on the `i`-th standard chart `Uᵢ = D₊(Tᵢ) ⊂ ℙ^n_ℂ`. -/
abbrev AffineCoord (n : ℕ) (i : Fin (n + 1)) : Type := {j : Fin (n + 1) // j ≠ i}

/-- Coordinate ring of the `i`-th standard affine chart `Uᵢ ⊂ ℙ^n_ℂ`. -/
abbrev AffineRing (n : ℕ) (i : Fin (n + 1)) : Type := MvPolynomial (AffineCoord n i) ℂ

/-- Ambient fraction field `Frac(ℂ[T₀, ..., Tₙ])` containing all chart rings of `ℙ^n_ℂ`
and its blowups. -/
abbrev FuncField (n : ℕ) : Type := FractionRing (HomogRing n)

/-- Dehomogenization homomorphism `ℂ[T₀, ..., Tₙ] → AffineRing n i` setting `Tᵢ = 1`. -/
noncomputable def dehomog (n : ℕ) (i : Fin (n + 1)) : HomogRing n →+* AffineRing n i :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun k => if h : k = i then 1 else MvPolynomial.X ⟨k, h⟩)

/-- Canonical `ℂ`-algebra embedding of the `i`-th standard affine chart into `FuncField n`,
sending `x_k ↦ T_k / T_i`. -/
noncomputable def chartToFuncField (n : ℕ) (i : Fin (n + 1)) : AffineRing n i →ₐ[ℂ] FuncField n :=
  MvPolynomial.aeval
    (fun k : AffineCoord n i =>
      algebraMap (HomogRing n) (FuncField n) (MvPolynomial.X k.1) /
        algebraMap (HomogRing n) (FuncField n) (MvPolynomial.X i))

/-- Coordinate `ℂ`-subalgebra of the principal affine open `D(g) ⊆ Uᵢ` inside `FuncField n`. -/
noncomputable def chartSubalg (n : ℕ) (i : Fin (n + 1)) (g : AffineRing n i) :
    Subalgebra ℂ (FuncField n) :=
  Algebra.adjoin ℂ
    (Set.range (chartToFuncField n i) ∪ {(chartToFuncField n i g)⁻¹})

/-- Canonical `ℂ`-algebra homomorphism from `AffineRing n i` into `chartSubalg n i g`. -/
noncomputable def chartHom (n : ℕ) (i : Fin (n + 1)) (g : AffineRing n i) :
    AffineRing n i →ₐ[ℂ] chartSubalg n i g :=
  AlgHom.codRestrict (chartToFuncField n i) (chartSubalg n i g)
    (fun a => Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩))

/-- The ideal of `Z = V(I)` on the principal affine open `D(g) ⊆ Uᵢ`. -/
noncomputable def chartIdeal (n : ℕ) (i : Fin (n + 1)) (g : AffineRing n i)
    (I : Ideal (HomogRing n)) : Ideal (chartSubalg n i g) :=
  (I.map (dehomog n i)).map (chartHom n i g).toRingHom

/-- A smooth closed subvariety `Z = V(I) ⊂ ℙ^n_ℂ` of codimension `p + q` (`p, q ≥ 1`) equipped
with a rank-`p` vector subbundle `F ⊆ N_{Z/ℙ^n}` whose quotient `N_{Z/ℙ^n} / F` is locally free
of rank `q`. -/
structure SmoothSubvarietySubbundle (n p q : ℕ) where
  /-- Rank of `F` is at least `1`. -/
  hp : 1 ≤ p
  /-- Rank of `N_{Z/ℙ^n} / F` is at least `1`. -/
  hq : 1 ≤ q
  /-- Homogeneous ideal of `Z ⊂ ℙ^n_ℂ`. -/
  I : Ideal (HomogRing n)
  /-- `I` is a homogeneous ideal (closed under homogeneous components). -/
  I_homog : ∀ f ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I
  /-- `I` is prime, so `Z` is an irreducible reduced closed subvariety. -/
  I_prime : I.IsPrime
  /-- `Z` has at least one closed point in `ℙ^n(ℂ)`. -/
  nonempty : ∃ pt : Fin (n + 1) → ℂ, pt ≠ 0 ∧ ∀ f ∈ I, MvPolynomial.eval pt f = 0
  /-- Finite index type for a Zariski affine open cover `{D(g_α) ⊆ U_{i_α}}` of `Z`. -/
  ι : Type
  /-- Finiteness of the cover index type. -/
  fintypeι : Fintype ι
  /-- Ambient standard chart `U_{i_α}` containing `D(g_α)`. -/
  chart : ι → Fin (n + 1)
  /-- Homogeneous polynomial whose dehomogenization defines `D(g_α) ⊆ U_{i_α}`. -/
  openDenomHomog : ι → HomogRing n
  /-- Each `openDenomHomog α` is homogeneous of some degree. -/
  openDenomHomog_homog : ∀ α, ∃ d : ℕ, (openDenomHomog α).IsHomogeneous d
  /-- The dehomogenized denominator `g_α` is nonzero on `U_{i_α}`. -/
  openDenom_ne : ∀ α, dehomog n (chart α) (openDenomHomog α) ≠ 0
  /-- Scheme-theoretic open cover condition on `Z = Proj(HomogRing n / I)`. -/
  cover_scheme : ∀ k : Fin (n + 1), ∃ N : ℕ,
    (MvPolynomial.X k : HomogRing n) ^ N ∈
      I ⊔ Ideal.span (Set.range fun α : ι =>
        MvPolynomial.X (chart α) * openDenomHomog α)
  /-- Set-theoretic open cover condition on closed points of `Z`. -/
  cover_points : ∀ pt : Fin (n + 1) → ℂ, pt ≠ 0 →
    (∀ f ∈ I, MvPolynomial.eval pt f = 0) →
    ∃ α : ι, pt (chart α) ≠ 0 ∧
      MvPolynomial.eval
        (fun k : AffineCoord n (chart α) => pt k.1 / pt (chart α))
        (dehomog n (chart α) (openDenomHomog α)) ≠ 0
  /-- Local generators projecting to a frame of `F* = (I_Z / I_Z²) / G*` on `D(g_α)`. -/
  xGen : ∀ α : ι, Fin p → AffineRing n (chart α)
  /-- Local generators forming a frame of `G* ⊆ I_Z / I_Z²` on `D(g_α)`. -/
  yGen : ∀ α : ι, Fin q → AffineRing n (chart α)
  /-- Each `xGen α m` is a nonzero polynomial. -/
  xGen_ne : ∀ α m, xGen α m ≠ 0
  /-- `(xGen α, yGen α)` generates the ideal of `Z` on `D(g_α)`. -/
  ideal_eq : ∀ α : ι,
    chartIdeal n (chart α) (dehomog n (chart α) (openDenomHomog α)) I =
      Ideal.span
        (Set.range (fun k : Fin p =>
          chartHom n (chart α) (dehomog n (chart α) (openDenomHomog α)) (xGen α k)) ∪
         Set.range (fun l : Fin q =>
          chartHom n (chart α) (dehomog n (chart α) (openDenomHomog α)) (yGen α l)))
  /-- Each affine chart `Z ∩ D(g_α)` is smooth over `ℂ`. -/
  smooth_chart : ∀ α : ι,
    Algebra.Smooth ℂ
      (chartSubalg n (chart α) (dehomog n (chart α) (openDenomHomog α)) ⧸
        chartIdeal n (chart α) (dehomog n (chart α) (openDenomHomog α)) I)
  /-- Full Jacobian rank `p + q` at every closed point of `Z ∩ D(g_α)`. -/
  jacobian_full_rank : ∀ (α : ι) (pt : AffineCoord n (chart α) → ℂ),
    MvPolynomial.eval pt (dehomog n (chart α) (openDenomHomog α)) ≠ 0 →
    (∀ f ∈ I.map (dehomog n (chart α)), MvPolynomial.eval pt f = 0) →
    LinearIndependent ℂ
      (fun idx : Fin p ⊕ Fin q => fun k : AffineCoord n (chart α) =>
        MvPolynomial.eval pt (MvPolynomial.pderiv k (Sum.elim (xGen α) (yGen α) idx)))
  /-- Global subbundle gluing: `G*_β ⊆ G*_α` inside `I_Z / I_Z²` on every overlap. -/
  subbundle_glue : ∀ α β : ι,
    let gα := dehomog n (chart α) (openDenomHomog α)
    let gβ := dehomog n (chart β) (openDenomHomog β)
    let Iαβ :=
      (chartIdeal n (chart α) gα I).map (Subalgebra.inclusion le_sup_left).toRingHom ⊔
      (chartIdeal n (chart β) gβ I).map (Subalgebra.inclusion le_sup_right).toRingHom
    Ideal.span
      (Set.range fun l : Fin q =>
        Subalgebra.inclusion le_sup_right (chartHom n (chart β) gβ (yGen β l))) ≤
    Ideal.span
      (Set.range fun l : Fin q =>
        Subalgebra.inclusion le_sup_left (chartHom n (chart α) gα (yGen α l))) ⊔ Iαβ ^ 2

/-- Dehomogenized open denominator `g_α` on chart `α`. -/
noncomputable def openDenom {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q) (α : d.ι) :
    AffineRing n (d.chart α) :=
  dehomog n (d.chart α) (d.openDenomHomog α)

/-- Coordinate `ℂ`-subalgebra of the standard affine blowup chart `W_{α,m} = D₊(S_m)` of
`X = Bl_Z(ℙ^n_ℂ)` over `D(g_α)` covering `Y = ℙ(F) ⊆ E`. -/
noncomputable def blowupAlg {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (α : d.ι) (m : Fin p) : Subalgebra ℂ (FuncField n) :=
  Algebra.adjoin ℂ
    ((chartSubalg n (d.chart α) (openDenom d α) : Set (FuncField n)) ∪
     Set.range (fun k : Fin p =>
       chartToFuncField n (d.chart α) (d.xGen α k) /
         chartToFuncField n (d.chart α) (d.xGen α m)) ∪
     Set.range (fun l : Fin q =>
       chartToFuncField n (d.chart α) (d.yGen α l) /
         chartToFuncField n (d.chart α) (d.xGen α m)))

/-- The local equation `x_{α,m}` of the exceptional divisor `E` on `W_{α,m}`. -/
noncomputable def xElem {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (α : d.ι) (m : Fin p) : blowupAlg d α m :=
  ⟨chartToFuncField n (d.chart α) (d.xGen α m),
    Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin (Or.inl ⟨d.xGen α m, rfl⟩))))⟩

/-- The blowup ratio `y_{α,l} / x_{α,m}` cutting out `Y = ℙ(F)` inside `E ∩ W_{α,m}`. -/
noncomputable def yRatio {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (α : d.ι) (m : Fin p) (l : Fin q) : blowupAlg d α m :=
  ⟨chartToFuncField n (d.chart α) (d.yGen α l) /
     chartToFuncField n (d.chart α) (d.xGen α m),
    Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩

/-- Ideal of the exceptional divisor `E` on the blowup chart `W_{α,m}`. -/
noncomputable def idealE {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (α : d.ι) (m : Fin p) : Ideal (blowupAlg d α m) :=
  Ideal.span {xElem d α m}

/-- Ideal of the projective subbundle `Y = ℙ(F)` on the blowup chart `W_{α,m}`. -/
noncomputable def idealY {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (α : d.ι) (m : Fin p) : Ideal (blowupAlg d α m) :=
  Ideal.span ({xElem d α m} ∪ Set.range (yRatio d α m))

/-- Coordinate ring of the overlap `W_c ∩ W_{c'}` in the separated integral variety `X`. -/
noncomputable def overlapAlg {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) : Subalgebra ℂ (FuncField n) :=
  blowupAlg d c.1 c.2 ⊔ blowupAlg d c'.1 c'.2

/-- Left inclusion `O_X(W_c) → O_X(W_c ∩ W_{c'})`. -/
noncomputable def overlapInl {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) : blowupAlg d c.1 c.2 →+* overlapAlg d c c' :=
  (Subalgebra.inclusion le_sup_left).toRingHom

/-- Right inclusion `O_X(W_{c'}) → O_X(W_c ∩ W_{c'})`. -/
noncomputable def overlapInr {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) : blowupAlg d c'.1 c'.2 →+* overlapAlg d c c' :=
  (Subalgebra.inclusion le_sup_right).toRingHom

/-- Ideal of `E` on the overlap `W_c ∩ W_{c'}`. -/
noncomputable def idealEOv {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) : Ideal (overlapAlg d c c') :=
  (idealE d c.1 c.2).map (overlapInl d c c') ⊔ (idealE d c'.1 c'.2).map (overlapInr d c c')

/-- Ideal of `Y` on the overlap `W_c ∩ W_{c'}`. -/
noncomputable def idealYOv {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) : Ideal (overlapAlg d c c') :=
  (idealY d c.1 c.2).map (overlapInl d c c') ⊔ (idealY d c'.1 c'.2).map (overlapInr d c c')

/-- Left restriction `O_Y(Y_c) → O_Y(Y_c ∩ Y_{c'})`. -/
noncomputable def resLeft {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) :
    (blowupAlg d c.1 c.2 ⧸ idealY d c.1 c.2) →+* (overlapAlg d c c' ⧸ idealYOv d c c') :=
  Ideal.quotientMap (idealYOv d c c') (overlapInl d c c')
    (le_trans Ideal.le_comap_map (Ideal.comap_mono le_sup_left))

/-- Right restriction `O_Y(Y_{c'}) → O_Y(Y_c ∩ Y_{c'})`. -/
noncomputable def resRight {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) :
    (blowupAlg d c'.1 c'.2 ⧸ idealY d c'.1 c'.2) →+* (overlapAlg d c c' ⧸ idealYOv d c c') :=
  Ideal.quotientMap (idealYOv d c c') (overlapInr d c c')
    (le_trans Ideal.le_comap_map (Ideal.comap_mono le_sup_right))

/-- Map `I_E(W_c) → I_E(W_c ∩ W_{c'})`. -/
noncomputable def mapIELeft {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (a : idealE d c.1 c.2) : idealEOv d c c' :=
  ⟨overlapInl d c c' a.1, Ideal.mem_sup_left (Ideal.mem_map_of_mem (overlapInl d c c') a.2)⟩

/-- Map `I_E(W_{c'}) → I_E(W_c ∩ W_{c'})`. -/
noncomputable def mapIERight {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (a : idealE d c'.1 c'.2) : idealEOv d c c' :=
  ⟨overlapInr d c c' a.1, Ideal.mem_sup_right (Ideal.mem_map_of_mem (overlapInr d c c') a.2)⟩

/-- Map `I_Y(W_c) → I_Y(W_c ∩ W_{c'})`. -/
noncomputable def mapIYLeft {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (b : idealY d c.1 c.2) : idealYOv d c c' :=
  ⟨overlapInl d c c' b.1, Ideal.mem_sup_left (Ideal.mem_map_of_mem (overlapInl d c c') b.2)⟩

/-- Map `I_Y(W_{c'}) → I_Y(W_c ∩ W_{c'})`. -/
noncomputable def mapIYRight {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q)
    (c c' : d.ι × Fin p) (b : idealY d c'.1 c'.2) : idealYOv d c c' :=
  ⟨overlapInr d c c' b.1, Ideal.mem_sup_right (Ideal.mem_map_of_mem (overlapInr d c c') b.2)⟩

/-- Sections of the normal bundle `N_{Y/X} = Hom_{O_Y}(I_Y / I_Y², O_Y) ≅ Hom_R(I_Y, R / I_Y)`. -/
abbrev NormalYX (R : Type*) [CommRing R] (IY : Ideal R) : Type _ :=
  IY →ₗ[R] (R ⧸ IY)

/-- Sections of `N_{E/X}|_Y = Hom_{O_Y}(I_E / (I_E · I_Y), O_Y) ≅ Hom_R(I_E, R / I_Y)`. -/
abbrev NormalEX (R : Type*) [CommRing R] (IE IY : Ideal R) : Type _ :=
  IE →ₗ[R] (R ⧸ IY)

/-- Canonical `O_Y`-linear (equivalently `R`-linear) projection `N_{Y/X} → N_{E/X}|_Y` in the
normal bundle sequence `0 → N_{Y/E} → N_{Y/X} → N_{E/X}|_Y → 0`. -/
noncomputable def normalProj (R : Type*) [CommRing R] (IE IY : Ideal R) (hle : IE ≤ IY) :
    NormalYX R IY →ₗ[R] NormalEX R IE IY :=
  { toFun := fun φ => φ.comp (Submodule.inclusion hle)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- An `O_Y`-linear (equivalently `R`-linear) section `N_{E/X}|_Y → N_{Y/X}` on an affine chart
`Spec(R)`. -/
structure NormalSection (R : Type*) [CommRing R] (IE IY : Ideal R) where
  /-- Underlying map on sections. -/
  toFun : NormalEX R IE IY → NormalYX R IY
  /-- Additivity. -/
  map_add : ∀ v₁ v₂, toFun (v₁ + v₂) = toFun v₁ + toFun v₂
  /-- `R`-linearity (identical to `O_Y`-linearity since `R ↠ R / I_Y` is surjective). -/
  map_smul : ∀ (r : R) (v : NormalEX R IE IY), toFun (r • v) = r • toFun v

/-- Predicate that a local section `s : N_{E/X}|_Y → N_{Y/X}` is a right inverse of
`normalProj`. -/
def IsLocalSplitting (R : Type*) [CommRing R] (IE IY : Ideal R) (hle : IE ≤ IY)
    (s : NormalSection R IE IY) : Prop :=
  ∀ v : NormalEX R IE IY, normalProj R IE IY hle (s.toFun v) = v

/-- Global `O_Y`-linear splitting of `0 → N_{Y/E} → N_{Y/X} → N_{E/X}|_Y → 0` on the blowup
cover `{Y_c}` of `Y = ℙ(F)`. Since `R_c ↠ R_c / I_{Y,c}` is surjective, `R_c`-linearity between
`O_Y(Y_c)`-modules is identical to `O_Y(Y_c)`-linearity. -/
def NormalSequenceSplits {n p q : ℕ} (d : SmoothSubvarietySubbundle n p q) : Prop :=
  ∃ s : ∀ c : d.ι × Fin p,
    NormalSection (blowupAlg d c.1 c.2) (idealE d c.1 c.2) (idealY d c.1 c.2),
    (∀ c : d.ι × Fin p,
      IsLocalSplitting (blowupAlg d c.1 c.2) (idealE d c.1 c.2) (idealY d c.1 c.2)
        (Ideal.span_mono Set.subset_union_left) (s c)) ∧
    (∀ (c c' : d.ι × Fin p)
      (v : NormalEX (blowupAlg d c.1 c.2) (idealE d c.1 c.2) (idealY d c.1 c.2))
      (v' : NormalEX (blowupAlg d c'.1 c'.2) (idealE d c'.1 c'.2) (idealY d c'.1 c'.2))
      (v_ov : NormalEX (overlapAlg d c c') (idealEOv d c c') (idealYOv d c c')),
      (∀ a, v_ov (mapIELeft d c c' a) = resLeft d c c' (v a)) →
      (∀ a', v_ov (mapIERight d c c' a') = resRight d c c' (v' a')) →
      ∃ w_ov : NormalYX (overlapAlg d c c') (idealYOv d c c'),
        (∀ b, w_ov (mapIYLeft d c c' b) = resLeft d c c' ((s c).toFun v b)) ∧
        (∀ b', w_ov (mapIYRight d c c' b') = resRight d c c' ((s c').toFun v' b')))

/-- Claim of MO 507056: for every smooth closed subvariety `Z ⊂ ℙ^n_ℂ` and every projective
subbundle `Y = ℙ(F) ⊆ E = ℙ(N_{Z/ℙ^n})` in the blowup `X = Bl_Z(ℙ^n_ℂ)`, the normal bundle
sequence `0 → N_{Y/E} → N_{Y/X} → N_{E/X}|_Y → 0` splits. -/
theorem main :
    ∀ (n p q : ℕ) (d : SmoothSubvarietySubbundle n p q), NormalSequenceSplits d := by
  sorry

end OMA.S_mo_507056
