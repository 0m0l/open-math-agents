import Mathlib

/-!
# Dyer–Lashof operations for more than 2 inputs
Source: https://mathoverflow.net/questions/327415

QUESTION. Over `𝔽₂ = ℤ/2`, let `𝒪` be a topological operad, `X` an `𝒪`-algebra and `C_*` singular
chains with `𝔽₂` coefficients. For a simplex `s` of `𝒪(r)/𝔖_r` choose a lift `s̃` to `𝒪(r)` (the
quotient map is a covering) and put
`Φ(s, a) = s̃ ⊗_r a^{⊗r} ∈ C_*(𝒪(r)) ⊗_{𝔽₂𝔖_r} C_*(X)^{⊗r}`, extended linearly in `s`.
For `r = 2` the asker can show
(5) if `c ∈ C_*(𝒪(r)/𝔖_r)` is a cycle and `a + a'` is a boundary, then `Φ(c,a) + Φ(c,a')` is a
    boundary,
and asks: "I was wondering if the last ingredient, namely (5), is only true for r = 2."
Here `a, a'` are cycles of the same degree: the map `Ψ` that (5) is meant to descend to `H_*(X)` is
defined on cycles of `C_*(X)`, and for chains that are not cycles (5) already fails for `r = 2`
(`Φ(c,a) + Φ(c,a')` need not even be a cycle).

ANSWER. No: (5) holds for every `r`. This is already in the literature: J. P. May, *A general
algebraic approach to Steenrod operations*, Lecture Notes in Math. 168 (1970), 153–231,
Lemma 1.1 (iv) (pp. 156–157): for `π ⊂ Σ_r`, a positive (= nonnegatively graded) `Λπ`-free complex
`V`, `v ∈ V` with `d(v ⊗ 1) = 0` in `V ⊗_π Λ`, and homologous cycles `a, b` of a complex `K`, the
cycles `v ⊗ a^r` and `v ⊗ b^r` of `V ⊗_π K^r` are homologous. Nobody on the MathOverflow page
(no answers; three comments suggesting to look at `r` a power of `2`) points this out.
The Lean statement below is the case `Λ = 𝔽₂`, `π = 𝔖_r`, proved here from scratch.

HOW THE LEAN STATEMENT ENCODES IT. Assertion (5) only involves the chain complexes
`C_*(𝒪(r))` (with its `𝔖_r`-action) and `C_*(X)`; the operad structure and the action map `μ` play
no role. The Lean statement is made for
* `A` : an arbitrary chain complex of `𝔽₂`-modules in degrees `≥ 0` (plays `C_*(X)`);
* `F` : an arbitrary chain complex in degrees `≥ 0` of `𝔽₂`-linear representations of
  `𝔖_r = Equiv.Perm (Fin r)` in which every `F_p` is a free `𝔽₂[𝔖_r]`-module
  (`F_p ≅ Rep.free`, i.e. `⨁_α 𝔽₂[𝔖_r]`) (plays `C_*(𝒪(r))`).
The specialization to the post, step by step:
1. `C_p(𝒪(r))` is the `𝔽₂`-vector space on the singular `p`-simplices `σ : Δ^p → 𝒪(r)`, and `g ∈ 𝔖_r`
   acts by `σ ↦ g ∘ σ`; the differential (alternating sum of faces) commutes with this action.
   Since `𝒪(r) → 𝒪(r)/𝔖_r` is a covering for the `𝔖_r`-action, the action on points is free, hence
   so is the action on singular simplices (`g ∘ σ = σ` forces `g` to fix the point `σ(e₀)`). So
   `C_p(𝒪(r))` is a free `𝔽₂[𝔖_r]`-module (a basis: one simplex in each orbit).
   The operad's `𝔖_r` acts on the right; we use the left action `g · σ = σ · g⁻¹`, which changes
   nothing below because `a^{⊗r}` is invariant.
2. Every simplex of `𝒪(r)/𝔖_r` lifts (`Δ^p` is simply connected) and its lifts form exactly one
   orbit (unique lifting), so `C_*(𝒪(r)/𝔖_r)` is the complex of coinvariants `C_*(𝒪(r))_{𝔖_r}`;
   a chain `c` of the quotient is the class of a chain `u` of `𝒪(r)` (the linear extension of the
   chosen lifts is one such `u`), and `c` is a cycle iff the class of `d u` in the coinvariants of
   `F_{p-1}` is zero (the hypothesis on `u`, written for every target degree `q`; `F.d p q = 0`
   unless `q + 1 = p`).
3. For a right module `M` and a left module `N`, `M ⊗_{𝔽₂[G]} N` is the space of coinvariants of
   `M ⊗_{𝔽₂} N` under the diagonal action (`Representation.Coinvariants`), as used for `balanced`.
4. The tensor power `A^{⊗r}`: in characteristic `2` the Koszul signs are `1`, so `𝔖_r` permutes the
   tensor factors (`permRep`, via `PiTensorProduct.reindex`) and the differential is
   `∑_t 1 ⊗ … ⊗ d ⊗ … ⊗ 1` (`powDiff`).
5. Total complexes. We put all degrees together: `⨁ n, A_n` with the map `sumDiff` that is `d` on
   each summand. The tensor product of complexes in total degree `N` is
   `⨁_{p+q=N} F_p ⊗ (A^{⊗r})_q`, and the sum over all `N` of these is exactly
   `(⨁ p, F_p) ⊗ (⨂_{Fin r} ⨁ n, A_n)` with the differential `d ⊗ 1 + 1 ⊗ d`; taking coinvariants
   gives `balanced F A` with differential `balancedDiff F A`. The element `Φ F A u a + Φ F A u a'`
   lies in total degree `N = p + r·n` and the differential maps total degree `M + 1` to total degree
   `M`, so it is the boundary of some element iff it is the boundary of an element of total degree
   `N + 1` (take that homogeneous component): the conclusion `∃ w, balancedDiff F A w = …` says
   exactly that it is a boundary in the graded complex.
6. `Φ F A u a = [u ⊗ a ⊗ ⋯ ⊗ a]`, the post's `Φ(c, a)` for `c` the class of `u`.
Hypotheses on `a, a' ∈ A_n`: both are cycles (`d a = 0`, `d a' = 0`, written for every target degree
`q`) and `a + a' = d b` for some `b ∈ A_{n+1}`. Every `r` is allowed (`r = 0, 1` are trivial cases);
the universes of `F` and `A` are arbitrary.
-/

namespace OMA.S_mo_327415

open CategoryTheory TensorProduct DirectSum

universe u v w

/-- The coefficient field `𝔽₂ = ℤ/2`. -/
abbrev K := ZMod 2

/-- Given modules `X n` (`n : ℕ`) and maps `d m : X (m+1) → X m`, the map on `⨁ n, X n` that is
`d m` on the summand `X (m+1)` and `0` on the summand `X 0`. -/
noncomputable def sumDiff (X : ℕ → Type w) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ m, X (m + 1) →ₗ[K] X m) : (⨁ n, X n) →ₗ[K] ⨁ n, X n :=
  DirectSum.toModule K ℕ _ fun n =>
    match n with
    | 0 => 0
    | m + 1 => DirectSum.lof K ℕ X m ∘ₗ d m

/-- The symmetric group `𝔖_r` acting on the `r`-th tensor power of `V` by permuting the factors:
`σ • (v₀ ⊗ ⋯ ⊗ v_{r-1})` has `v_{σ⁻¹ i}` in position `i`. -/
noncomputable def permRep (r : ℕ) (V : Type w) [AddCommGroup V] [Module K V] :
    Representation K (Equiv.Perm (Fin r)) (⨂[K] _ : Fin r, V) where
  toFun σ := (PiTensorProduct.reindex K (fun _ : Fin r => V) σ).toLinearMap
  map_one' := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    rfl
  map_mul' σ τ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
      Module.End.mul_apply]
    rfl

/-- The differential of the tensor power: `∑_t 1 ⊗ ⋯ ⊗ d ⊗ ⋯ ⊗ 1` (`d` in position `t`);
no signs are needed in characteristic `2`. -/
noncomputable def powDiff (r : ℕ) {V : Type w} [AddCommGroup V] [Module K V] (d : V →ₗ[K] V) :
    (⨂[K] _ : Fin r, V) →ₗ[K] ⨂[K] _ : Fin r, V :=
  ∑ t : Fin r, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) t d)

variable {r : ℕ}

/-- The representation of `𝔖_r` on `(⨁ p, F_p) ⊗ (⨂_{Fin r} ⨁ n, A_n)` (diagonal action). -/
noncomputable abbrev balancedRep (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
    (A : ChainComplex (ModuleCat.{u} K) ℕ) :=
  (Representation.directSum fun p => (F.X p).ρ).tprod (permRep r (⨁ n, A.X n))

/-- The total differential `d ⊗ 1 + 1 ⊗ d` of `(⨁ p, F_p) ⊗ (⨂_{Fin r} ⨁ n, A_n)`. -/
noncomputable def preDiff (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
    (A : ChainComplex (ModuleCat.{u} K) ℕ) :
    (⨁ p, F.X p) ⊗[K] (⨂[K] _ : Fin r, ⨁ n, A.X n) →ₗ[K]
      (⨁ p, F.X p) ⊗[K] (⨂[K] _ : Fin r, ⨁ n, A.X n) :=
  TensorProduct.map (sumDiff (fun p => F.X p) fun m => (F.d (m + 1) m).hom.toLinearMap)
      LinearMap.id +
    TensorProduct.map LinearMap.id (powDiff r (sumDiff (fun n => A.X n) fun m => (A.d (m + 1) m).hom))

/-- The complex `C_*(𝒪(r)) ⊗_{𝔽₂𝔖_r} C_*(X)^{⊗r}` of the post, all degrees together: the
coinvariants of `(⨁ p, F_p) ⊗ (⨂_{Fin r} ⨁ n, A_n)`. -/
abbrev balanced (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
    (A : ChainComplex (ModuleCat.{u} K) ℕ) :=
  (balancedRep F A).Coinvariants

/-- The differential of `balanced F A`, induced by `preDiff` (which commutes with the action of
`𝔖_r`, as checked in the proof term). -/
noncomputable def balancedDiff (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
    (A : ChainComplex (ModuleCat.{u} K) ℕ) : balanced F A →ₗ[K] balanced F A :=
  Representation.Coinvariants.map (balancedRep F A) (balancedRep F A)
    ⟨preDiff F A, fun g => by
      have h1 : sumDiff (fun p => F.X p) (fun m => (F.d (m + 1) m).hom.toLinearMap) ∘ₗ
          Representation.directSum (fun p => (F.X p).ρ) g =
          Representation.directSum (fun p => (F.X p).ρ) g ∘ₗ
          sumDiff (fun p => F.X p) (fun m => (F.d (m + 1) m).hom.toLinearMap) := by
        apply DirectSum.linearMap_ext
        intro p
        apply LinearMap.ext
        intro x
        rcases p with _ | m
        · simp [sumDiff]
        · simp [sumDiff, Rep.hom_comm_apply]
      have h2 : ∀ (V : Type u) [AddCommGroup V] [Module K V] (d : V →ₗ[K] V),
          powDiff r d ∘ₗ permRep r V g = permRep r V g ∘ₗ powDiff r d := by
        intro V _ _ d
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro f
        simp only [powDiff, permRep, LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
          Function.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe,
          PiTensorProduct.reindex_tprod, LinearMap.sum_apply, PiTensorProduct.map_tprod, map_sum]
        refine Fintype.sum_equiv g.symm _ _ ?_
        intro t
        congr 1
        funext i
        by_cases h : i = t
        · subst h; simp
        · have h' : g.symm i ≠ g.symm t := fun e => h (g.symm.injective e)
          simp only [Function.update_of_ne h, Function.update_of_ne h']
      simp only [preDiff, balancedRep, Representation.tprod_apply, LinearMap.add_comp,
        LinearMap.comp_add, ← TensorProduct.map_comp, h1, h2, LinearMap.id_comp,
        LinearMap.comp_id]⟩

/-- The post's `Φ(c, a) = c̃ ⊗ a^{⊗r}` for `u ∈ F_p` a lift of `c` and `a ∈ A_n`. -/
noncomputable def Φ (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
    (A : ChainComplex (ModuleCat.{u} K) ℕ) {p n : ℕ} (u : F.X p) (a : A.X n) : balanced F A :=
  Representation.Coinvariants.mk (balancedRep F A)
    (DirectSum.lof K ℕ (fun i => F.X i) p u ⊗ₜ[K]
      PiTensorProduct.tprod K fun _ : Fin r => DirectSum.lof K ℕ (fun i => A.X i) n a)

/-- Assertion (5) of the post holds for every `r`. -/
theorem main :
    ∀ (r : ℕ) (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ),
      (∀ p, ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Equiv.Perm (Fin r)) α)) →
      ∀ (A : ChainComplex (ModuleCat.{u} K) ℕ) (p n : ℕ) (u : F.X p),
      (∀ q, Representation.Coinvariants.mk (F.X q).ρ ((F.d p q).hom u) = 0) →
      ∀ (a a' : A.X n), (∀ q, (A.d n q).hom a = 0) → (∀ q, (A.d n q).hom a' = 0) →
      (∃ b : A.X (n + 1), (A.d (n + 1) n).hom b = a + a') →
      ∃ w : balanced F A, balancedDiff F A w = Φ F A u a + Φ F A u a' := by
  sorry

end OMA.S_mo_327415
