import Mathlib

/-!
MathOverflow 244249
Source: https://mathoverflow.net/questions/244249/thom-form-of-holomorphic-bundle-over-kaehler-manifolds-orbifolds
Credit: @asieke

Asserted answer: yes, over every complex manifold and every complex orbifold (no Kaehler
hypothesis). There is a Thom form of pure type `(m, m)` with compact vertical support. Separately,
the Mathai-Quillen form of the Chern connection of a Hermitian metric is of pure type `(m, m)`, and
it is a Thom form in the rapidly decreasing sense: closed, of fibre integral one, and rapidly
decreasing along the fibres.
-/

open scoped Manifold ContDiff Bundle ComplexConjugate
open Bundle

noncomputable section

namespace OMA.S_mo_244249

/-- Complex valued differential `k`-forms (not assumed continuous) on a manifold `Y` with
complex model `I`. They are alternating over the reals. -/
abbrev Form {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace H]
    (I : ModelWithCorners ℂ V H) (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] (k : ℕ) :=
  ∀ p : Y, (TangentSpace I p) [⋀^Fin k]→L[ℝ] ℂ

section Forms

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace H]
  {I : ModelWithCorners ℂ V H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {k : ℕ}

/-- The coordinate expression of a form in a chart: its pullback by the inverse chart. -/
def Form.inChart (Θ : Form I Y k) (e : OpenPartialHomeomorph Y H) (y : V) : V [⋀^Fin k]→L[ℝ] ℂ :=
  (Θ ((e.extend I).symm y)).compContinuousLinearMap
    ((mfderivWithin 𝓘(ℂ, V) I (e.extend I).symm (Set.range I) y).restrictScalars ℝ)

/-- Real smoothness, tested in all charts of the atlas. -/
def Form.IsSmooth (Θ : Form I Y k) : Prop :=
  ∀ e ∈ atlas H Y, ContDiffOn ℝ ∞ (Θ.inChart e) (e.extend I).target

/-- `dΘ = 0`, tested in all charts of the atlas. -/
def Form.IsClosed (Θ : Form I Y k) : Prop :=
  ∀ e ∈ atlas H Y, ∀ y ∈ (e.extend I).target, extDeriv (Θ.inChart e) y = 0

/-- Pure bidegree `(p, q)`: simultaneous multiplication of all arguments by a complex scalar `c`
multiplies the value by `c ^ p * conj c ^ q`. -/
def Form.IsOfType (Θ : Form I Y k) (p q : ℕ) : Prop :=
  ∀ (x : Y) (c : ℂ) (w : Fin k → TangentSpace I x),
    Θ x (fun i => c • w i) = c ^ p * conj c ^ q * Θ x w

end Forms

/-! ## Local formulas, on `B × F` -/

section Local

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Rapid decrease along the fibres `F`, locally uniformly over `S ⊆ B`, for a function and all
its real derivatives. -/
def RapidlyDecreasingOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : B × F → W) (S : Set B) : Prop :=
  ∀ N ⊆ S, IsCompact N → ∀ n l : ℕ, ∃ C : ℝ, ∀ y ∈ N, ∀ v : F,
    ‖v‖ ^ l * ‖iteratedFDeriv ℝ n f (y, v)‖ ≤ C

/-- The `(1, 0)` part of the real differential of a function on `B`. -/
def del (f : B → ℂ) (y u : B) : ℂ :=
  (fderiv ℝ f y u - Complex.I * fderiv ℝ f y (Complex.I • u)) / 2

/-- Chern connection matrix `G⁻¹ ∂G` of a Gram matrix `G` in a holomorphic frame. -/
def conn {m : ℕ} (G : B → Matrix (Fin m) (Fin m) ℂ) (y u : B) : Matrix (Fin m) (Fin m) ℂ :=
  (G y)⁻¹ * Matrix.of fun i j => del (fun y' => G y' i j) y u

/-- Curvature matrix `dA + A ∧ A`. -/
def curv {m : ℕ} (G : B → Matrix (Fin m) (Fin m) ℂ) (y u u' : B) : Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.of fun i j => fderiv ℝ (fun y' => conn G y' u' i j) y u
    - fderiv ℝ (fun y' => conn G y' u i j) y u')
  + (conn G y u * conn G y u' - conn G y u' * conn G y u)

variable [FiniteDimensional ℂ F]
  (G : B → Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ)

/-- Covariant derivative `dv + A v` of the tautological section at `q = (y, v)`, in the
direction `w`. -/
def nablaTaut (q w : B × F) (i : Fin (Module.finrank ℂ F)) : ℂ :=
  (Module.finBasis ℂ F).repr w.2 i
    + ∑ j, conn G q.1 w.1 i j * (Module.finBasis ℂ F).repr q.2 j

/-- The metric dual `h(∇v, ·)` of the previous one-form. -/
def nablaTautDual (q w : B × F) (j : Fin (Module.finrank ℂ F)) : ℂ :=
  ∑ k, conj (nablaTaut G q w k) * G q.1 k j

/-- Entry `(i, j)` of either `∇v ∧ h(∇v, ·)` or the curvature, a scalar two-form. -/
def entry (q : B × F) (s : Prop) [Decidable s] (i j : Fin (Module.finrank ℂ F)) (w w' : B × F) : ℂ :=
  if s then nablaTaut G q w i * nablaTautDual G q w' j
      - nablaTaut G q w' i * nablaTautDual G q w j
  else curv G q.1 w.1 w'.1 i j

/-- The Mathai-Quillen form of the Chern connection at `q = (y, v)`, in a holomorphic frame with
Gram matrix `G`, where `ρ` is the squared norm `|v|²`, and with its Berezin integral expanded:
`(i / 2π) ^ r * exp (-|v|²) * ∑ₖ (1 / k!) [sᵏ] det (Ω + s ∇v ∧ h(∇v, ·))`,
where a product of `r` two-forms is evaluated by antisymmetrization, with factor `2⁻ʳ`. -/
def localMathaiQuillen (ρ : ℝ) (q : B × F) (w : Fin ((Module.finrank ℂ F) * 2) → B × F) : ℂ :=
  (Complex.I / (2 * Real.pi)) ^ (Module.finrank ℂ F) * Real.exp (-ρ) *
    ∑ S : Finset (Fin (Module.finrank ℂ F)), ((S.card.factorial : ℂ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ F)), (Equiv.Perm.sign σ : ℤ) *
        ((2 ^ (Module.finrank ℂ F) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin ((Module.finrank ℂ F) * 2)), (Equiv.Perm.sign τ : ℤ) *
          ∏ j, entry G q (j ∈ S) (σ j) j
            (w (τ (finProdFinEquiv (j, 0)))) (w (τ (finProdFinEquiv (j, 1)))))

end Local

/-! ## Manifolds -/

section Manifolds

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
  (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- The model of the total space. -/
abbrev J (B F : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ModelWithCorners ℂ (B × F) (ModelProd B F) := 𝓘(ℂ, B).prod 𝓘(ℂ, F)

variable (F) in
/-- The vertical tangent vector at `v` in the direction `w`, both in the same fibre. -/
def vertical {x : X} (v w : E x) : TangentSpace (J B F) (⟨x, v⟩ : TotalSpace F E) :=
  mfderiv 𝓘(ℂ, ℂ) (J B F) (fun t : ℂ => (⟨x, v + t • w⟩ : TotalSpace F E)) 0 (1 : ℂ)

variable {E}

/-- The integral of a form of top fibre degree over the fibre at `x`, for the complex orientation,
in the coordinates `z ↦ ∑ z i • b i`: the form is evaluated on
`b 0, i b 0, b 1, i b 1, ...`. -/
def Form.fibreIntegral {m : ℕ} (Θ : Form (J B F) (TotalSpace F E) (m * 2)) {x : X}
    (b : Module.Basis (Fin m) ℂ (E x)) : ℂ :=
  ∫ z : Fin m → ℂ, Θ ⟨x, ∑ i, z i • b i⟩ fun k =>
    vertical F E (∑ i, z i • b i)
      ((if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
        b (finProdFinEquiv.symm k).1)

/-- Closed smooth forms whose integral over every fibre is one. -/
structure Form.IsNormalizedClosed {m : ℕ} (Θ : Form (J B F) (TotalSpace F E) (m * 2)) : Prop where
  smooth : Θ.IsSmooth
  closed : Θ.IsClosed
  integral : ∀ (x : X) (b : Module.Basis (Fin m) ℂ (E x)), Θ.fibreIntegral b = 1

/-- Thom forms with compact vertical support. -/
structure Form.IsThom {m : ℕ} (Θ : Form (J B F) (TotalSpace F E) (m * 2)) : Prop
    extends Θ.IsNormalizedClosed where
  support : ∀ K : Set X, IsCompact K → ∃ L : Set (TotalSpace F E), IsCompact L ∧
    ∀ p : TotalSpace F E, p.proj ∈ K → p ∉ L → Θ p = 0

/-- Rapid decrease along the fibres, in all charts of the atlas of the total space, locally
uniformly over the base and with all derivatives. -/
def Form.IsRapidlyDecreasing {k : ℕ} (Θ : Form (J B F) (TotalSpace F E) k) : Prop :=
  ∀ e ∈ atlas (ModelProd B F) (TotalSpace F E),
    RapidlyDecreasingOn (Θ.inChart e) {y : B | ∀ v : F, (y, v) ∈ (e.extend (J B F)).target}

/-- Thom forms in the rapidly decreasing sense, the convention for the Mathai-Quillen form: closed
smooth forms of fibre integral one which decrease rapidly along the fibres. Compact vertical
support is not required; that is the other convention, `Form.IsThom`. -/
structure Form.IsRapidThom {m : ℕ} (Θ : Form (J B F) (TotalSpace F E) (m * 2)) : Prop
    extends Θ.IsNormalizedClosed where
  rapid : Θ.IsRapidlyDecreasing

variable (B F E) in
/-- Smooth Hermitian metrics, conjugate linear in the first variable. -/
structure HermitianMetric where
  toFun : ∀ x, E x →ₗ⋆[ℂ] E x →ₗ[ℂ] ℂ
  symm : ∀ x v w, conj (toFun x v w) = toFun x w v
  pos : ∀ x v, v ≠ 0 → 0 < (toFun x v v).re
  smooth : ∀ (x₀ : X) (v w : F),
    ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, ℂ) ∞
      (fun x => toFun x ((trivializationAt F E x₀).symm x v) ((trivializationAt F E x₀).symm x w))
      (trivializationAt F E x₀).baseSet

variable [FiniteDimensional ℂ F] (h : HermitianMetric B F E)

/-- Gram matrix of the metric in the holomorphic frame given by the preferred trivialization
at `x₀`, in the preferred chart at `x₀`. -/
def gram (x₀ : X) (y : B) : Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ := fun i j =>
  let x := (chartAt B x₀).symm y
  h.toFun x ((trivializationAt F E x₀).symm x (Module.finBasis ℂ F i))
    ((trivializationAt F E x₀).symm x (Module.finBasis ℂ F j))

/-- The Mathai-Quillen form of the Chern connection of a Hermitian metric, at the point `p` of the
total space, computed in the preferred chart and trivialization at the base point of `p`. -/
def mathaiQuillen (p : TotalSpace F E) (w : Fin ((Module.finrank ℂ F) * 2) → B × F) : ℂ :=
  localMathaiQuillen (gram h p.proj) (h.toFun p.proj p.2 p.2).re
    (chartAt B p.proj p.proj, (trivializationAt F E p.proj p).2) w

end Manifolds

/-! ## Orbifolds -/

section Orbifolds

/-- The charts of a complex orbifold on the space `Y`, modelled on `V`; the groupoid of arrows is
added in `Orbifold` below. Chart `i` is an open set `dom i ⊆ V`
with a biholomorphic action of the finite group `Γ i`, and a map `chart i` which induces a
homeomorphism from the quotient `dom i / Γ i` onto an open subset of `Y`: it is continuous and open,
and its fibres are the orbits. The transition maps are local biholomorphisms over `Y`; they include
the group elements, and they join any two points of charts which have the same image in `Y`.
The actions are not required to be effective. -/
structure OrbifoldAtlas {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
    (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y] where
  dom : ι → Set V
  isOpen_dom : ∀ i, IsOpen (dom i)
  chart : ι → V → Y
  continuousOn_chart : ∀ i, ContinuousOn (chart i) (dom i)
  isOpen_image : ∀ i, ∀ W ⊆ dom i, IsOpen W → IsOpen (chart i '' W)
  cover : ∀ y, ∃ i, ∃ x ∈ dom i, chart i x = y
  act : ∀ i, Γ i → OpenPartialHomeomorph V V
  act_source : ∀ i γ, (act i γ).source = dom i
  act_target : ∀ i γ, (act i γ).target = dom i
  act_one : ∀ i, ∀ x ∈ dom i, act i 1 x = x
  act_mul : ∀ i γ δ, ∀ x ∈ dom i, act i (γ * δ) x = act i γ (act i δ x)
  chart_eq_iff : ∀ i, ∀ x ∈ dom i, ∀ x' ∈ dom i, chart i x = chart i x' ↔ ∃ γ, act i γ x = x'
  trans : ι → ι → Set (OpenPartialHomeomorph V V)
  trans_holomorphic : ∀ i j, ∀ ψ ∈ trans i j,
    ContDiffOn ℂ ω ψ ψ.source ∧ ContDiffOn ℂ ω ψ.symm ψ.target
  trans_subset : ∀ i j, ∀ ψ ∈ trans i j, ψ.source ⊆ dom i ∧ ψ.target ⊆ dom j
  trans_chart : ∀ i j, ∀ ψ ∈ trans i j, ∀ x ∈ ψ.source, chart j (ψ x) = chart i x
  act_mem : ∀ i γ, act i γ ∈ trans i i
  exists_trans : ∀ i j, ∀ x ∈ dom i, ∀ x' ∈ dom j, chart i x = chart j x' →
    ∃ ψ ∈ trans i j, x ∈ ψ.source ∧ ψ x = x'

variable {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]

/-- A proper etale Hausdorff groupoid of arrows over the charts of `O`, with orbit space `Y`.
`A i j` is the space of all arrows from points of chart `i` to points of chart `j`, and
`comp i j k b a` is `b` after `a`. Over one chart the groupoid is the translation groupoid of the
local group, `grp i γ x` being the arrow `γ : x → γ x`; so isotropy groups are full stabilizers,
including elements acting trivially. The transition maps in `O.trans` are the maps `target ∘ s` of
continuous local sections `s` of the source map, and there is one through every arrow. Since they
are biholomorphic, this is a complex etale groupoid (all structure maps are then holomorphic). -/
structure OrbifoldAtlas.Groupoid {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] (O : OrbifoldAtlas Γ V Y) (A : ι → ι → Type*)
    [∀ i j, TopologicalSpace (A i j)] where
  t2 : ∀ i j, T2Space (A i j)
  src : ∀ i j, A i j → V
  tgt : ∀ i j, A i j → V
  src_mem : ∀ i j a, src i j a ∈ O.dom i
  tgt_mem : ∀ i j a, tgt i j a ∈ O.dom j
  src_etale : ∀ i j, IsLocalHomeomorph (src i j)
  tgt_etale : ∀ i j, IsLocalHomeomorph (tgt i j)
  proper : ∀ i j, ∀ K ⊆ O.dom i ×ˢ O.dom j, IsCompact K →
    IsCompact ((fun a => (src i j a, tgt i j a)) ⁻¹' K)
  unit : ∀ i, O.dom i → A i i
  continuous_unit : ∀ i, Continuous (unit i)
  src_unit : ∀ i x, src i i (unit i x) = x
  tgt_unit : ∀ i x, tgt i i (unit i x) = x
  inv : ∀ i j, A i j → A j i
  continuous_inv : ∀ i j, Continuous (inv i j)
  src_inv : ∀ i j a, src j i (inv i j a) = tgt i j a
  tgt_inv : ∀ i j a, tgt j i (inv i j a) = src i j a
  comp : ∀ i j k (b : A j k) (a : A i j), src j k b = tgt i j a → A i k
  continuous_comp : ∀ i j k, Continuous
    fun p : {p : A j k × A i j // src j k p.1 = tgt i j p.2} => comp i j k p.1.1 p.1.2 p.2
  src_comp : ∀ i j k b a h, src i k (comp i j k b a h) = src i j a
  tgt_comp : ∀ i j k b a h, tgt i k (comp i j k b a h) = tgt j k b
  comp_unit : ∀ i j a h, comp i i j a (unit i ⟨src i j a, src_mem i j a⟩) h = a
  unit_comp : ∀ i j a h, comp i j j (unit j ⟨tgt i j a, tgt_mem i j a⟩) a h = a
  inv_comp : ∀ i j a h, comp i j i (inv i j a) a h = unit i ⟨src i j a, src_mem i j a⟩
  comp_inv : ∀ i j a h, comp j i j a (inv i j a) h = unit j ⟨tgt i j a, tgt_mem i j a⟩
  assoc : ∀ i j k l (c : A k l) (b : A j k) (a : A i j) h₁ h₂ h₃ h₄,
    comp i j l (comp j k l c b h₁) a h₂ = comp i k l c (comp i j k b a h₃) h₄
  chart_eq_iff_arrow : ∀ i j, ∀ x ∈ O.dom i, ∀ x' ∈ O.dom j,
    O.chart i x = O.chart j x' ↔ ∃ a, src i j a = x ∧ tgt i j a = x'
  grp : ∀ i, Γ i → O.dom i → A i i
  continuous_grp : ∀ i γ, Continuous (grp i γ)
  grp_bijective : ∀ i, Function.Bijective fun p : Γ i × O.dom i => grp i p.1 p.2
  src_grp : ∀ i γ x, src i i (grp i γ x) = x
  tgt_grp : ∀ i γ x, tgt i i (grp i γ x) = O.act i γ x
  grp_mul : ∀ i γ δ (x y : O.dom i) h, (y : V) = O.act i δ x →
    comp i i i (grp i γ y) (grp i δ x) h = grp i (γ * δ) x
  trans_section : ∀ i j, ∀ ψ ∈ O.trans i j, ∃ s : ψ.source → A i j, Continuous s ∧
    ∀ x, src i j (s x) = x ∧ tgt i j (s x) = ψ x
  section_trans : ∀ i j (a : A i j), ∃ ψ ∈ O.trans i j, ∃ s : ψ.source → A i j, Continuous s ∧
    (∀ x, src i j (s x) = x ∧ tgt i j (s x) = ψ x) ∧ ∃ x, s x = a

/-- A complex orbifold with underlying space `Y`, not necessarily effective: a proper etale
complex groupoid with orbit space `Y`, presented by orbifold charts `dom i / Γ i`. -/
structure Orbifold {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
    (A : ι → ι → Type*) [∀ i j, TopologicalSpace (A i j)]
    (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y]
    extends OrbifoldAtlas Γ V Y where
  groupoid : toOrbifoldAtlas.Groupoid A

namespace OrbifoldAtlas

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y]

/-- A complex valued differential `k`-form on an orbifold: a form on every chart, compatible with
the pullback by every transition map. -/
structure Form (O : OrbifoldAtlas Γ V Y) (k : ℕ) where
  toFun : ι → V → V [⋀^Fin k]→L[ℝ] ℂ
  compat : ∀ i j, ∀ ψ ∈ O.trans i j, ∀ x ∈ ψ.source,
    (toFun j (ψ x)).compContinuousLinearMap ((fderiv ℂ ψ x).restrictScalars ℝ) = toFun i x

variable {O : OrbifoldAtlas Γ V Y} {k : ℕ}

/-- Real smoothness on every chart. -/
def Form.IsSmooth (Θ : O.Form k) : Prop := ∀ i, ContDiffOn ℝ ∞ (Θ.toFun i) (O.dom i)

/-- `dΘ = 0` on every chart. -/
def Form.IsClosed (Θ : O.Form k) : Prop := ∀ i, ∀ x ∈ O.dom i, extDeriv (Θ.toFun i) x = 0

/-- Pure bidegree `(p, q)` on every chart. -/
def Form.IsOfType (Θ : O.Form k) (p q : ℕ) : Prop :=
  ∀ i, ∀ x ∈ O.dom i, ∀ (c : ℂ) (w : Fin k → V),
    Θ.toFun i x (fun a => c • w a) = c ^ p * conj c ^ q * Θ.toFun i x w

end OrbifoldAtlas

variable {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace T]

/-- `Ψ` is a fibrewise complex linear lift of `ψ` to the product with `F`. -/
def IsLinearLift (ψ : OpenPartialHomeomorph B B) (Ψ : OpenPartialHomeomorph (B × F) (B × F)) : Prop :=
  Ψ.source = ψ.source ×ˢ Set.univ ∧
    ∃ g : B → F ≃L[ℂ] F, ∀ x ∈ ψ.source, ∀ v, Ψ (x, v) = (ψ x, g x v)

/-- The charts of a holomorphic orbifold vector bundle with fibre `F` over `X`, trivial over each
chart: the total space `T` has charts `dom i × F` and the same local groups, and its group actions
and transition maps are fibrewise linear lifts of those of `X`. The compatibility with the
groupoid of arrows of `X` is added in `OrbiBundle` below. -/
structure OrbiBundleAtlas (O : OrbifoldAtlas Γ B X) (F T : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace T] where
  total : OrbifoldAtlas Γ (B × F) T
  proj : T → X
  dom_eq : ∀ i, total.dom i = O.dom i ×ˢ Set.univ
  proj_chart : ∀ i, ∀ p ∈ total.dom i, proj (total.chart i p) = O.chart i p.1
  full : ∀ i e, proj e ∈ O.chart i '' O.dom i → e ∈ total.chart i '' total.dom i
  act_lift : ∀ i γ, IsLinearLift (O.act i γ) (total.act i γ)
  trans_lift : ∀ i j, ∀ Ψ ∈ total.trans i j, ∃ ψ ∈ O.trans i j, IsLinearLift ψ Ψ

/-- A holomorphic vector bundle with fibre `F` over the orbifold `O`, trivial over each chart: a
holomorphic linear representation `lin` of the groupoid of `O` on `F` (in particular the isotropy
groups act linearly on the fibres, compatibly with all arrows between charts), together with the
total space `T`, which is the orbifold of the action groupoid. Its arrows from chart `i` to chart
`j` are `A i j × F`, where `(a, v)` goes from `(src a, v)` to `(tgt a, lin a v)`. -/
structure OrbiBundle {A : ι → ι → Type*} [∀ i j, TopologicalSpace (A i j)]
    (O : Orbifold Γ A B X) (F T : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace T] extends OrbiBundleAtlas O.toOrbifoldAtlas F T where
  lin : ∀ i j, A i j → F ≃L[ℂ] F
  lin_unit : ∀ i x v, lin i i (O.groupoid.unit i x) v = v
  lin_comp : ∀ i j k b a h v,
    lin i k (O.groupoid.comp i j k b a h) v = lin j k b (lin i j a v)
  lin_holomorphic : ∀ i j (e : OpenPartialHomeomorph (A i j) B),
    (∀ a ∈ e.source, e a = O.groupoid.src i j a) →
    ContDiffOn ℂ ω (fun x => (lin i j (e.symm x) : F →L[ℂ] F)) e.target
  totalGroupoid : total.Groupoid fun i j => A i j × F
  src_total : ∀ i j a v, totalGroupoid.src i j (a, v) = (O.groupoid.src i j a, v)
  tgt_total : ∀ i j a v, totalGroupoid.tgt i j (a, v) = (O.groupoid.tgt i j a, lin i j a v)
  unit_total : ∀ i (x : O.dom i) v h,
    totalGroupoid.unit i ⟨((x : B), v), h⟩ = (O.groupoid.unit i x, v)
  inv_total : ∀ i j a v, totalGroupoid.inv i j (a, v) = (O.groupoid.inv i j a, lin i j a v)
  comp_total : ∀ i j k b a v h h',
    totalGroupoid.comp i j k (b, lin i j a v) (a, v) h' = (O.groupoid.comp i j k b a h, v)
  grp_total : ∀ i γ (x : O.dom i) v h,
    totalGroupoid.grp i γ ⟨((x : B), v), h⟩ = (O.groupoid.grp i γ x, v)

namespace OrbiBundleAtlas

variable {O : OrbifoldAtlas Γ B X} {E : OrbiBundleAtlas O F T}

/-- The integral of a form of top fibre degree over the fibre `F` of the chart `dom i × F` at
`y ∈ dom i`, for the complex orientation, in the coordinates `z ↦ ∑ z a • b a`. This is
integration along the fibres in the orbifold sense; it is not divided by the order of a group. -/
def fibreIntegral {m : ℕ} (Θ : E.total.Form (m * 2)) (i : ι) (y : B)
    (b : Module.Basis (Fin m) ℂ F) : ℂ :=
  ∫ z : Fin m → ℂ, Θ.toFun i (y, ∑ a, z a • b a) fun k =>
    (0, (if (finProdFinEquiv.symm k).2 = 0 then (1 : ℂ) else Complex.I) •
      b (finProdFinEquiv.symm k).1)

/-- Closed smooth forms whose integral over every fibre is one. -/
structure IsNormalizedClosed {m : ℕ} (Θ : E.total.Form (m * 2)) : Prop where
  smooth : Θ.IsSmooth
  closed : Θ.IsClosed
  integral : ∀ i, ∀ y ∈ O.dom i, ∀ b : Module.Basis (Fin m) ℂ F, fibreIntegral Θ i y b = 1

/-- Thom forms with compact vertical support in the total space of the orbifold bundle. -/
structure IsThom {m : ℕ} (Θ : E.total.Form (m * 2)) : Prop extends IsNormalizedClosed Θ where
  support : ∀ K : Set X, IsCompact K → ∃ L : Set T, IsCompact L ∧
    ∀ i, ∀ p ∈ E.total.dom i, O.chart i p.1 ∈ K → E.total.chart i p ∉ L → Θ.toFun i p = 0

/-- Rapid decrease along the fibres on every chart. -/
def IsRapidlyDecreasing {k : ℕ} (Θ : E.total.Form k) : Prop :=
  ∀ i, RapidlyDecreasingOn (Θ.toFun i) (O.dom i)

/-- Thom forms in the rapidly decreasing sense on an orbifold bundle, the convention for the
Mathai-Quillen form. Compact vertical support is not required; that is `IsThom`. -/
structure IsRapidThom {m : ℕ} (Θ : E.total.Form (m * 2)) : Prop extends IsNormalizedClosed Θ where
  rapid : IsRapidlyDecreasing Θ

variable (E) in
/-- Smooth Hermitian metrics on an orbifold bundle, conjugate linear in the first variable: a
metric on every chart, preserved by every transition map. -/
structure HermitianMetric where
  toFun : ι → B → F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ
  symm : ∀ i, ∀ y ∈ O.dom i, ∀ v w, conj (toFun i y v w) = toFun i y w v
  pos : ∀ i, ∀ y ∈ O.dom i, ∀ v, v ≠ 0 → 0 < (toFun i y v v).re
  smooth : ∀ i v w, ContDiffOn ℝ ∞ (fun y => toFun i y v w) (O.dom i)
  compat : ∀ i j, ∀ Ψ ∈ E.total.trans i j, ∀ y v w, (y, v) ∈ Ψ.source →
    toFun j (Ψ (y, v)).1 (Ψ (y, v)).2 (Ψ (y, w)).2 = toFun i y v w

variable [FiniteDimensional ℂ F]

/-- Gram matrix of the metric on the chart `i`. -/
def HermitianMetric.gram (h : HermitianMetric E) (i : ι) (y : B) :
    Matrix (Fin (Module.finrank ℂ F)) (Fin (Module.finrank ℂ F)) ℂ := fun a b =>
  h.toFun i y (Module.finBasis ℂ F a) (Module.finBasis ℂ F b)

/-- The Mathai-Quillen form of the Chern connection of a Hermitian metric, on the chart `i`. -/
def HermitianMetric.mathaiQuillen (h : HermitianMetric E) (i : ι) (p : B × F)
    (w : Fin ((Module.finrank ℂ F) * 2) → B × F) : ℂ :=
  localMathaiQuillen (h.gram i) (h.toFun i p.1 p.2 p.2).re p w

end OrbiBundleAtlas

end Orbifolds

/-- The questions of the source, for a holomorphic vector bundle `E` of rank `m` over `X`. The first
half of the statement is for (Hausdorff, sigma-compact, finite dimensional) complex manifolds `X`,
the second half for (Hausdorff, sigma-compact, finite dimensional) complex orbifolds, effective or
not, with forms on the orbifold `E`. An orbifold is a proper etale complex groupoid presented by
orbifold charts, and a bundle is a holomorphic linear representation of this groupoid. Rank zero is
included. There is no Kaehler hypothesis; this answers the question whether `X` complex is enough.

Each half has two parts with separate roles.

* "Can we find a Thom form of pure bidegree?" This is existence of some form: there is a Thom form
  with compact vertical support (`IsThom`) of type `(m, m)`. No metric and no formula is mentioned.
* "How about the Mathai-Quillen Thom form?" This is about one given construction: the form defined
  by the explicit formula `mathaiQuillen h`, for the Chern connection of a Hermitian metric `h`, is
  a Thom form in the rapidly decreasing sense (`IsRapidThom`: smooth, closed, of fibre integral one,
  rapidly decreasing along the fibres) of type `(m, m)`. Compact support is not claimed for it.

The source takes "a hermitian metric on `E`", an arbitrary choice from which the form is built, so
the second part is stated for every `h`. That such metrics exist is presupposed by the source; it is
not a conclusion here, but it is proved in `proof.lean`, together with refinements which the source
does not ask for (the Mathai-Quillen form vanishes nowhere, and it has compact vertical support
only if `m = 0` or `X` is empty). -/
theorem main :
    (∀ {B F X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℂ, B) ω X]
      [T2Space X] [SigmaCompactSpace X]
      (E : X → Type*) [TopologicalSpace (TotalSpace F E)]
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ω F E 𝓘(ℂ, B)],
      (∃ Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2),
        Θ.IsThom ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
      ∀ h : HermitianMetric B F E,
        ∃ Θ : Form (J B F) (TotalSpace F E) (Module.finrank ℂ F * 2),
          (∀ p w, Θ p w = mathaiQuillen h p w) ∧
          Θ.IsRapidThom ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
    (∀ {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
      {A : ι → ι → Type*} [∀ i j, TopologicalSpace (A i j)]
      {B F X T : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [TopologicalSpace T]
      (O : Orbifold Γ A B X) (E : OrbiBundle O F T),
      (∃ Θ : E.total.Form (Module.finrank ℂ F * 2),
        OrbiBundleAtlas.IsThom Θ ∧ Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) ∧
      ∀ h : OrbiBundleAtlas.HermitianMetric E.toOrbiBundleAtlas,
        ∃ Θ : E.total.Form (Module.finrank ℂ F * 2),
          (∀ i, ∀ p ∈ E.total.dom i, ∀ w, Θ.toFun i p w = h.mathaiQuillen i p w) ∧
          OrbiBundleAtlas.IsRapidThom Θ ∧
          Θ.IsOfType (Module.finrank ℂ F) (Module.finrank ℂ F)) := by
  sorry

end OMA.S_mo_244249
