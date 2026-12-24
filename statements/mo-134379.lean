import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Fibrations of orthogonal G-spectra and fixed points

Source: https://mathoverflow.net/questions/134379

Formalizes the question asking whether a morphism `f : X → Y` of orthogonal `G`-spectra is a
fibration (in the genuine stable model structure) if and only if, for every subgroup `H` of `G`,
the induced morphism `Φ^H(f) : Φ^H(X) → Φ^H(Y)` on geometric fixed points is a fibration of
orthogonal spectra.

Following Mandell–May (*Equivariant Orthogonal Spectra and S-Modules*, Mem. Amer. Math. Soc. 755,
2002, Ch. II Def. 2.6, Ch. III Thm. 4.2, and Ch. V Def. 4.3) and Mandell–May–Schwede–Shipley
(*Model Categories of Diagram Spectra*, Proc. London Math. Soc. 82, 2001, Thm. 9.2):
* Based spaces lie in McCord's category of pointed compactly generated weakly Hausdorff spaces,
  with `k`-ified products.
* An orthogonal spectrum is a based continuous functor from the Mandell–May indexing category `J`
  (one-point compactifications of orthogonal complement bundles over spaces of linear isometries)
  to pointed compactly generated weakly Hausdorff spaces.
* For a finite group `G` (a `0`-dimensional compact Lie group, so all subgroups are closed and
  every finite-dimensional orthogonal `G`-representation embeds into a complete `G`-universe), an
  orthogonal `G`-spectrum is an orthogonal spectrum equipped with a left `G`-action by orthogonal
  spectrum automorphisms, evaluated on any finite-dimensional orthogonal `G`-representation `V`
  via the diagonal `G`-action.
* A morphism is a genuine `G`-stable fibration (resp. a stable fibration of orthogonal spectra)
  if all representation-level fixed-point maps (resp. level maps) are Serre fibrations and all
  adjoint structure-map squares are homotopy pullback squares (comparison map into the strict
  pullback along the loop-space fibration is a weak homotopy equivalence).
* For a subgroup `H ≤ G`, `Φ^H(X)` is the point-set Mandell–May geometric fixed-point orthogonal
  spectrum characterized as the universal coequalizer in `OrthSpectrum` equating the `J_H^H`-action
  on `X(V)^H` with the right `J`-action on `J(V^H, ℝ^k)`, and `Φ^H(f)` is the unique induced
  morphism of orthogonal spectra.
-/

namespace OMA.S_mo_134379

/-- Standard `n`-dimensional real Euclidean inner product space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The closed Euclidean unit `k`-disk, test domain for Serre fibrations. -/
abbrev Disk (k : ℕ) : Type :=
  Metric.closedBall (0 : Euc k) 1

/-- McCord weak Hausdorffness: continuous images of compact Hausdorff spaces are closed. -/
def IsWeaklyHausdorff (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (K : Type) [TopologicalSpace K], CompactSpace K → T2Space K →
    ∀ g : K → X, Continuous g → IsClosed (Set.range g)

/-- McCord compact generation (`k`-space): subsets with closed preimages under all continuous maps
from compact Hausdorff spaces are closed. -/
def IsCompactlyGenerated (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X,
    (∀ (K : Type) [TopologicalSpace K], CompactSpace K → T2Space K →
      ∀ g : K → X, Continuous g → IsClosed (g ⁻¹' s)) →
    IsClosed s

/-- The `k`-ification (Kelleyfication) of a topology: the finest topology for which all continuous
maps from compact Hausdorff spaces remain continuous. -/
abbrev kTopology (X : Type) (t : TopologicalSpace X) : TopologicalSpace X :=
  ⨆ (K : Type) (tK : TopologicalSpace K) (_ : @CompactSpace K tK) (_ : @T2Space K tK)
    (g : K → X) (_ : @Continuous K X tK t g),
    @TopologicalSpace.coinduced K X g tK

/-- The `k`-ified product topology `k(X × Y)`. -/
abbrev kProdTopology (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    TopologicalSpace (X × Y) :=
  kTopology (X × Y) (@instTopologicalSpaceProd X Y tX tY)

/-- A pointed compactly generated weakly Hausdorff topological space. -/
structure PointedCGWH where
  carrier : Type
  topo : TopologicalSpace carrier
  base : carrier
  weaklyHausdorff : @IsWeaklyHausdorff carrier topo
  compactlyGenerated : @IsCompactlyGenerated carrier topo

/-- Induced map on path components `π₀(X) → π₀(Y)`. -/
def piZeroMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f fun _ _ h => Joined.map h f.continuous

/-- Induced map on the `n`-th homotopy group/set `πₙ(X, x) → πₙ(Y, f x)`. -/
def piMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map'
    (fun l : GenLoop (Fin n) X x =>
      ⟨f.comp l.1, fun y hy => congrArg f (l.2 y hy)⟩)
    fun _ _ h => Nonempty.map (fun H => H.compContinuousMap f) h

/-- A continuous map `f : X → Y` is a weak homotopy equivalence if it induces bijections on `π₀`
and on `πₙ(X, x) → πₙ(Y, f x)` for every basepoint `x : X` and every `n ≥ 1`. -/
def IsWeakHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ hf : Continuous f,
    Function.Bijective (piZeroMap ⟨f, hf⟩) ∧
      ∀ (x : X) (n : ℕ), 1 ≤ n → Function.Bijective (piMap n ⟨f, hf⟩ x)

/-- A continuous map `p : E → B` is a Serre fibration if it has the homotopy lifting property with
respect to all closed Euclidean unit disks `Disk k` (`k : ℕ`). -/
def IsSerreFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧
    ∀ (k : ℕ) (g : Disk k → E) (h : Disk k × unitInterval → B),
      Continuous g → Continuous h → (∀ x : Disk k, h (x, 0) = p (g x)) →
      ∃ lift : Disk k × unitInterval → E,
        Continuous lift ∧ (∀ x : Disk k, lift (x, 0) = g x) ∧
          ∀ xt : Disk k × unitInterval, p (lift xt) = h xt

/-- Operator-norm subspace topology on linear isometries `U →ₗᵢ[ℝ] Euc k`. -/
noncomputable abbrev linIsoTopology (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (k : ℕ) :
    TopologicalSpace (U →ₗᵢ[ℝ] Euc k) :=
  TopologicalSpace.induced LinearIsometry.toContinuousLinearMap inferInstance

/-- Total space of the orthogonal complement bundle over linear isometries `U →ₗᵢ[ℝ] Euc k`. -/
def JPoint (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (k : ℕ) : Type :=
  {p : (U →ₗᵢ[ℝ] Euc k) × Euc k // ∀ v : U, inner ℝ (p.1 v) p.2 = 0}

/-- Subspace topology on `JPoint U k`. -/
noncomputable instance instTopologicalSpaceJPoint
    (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (k : ℕ) :
    TopologicalSpace (JPoint U k) :=
  @instTopologicalSpaceSubtype ((U →ₗᵢ[ℝ] Euc k) × Euc k)
    (fun p => ∀ v : U, inner ℝ (p.1 v) p.2 = 0)
    (@instTopologicalSpaceProd (U →ₗᵢ[ℝ] Euc k) (Euc k) (linIsoTopology U k) inferInstance)

/-- The Mandell–May indexing Thom space `J(U, ℝ^k) = OnePoint (JPoint U k)`, based at `∞`. -/
abbrev JSpace (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (k : ℕ) : Type :=
  OnePoint (JPoint U k)

/-- The identity point `(id, 0)` in `JPoint (Euc d) d`. -/
noncomputable def jId (d : ℕ) : JPoint (Euc d) d :=
  ⟨(LinearIsometry.id, 0), fun v => inner_zero_right v⟩

/-- The point `(α, 0)` in `JPoint (Euc d) d` associated to `α : Euc d ≃ₗᵢ[ℝ] Euc d`. -/
noncomputable def jOfIso {d : ℕ} (α : Euc d ≃ₗᵢ[ℝ] Euc d) : JPoint (Euc d) d :=
  ⟨(α.toLinearIsometry, 0), fun v => inner_zero_right (α v)⟩

/-- Composition `(α, u) ∘ (β, w) = (α ∘ β, u + α w)` of Mandell–May indexing points. -/
noncomputable def jCompGen {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {e k : ℕ}
    (p : JPoint (Euc e) k) (q : JPoint U e) : JPoint U k :=
  ⟨(p.1.1.comp q.1.1, p.1.2 + p.1.1 q.1.2), fun v =>
    (inner_add_right (p.1.1 (q.1.1 v)) p.1.2 (p.1.1 q.1.2)).trans
      ((congrArg₂ (· + ·) (p.2 (q.1.1 v))
        ((p.1.1.inner_map_map (q.1.1 v) q.1.2).trans (q.2 v))).trans (add_zero 0))⟩

/-- Pointed composition `J(ℝ^e, ℝ^k) → J(U, ℝ^e) → J(U, ℝ^k)`. -/
noncomputable def jCompSpace {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {e k : ℕ} :
    JSpace (Euc e) k → JSpace U e → JSpace U k
  | some p, some q => some (jCompGen p q)
  | _, _ => OnePoint.infty

/-- Canonical linear isometric equivalence `WithLp 2 (Euc d × Euc m) ≃ₗᵢ[ℝ] Euc (d + m)`. -/
noncomputable def eucSplit (d m : ℕ) : WithLp 2 (Euc d × Euc m) ≃ₗᵢ[ℝ] Euc (d + m) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)).equiv
    (EuclideanSpace.basisFun (Fin (d + m)) ℝ) finSumFinEquiv

/-- First-factor linear isometry `E →ₗᵢ[ℝ] WithLp 2 (E × F)`. -/
noncomputable def prodL2Inl (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : E →ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun v := WithLp.toLp 2 (v, 0)
  map_add' _ _ := congrArg (WithLp.toLp 2) (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := congrArg (WithLp.toLp 2) (Prod.ext rfl (smul_zero c).symm)
  norm_map' v :=
    (norm_eq_sqrt_real_inner (WithLp.toLp 2 (v, (0 : F)))).trans
      ((congrArg Real.sqrt
        ((WithLp.prod_inner_apply (𝕜 := ℝ) (WithLp.toLp 2 (v, (0 : F)))
          (WithLp.toLp 2 (v, (0 : F)))).trans
          ((congrArg (inner ℝ v v + ·) (inner_zero_right (0 : F))).trans (add_zero _)))).trans
        (norm_eq_sqrt_real_inner v).symm)

/-- Second-factor linear isometry `F →ₗᵢ[ℝ] WithLp 2 (E × F)`. -/
noncomputable def prodL2Inr (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : F →ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun w := WithLp.toLp 2 (0, w)
  map_add' _ _ := congrArg (WithLp.toLp 2) (Prod.ext (add_zero 0).symm rfl)
  map_smul' c _ := congrArg (WithLp.toLp 2) (Prod.ext (smul_zero c).symm rfl)
  norm_map' w :=
    (norm_eq_sqrt_real_inner (WithLp.toLp 2 ((0 : E), w))).trans
      ((congrArg Real.sqrt
        ((WithLp.prod_inner_apply (𝕜 := ℝ) (WithLp.toLp 2 ((0 : E), w))
          (WithLp.toLp 2 ((0 : E), w))).trans
          ((congrArg (· + inner ℝ w w) (inner_zero_right (0 : E))).trans (zero_add _)))).trans
        (norm_eq_sqrt_real_inner w).symm)

/-- Direct sum of two linear isometric automorphisms on `WithLp 2 (E × F)`. -/
noncomputable def prodL2Congr {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (α : E ≃ₗᵢ[ℝ] E) (β : F ≃ₗᵢ[ℝ] F) : WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun u := WithLp.toLp 2 (α u.ofLp.1, β u.ofLp.2)
  invFun u := WithLp.toLp 2 (α.symm u.ofLp.1, β.symm u.ofLp.2)
  map_add' u₁ u₂ :=
    congrArg (WithLp.toLp 2)
      (Prod.ext (α.map_add u₁.ofLp.1 u₂.ofLp.1) (β.map_add u₁.ofLp.2 u₂.ofLp.2))
  map_smul' c u :=
    congrArg (WithLp.toLp 2) (Prod.ext (α.map_smul c u.ofLp.1) (β.map_smul c u.ofLp.2))
  left_inv u := congrArg (WithLp.toLp 2)
    (Prod.ext (α.symm_apply_apply u.ofLp.1) (β.symm_apply_apply u.ofLp.2))
  right_inv u := congrArg (WithLp.toLp 2)
    (Prod.ext (α.apply_symm_apply u.ofLp.1) (β.apply_symm_apply u.ofLp.2))
  norm_map' u :=
    (norm_eq_sqrt_real_inner (WithLp.toLp 2 (α u.ofLp.1, β u.ofLp.2))).trans
      ((congrArg Real.sqrt
        ((WithLp.prod_inner_apply (𝕜 := ℝ) (WithLp.toLp 2 (α u.ofLp.1, β u.ofLp.2))
          (WithLp.toLp 2 (α u.ofLp.1, β u.ofLp.2))).trans
          ((congrArg₂ (· + ·) (α.inner_map_map u.ofLp.1 u.ofLp.1)
            (β.inner_map_map u.ofLp.2 u.ofLp.2)).trans
            (WithLp.prod_inner_apply (𝕜 := ℝ) u u).symm))).trans
        (norm_eq_sqrt_real_inner u).symm)

/-- Orthogonal inclusion of the first summand `Euc d →ₗᵢ[ℝ] Euc (d + m)`. -/
noncomputable def eucInl (d m : ℕ) : Euc d →ₗᵢ[ℝ] Euc (d + m) :=
  (eucSplit d m).toLinearIsometry.comp (prodL2Inl (Euc d) (Euc m))

/-- Orthogonal inclusion of the second summand `Euc m →ₗᵢ[ℝ] Euc (d + m)`. -/
noncomputable def eucInr (d m : ℕ) : Euc m →ₗᵢ[ℝ] Euc (d + m) :=
  (eucSplit d m).toLinearIsometry.comp (prodL2Inr (Euc d) (Euc m))

/-- Canonical suspension indexing point `(eucInl d m, eucInr d m w) ∈ JPoint (Euc d) (d + m)`. -/
noncomputable def jSuspPoint (d m : ℕ) (w : Euc m) : JPoint (Euc d) (d + m) :=
  ⟨(eucInl d m, eucInr d m w), fun v =>
    ((eucSplit d m).inner_map_map (WithLp.toLp 2 (v, (0 : Euc m)))
      (WithLp.toLp 2 ((0 : Euc d), w))).trans
      ((WithLp.prod_inner_apply (𝕜 := ℝ) (WithLp.toLp 2 (v, (0 : Euc m)))
        (WithLp.toLp 2 ((0 : Euc d), w))).trans
        ((congrArg₂ (· + ·) (inner_zero_right v) (inner_zero_left w)).trans (add_zero 0)))⟩

/-- Canonical suspension map `S^m = OnePoint (Euc m) → J(ℝ^d, ℝ^(d + m))`. -/
noncomputable def jSusp (d m : ℕ) : OnePoint (Euc m) → JSpace (Euc d) (d + m)
  | none => OnePoint.infty
  | some w => some (jSuspPoint d m w)

/-- Block-diagonal direct sum of orthogonal automorphisms on `Euc (d + m)`. -/
noncomputable def eucSumIso {d m : ℕ} (α : Euc d ≃ₗᵢ[ℝ] Euc d) (β : Euc m ≃ₗᵢ[ℝ] Euc m) :
    Euc (d + m) ≃ₗᵢ[ℝ] Euc (d + m) :=
  (eucSplit d m).symm.trans ((prodL2Congr α β).trans (eucSplit d m))

/-- An orthogonal spectrum (Mandell–May Ch. II Def. 2.6): a based continuous functor from the
indexing category `J` to pointed compactly generated weakly Hausdorff spaces. -/
structure OrthSpectrum where
  space : ℕ → PointedCGWH
  act : ∀ {d e : ℕ}, JSpace (Euc d) e → (space d).carrier → (space e).carrier
  continuous_act : ∀ (d e : ℕ),
    @Continuous (JSpace (Euc d) e × (space d).carrier) (space e).carrier
      (kProdTopology (JSpace (Euc d) e) (space d).carrier inferInstance (space d).topo)
      (space e).topo (fun p => act p.1 p.2)
  act_infty : ∀ (d e : ℕ) (x : (space d).carrier), act OnePoint.infty x = (space e).base
  act_base : ∀ (d e : ℕ) (j : JSpace (Euc d) e), act j (space d).base = (space e).base
  act_id : ∀ (d : ℕ) (x : (space d).carrier), act (some (jId d)) x = x
  act_comp : ∀ {d e k : ℕ} (p : JPoint (Euc e) k) (q : JPoint (Euc d) e)
    (x : (space d).carrier), act (some p) (act (some q) x) = act (some (jCompGen p q)) x

/-- A morphism of orthogonal spectra: a levelwise pointed continuous natural transformation. -/
structure OrthSpectrumHom (X Y : OrthSpectrum) where
  app : ∀ d : ℕ, (X.space d).carrier → (Y.space d).carrier
  continuous_app : ∀ d : ℕ, @Continuous _ _ (X.space d).topo (Y.space d).topo (app d)
  map_base : ∀ d : ℕ, app d (X.space d).base = (Y.space d).base
  map_act : ∀ {d e : ℕ} (j : JSpace (Euc d) e) (x : (X.space d).carrier),
    app e (X.act j x) = Y.act j (app d x)

/-- The pointed `S¹`-loop space `Ω Z = Map_*(S¹, Z)` equipped with the compact-open topology. -/
def PointedLoop (Z : Type) (tZ : TopologicalSpace Z) (b : Z) : Type :=
  letI : TopologicalSpace Z := tZ
  {φ : C(OnePoint (Euc 1), Z) // φ OnePoint.infty = b}

/-- Compact-open subspace topology on `PointedLoop Z tZ b`. -/
instance instTopologicalSpacePointedLoop (Z : Type) (tZ : TopologicalSpace Z) (b : Z) :
    TopologicalSpace (PointedLoop Z tZ b) :=
  letI : TopologicalSpace Z := tZ
  instTopologicalSpaceSubtype

/-- The strict pullback `Y_n ×_{Ω Y_{n+1}} Ω X_{n+1}` of the `n`-th adjoint structure map of `Y`
along `Ω f_{n+1}`. -/
def LevelAdjointPullback {X Y : OrthSpectrum} (f : OrthSpectrumHom X Y) (n : ℕ) : Type :=
  {p : (Y.space n).carrier ×
      PointedLoop (X.space (n + 1)).carrier (X.space (n + 1)).topo (X.space (n + 1)).base //
    ∀ z : OnePoint (Euc 1), Y.act (jSusp n 1 z) p.1 = f.app (n + 1) (p.2.1 z)}

/-- Subspace product topology on `LevelAdjointPullback f n`. -/
instance instTopologicalSpaceLevelAdjointPullback {X Y : OrthSpectrum}
    (f : OrthSpectrumHom X Y) (n : ℕ) : TopologicalSpace (LevelAdjointPullback f n) :=
  letI : TopologicalSpace (Y.space n).carrier := (Y.space n).topo
  instTopologicalSpaceSubtype

/-- A morphism `f : X → Y` of orthogonal spectra is a stable fibration (Mandell–May–Schwede–Shipley
Thm. 9.2) if each level map `f_n` is a Serre fibration and each adjoint structure-map square is a
homotopy pullback square. -/
def IsStableFibration {X Y : OrthSpectrum} (f : OrthSpectrumHom X Y) : Prop :=
  (∀ n : ℕ,
    letI : TopologicalSpace (X.space n).carrier := (X.space n).topo
    letI : TopologicalSpace (Y.space n).carrier := (Y.space n).topo
    IsSerreFibration (f.app n)) ∧
    ∀ n : ℕ,
      letI : TopologicalSpace (X.space n).carrier := (X.space n).topo
      letI : TopologicalSpace (X.space (n + 1)).carrier := (X.space (n + 1)).topo
      ∃ hcont : ∀ x : (X.space n).carrier,
          Continuous (fun z : OnePoint (Euc 1) => X.act (jSusp n 1 z) x),
        @IsWeakHomotopyEquiv (X.space n).carrier (LevelAdjointPullback f n)
          (X.space n).topo (instTopologicalSpaceLevelAdjointPullback f n)
          (fun x : (X.space n).carrier =>
          (⟨(f.app n x,
              ⟨⟨fun z => X.act (jSusp n 1 z) x, hcont x⟩, X.act_infty n (n + 1) x⟩),
            fun z => (f.map_act (jSusp n 1 z) x).symm⟩ :
            LevelAdjointPullback f n))

/-- An orthogonal `G`-spectrum (Mandell–May Ch. II Prop. 2.7): an orthogonal spectrum equipped
with a left `G`-action by orthogonal spectrum automorphisms. -/
structure OrthGSpectrum (G : Type) [Group G] extends OrthSpectrum where
  gAct : ∀ d : ℕ, G → (space d).carrier → (space d).carrier
  continuous_gAct : ∀ (d : ℕ) (g : G),
    @Continuous _ _ (space d).topo (space d).topo (gAct d g)
  gAct_one : ∀ (d : ℕ) (x : (space d).carrier), gAct d 1 x = x
  gAct_mul : ∀ (d : ℕ) (g₁ g₂ : G) (x : (space d).carrier),
    gAct d (g₁ * g₂) x = gAct d g₁ (gAct d g₂ x)
  gAct_base : ∀ (d : ℕ) (g : G), gAct d g (space d).base = (space d).base
  gAct_act : ∀ {d e : ℕ} (g : G) (j : JSpace (Euc d) e) (x : (space d).carrier),
    gAct e g (act j x) = act j (gAct d g x)

/-- A morphism of orthogonal `G`-spectra: a levelwise `G`-equivariant morphism of underlying
orthogonal spectra. -/
structure OrthGSpectrumHom {G : Type} [Group G] (X Y : OrthGSpectrum G)
    extends OrthSpectrumHom X.toOrthSpectrum Y.toOrthSpectrum where
  map_gAct : ∀ (d : ℕ) (g : G) (x : (X.space d).carrier),
    app d (X.gAct d g x) = Y.gAct d g (app d x)

/-- A finite-dimensional real orthogonal representation of a group `G` on `ℝ^dim`. -/
structure OrthRep (G : Type) [Group G] where
  dim : ℕ
  rho : G →* (Euc dim ≃ₗᵢ[ℝ] Euc dim)

/-- Orthogonal direct sum `V ⊕ W` of two finite-dimensional orthogonal `G`-representations. -/
noncomputable def OrthRep.sum {G : Type} [Group G] (V W : OrthRep G) : OrthRep G where
  dim := V.dim + W.dim
  rho :=
    { toFun := fun g => eucSumIso (V.rho g) (W.rho g)
      map_one' := LinearIsometryEquiv.ext fun u =>
        (congrArg (eucSplit V.dim W.dim)
          (congrArg (WithLp.toLp 2) (Prod.ext
            (congrFun (congrArg DFunLike.coe V.rho.map_one)
              ((eucSplit V.dim W.dim).symm u).ofLp.1)
            (congrFun (congrArg DFunLike.coe W.rho.map_one)
              ((eucSplit V.dim W.dim).symm u).ofLp.2)))).trans
          ((eucSplit V.dim W.dim).apply_symm_apply u)
      map_mul' := fun g₁ g₂ => LinearIsometryEquiv.ext fun u =>
        (congrArg (eucSplit V.dim W.dim)
          (congrArg (WithLp.toLp 2) (Prod.ext
            (congrFun (congrArg DFunLike.coe (V.rho.map_mul g₁ g₂))
              ((eucSplit V.dim W.dim).symm u).ofLp.1)
            (congrFun (congrArg DFunLike.coe (W.rho.map_mul g₁ g₂))
              ((eucSplit V.dim W.dim).symm u).ofLp.2)))).trans
          (congrArg (eucSplit V.dim W.dim)
            (congrArg (prodL2Congr (V.rho g₁) (W.rho g₁))
              ((eucSplit V.dim W.dim).symm_apply_apply _).symm)) }

/-- Diagonal `G`-action on `X(V) = X.space V.dim` combining `V.rho` and `X.gAct`. -/
noncomputable def evalAct {G : Type} [Group G] (X : OrthGSpectrum G) (V : OrthRep G)
    (g : G) (x : (X.space V.dim).carrier) : (X.space V.dim).carrier :=
  X.act (some (jOfIso (V.rho g))) (X.gAct V.dim g x)

/-- Induced `G`-action on the representation sphere `S^W = OnePoint (Euc W.dim)`. -/
noncomputable def sphereAct {G : Type} [Group G] (W : OrthRep G) (g : G) :
    OnePoint (Euc W.dim) → OnePoint (Euc W.dim)
  | none => OnePoint.infty
  | some w => some (W.rho g w)

/-- The `H`-fixed-point subspace `X(V)^H` of `X` evaluated at `V`. -/
def evalFixed {G : Type} [Group G] (X : OrthGSpectrum G) (V : OrthRep G) (H : Subgroup G) :
    Type :=
  {x : (X.space V.dim).carrier // ∀ h : H, evalAct X V h.1 x = x}

/-- Subspace topology on `evalFixed X V H`. -/
instance instTopologicalSpaceEvalFixed {G : Type} [Group G] (X : OrthGSpectrum G)
    (V : OrthRep G) (H : Subgroup G) : TopologicalSpace (evalFixed X V H) :=
  @instTopologicalSpaceSubtype _ _ (X.space V.dim).topo

/-- Induced map `f(V)^H : X(V)^H → Y(V)^H` on representation-level `H`-fixed points. -/
noncomputable def evalFixedMap {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) (V : OrthRep G) (H : Subgroup G) :
    evalFixed X V H → evalFixed Y V H :=
  fun x => ⟨f.app V.dim x.1, fun h =>
    ((congrArg (Y.act (some (jOfIso (V.rho h.1)))) (f.map_gAct V.dim h.1 x.1)).symm.trans
      (f.map_act (some (jOfIso (V.rho h.1))) (X.gAct V.dim h.1 x.1)).symm).trans
      (congrArg (f.app V.dim) (x.2 h))⟩

/-- The `H`-fixed representation loop space `(Ω^W X(V ⊕ W))^H` with the compact-open topology. -/
def equivOmega {G : Type} [Group G] (X : OrthGSpectrum G) (V W : OrthRep G) (H : Subgroup G) :
    Type :=
  letI : TopologicalSpace (X.space (V.dim + W.dim)).carrier := (X.space (V.dim + W.dim)).topo
  {φ : C(OnePoint (Euc W.dim), (X.space (V.dim + W.dim)).carrier) //
    φ OnePoint.infty = (X.space (V.dim + W.dim)).base ∧
      ∀ (h : H) (z : OnePoint (Euc W.dim)),
        φ (sphereAct W h.1 z) = evalAct X (V.sum W) h.1 (φ z)}

/-- Compact-open subspace topology on `equivOmega X V W H`. -/
instance instTopologicalSpaceEquivOmega {G : Type} [Group G] (X : OrthGSpectrum G)
    (V W : OrthRep G) (H : Subgroup G) : TopologicalSpace (equivOmega X V W H) :=
  letI : TopologicalSpace (X.space (V.dim + W.dim)).carrier := (X.space (V.dim + W.dim)).topo
  instTopologicalSpaceSubtype

/-- The strict pullback `Y(V)^H ×_{(Ω^W Y(V ⊕ W))^H} (Ω^W X(V ⊕ W))^H`. -/
def GAdjointPullback {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) (V W : OrthRep G) (H : Subgroup G) : Type :=
  {p : evalFixed Y V H × equivOmega X V W H //
    ∀ z : OnePoint (Euc W.dim),
      Y.act (jSusp V.dim W.dim z) p.1.1 = f.app (V.dim + W.dim) (p.2.1 z)}

/-- Subspace product topology on `GAdjointPullback f V W H`. -/
instance instTopologicalSpaceGAdjointPullback {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) (V W : OrthRep G) (H : Subgroup G) :
    TopologicalSpace (GAdjointPullback f V W H) :=
  instTopologicalSpaceSubtype

/-- A morphism `f : X → Y` of orthogonal `G`-spectra is a genuine `G`-stable fibration
(Mandell–May Ch. III Thm. 4.2) if every fixed-point map `f(V)^H` is a Serre fibration and every
adjoint structure-map square into `GAdjointPullback f V W H` is a homotopy pullback square. -/
def IsGStableFibration {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) : Prop :=
  (∀ (V : OrthRep G) (H : Subgroup G), IsSerreFibration (evalFixedMap f V H)) ∧
    ∀ (V W : OrthRep G) (H : Subgroup G),
      letI : TopologicalSpace (X.space (V.dim + W.dim)).carrier := (X.space (V.dim + W.dim)).topo
      ∃ (hcont : ∀ x : evalFixed X V H,
          Continuous (fun z : OnePoint (Euc W.dim) => X.act (jSusp V.dim W.dim z) x.1))
        (heq : ∀ (x : evalFixed X V H) (h : H) (z : OnePoint (Euc W.dim)),
          X.act (jSusp V.dim W.dim (sphereAct W h.1 z)) x.1 =
            evalAct X (V.sum W) h.1 (X.act (jSusp V.dim W.dim z) x.1)),
        IsWeakHomotopyEquiv (fun x : evalFixed X V H =>
          (⟨(evalFixedMap f V H x,
              ⟨⟨fun z => X.act (jSusp V.dim W.dim z) x.1, hcont x⟩,
                ⟨X.act_infty V.dim (V.dim + W.dim) x.1, heq x⟩⟩),
            fun z => (f.map_act (jSusp V.dim W.dim z) x.1).symm⟩ :
            GAdjointPullback f V W H))

/-- Restriction of an orthogonal `G`-spectrum to a subgroup `H ≤ G`. -/
def restrictGSpectrum {G : Type} [Group G] (X : OrthGSpectrum G) (H : Subgroup G) :
    OrthGSpectrum H where
  toOrthSpectrum := X.toOrthSpectrum
  gAct d h := X.gAct d h.1
  continuous_gAct d h := X.continuous_gAct d h.1
  gAct_one d x := X.gAct_one d x
  gAct_mul d h₁ h₂ x := X.gAct_mul d h₁.1 h₂.1 x
  gAct_base d h := X.gAct_base d h.1
  gAct_act h j x := X.gAct_act h.1 j x

/-- Restriction of a morphism of orthogonal `G`-spectra to a subgroup `H ≤ G`. -/
def restrictGSpectrumHom {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) (H : Subgroup G) :
    OrthGSpectrumHom (restrictGSpectrum X H) (restrictGSpectrum Y H) where
  toOrthSpectrumHom := f.toOrthSpectrumHom
  map_gAct d h x := f.map_gAct d h.1 x

/-- The `H`-fixed subspace `V^H ⊆ ℝ^(V.dim)` of an orthogonal `H`-representation `V`. -/
def fixedSubmodule {H : Type} [Group H] (V : OrthRep H) : Submodule ℝ (Euc V.dim) where
  carrier := {v : Euc V.dim | ∀ h : H, V.rho h v = v}
  add_mem' ha hb h := ((V.rho h).map_add _ _).trans (congrArg₂ (· + ·) (ha h) (hb h))
  zero_mem' h := (V.rho h).map_zero
  smul_mem' c _ ha h := ((V.rho h).map_smul c _).trans (congrArg (c • ·) (ha h))

/-- The `H`-fixed points `X(V)^H` for an orthogonal `H`-representation `V`. -/
def restrictFixed {G : Type} [Group G] (X : OrthGSpectrum G) {H : Subgroup G}
    (V : OrthRep H) : Type :=
  evalFixed (restrictGSpectrum X H) V ⊤

/-- Subspace topology on `restrictFixed X V`. -/
instance instTopologicalSpaceRestrictFixed {G : Type} [Group G] (X : OrthGSpectrum G)
    {H : Subgroup G} (V : OrthRep H) : TopologicalSpace (restrictFixed X V) :=
  instTopologicalSpaceEvalFixed (restrictGSpectrum X H) V ⊤

/-- Basepoint of `X(V)^H`. -/
noncomputable def restrictBase {G : Type} [Group G] (X : OrthGSpectrum G) {H : Subgroup G}
    (V : OrthRep H) : restrictFixed X V :=
  ⟨(X.space V.dim).base, fun h =>
    (congrArg (X.act (some (jOfIso (V.rho h.1)))) (X.gAct_base V.dim h.1.1)).trans
      (X.act_base V.dim V.dim (some (jOfIso (V.rho h.1))))⟩

/-- Induced map `X(V)^H → Y(V)^H` for `f : X → Y` and an orthogonal `H`-representation `V`. -/
noncomputable def restrictFixedMap {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) {H : Subgroup G} (V : OrthRep H) :
    restrictFixed X V → restrictFixed Y V :=
  evalFixedMap (restrictGSpectrumHom f H) V ⊤

/-- Restriction of an `H`-equivariant linear isometry `β : V →ₗᵢ[ℝ] W` to `V^H →ₗᵢ[ℝ] W^H`. -/
noncomputable def restrictFixedLinIso {H : Type} [Group H] {V W : OrthRep H}
    (β : Euc V.dim →ₗᵢ[ℝ] Euc W.dim)
    (hβ : ∀ (h : H) (v : Euc V.dim), β (V.rho h v) = W.rho h (β v)) :
    fixedSubmodule V →ₗᵢ[ℝ] fixedSubmodule W where
  toFun v := ⟨β v.1, fun h => (hβ h v.1).symm.trans (congrArg β (v.2 h))⟩
  map_add' v₁ v₂ := Subtype.ext (β.map_add v₁.1 v₂.1)
  map_smul' c v := Subtype.ext (β.map_smul c v.1)
  norm_map' v := β.norm_map v.1

/-- Composition of `p : JPoint (W^H) k` with an `H`-fixed indexing point `(β, w) ∈ J_H(V, W)^H`. -/
noncomputable def jCompFixed {H : Type} [Group H] {V W : OrthRep H} {k : ℕ}
    (p : JPoint (fixedSubmodule W) k) (β : Euc V.dim →ₗᵢ[ℝ] Euc W.dim)
    (hβ : ∀ (h : H) (v : Euc V.dim), β (V.rho h v) = W.rho h (β v))
    (w : Euc W.dim) (hw_orth : ∀ v : Euc V.dim, inner ℝ (β v) w = 0)
    (hw_fix : ∀ h : H, W.rho h w = w) : JPoint (fixedSubmodule V) k :=
  ⟨(p.1.1.comp (restrictFixedLinIso β hβ), p.1.2 + p.1.1 ⟨w, hw_fix⟩), fun v =>
    (inner_add_right _ p.1.2 (p.1.1 ⟨w, hw_fix⟩)).trans
      ((congrArg₂ (· + ·) (p.2 (restrictFixedLinIso β hβ v))
        ((p.1.1.inner_map_map (restrictFixedLinIso β hβ v) ⟨w, hw_fix⟩).trans
          (hw_orth v.1))).trans (add_zero 0))⟩

/-- Action of an `H`-fixed indexing point `(β, w) ∈ J_H(V, W)^H` sending `X(V)^H → X(W)^H`. -/
noncomputable def actOnRestrictFixed {G : Type} [Group G] (X : OrthGSpectrum G) {H : Subgroup G}
    {V W : OrthRep H} (β : Euc V.dim →ₗᵢ[ℝ] Euc W.dim)
    (hβ : ∀ (h : H) (v : Euc V.dim), β (V.rho h v) = W.rho h (β v))
    (w : Euc W.dim) (hw_orth : ∀ v : Euc V.dim, inner ℝ (β v) w = 0)
    (hw_fix : ∀ h : H, W.rho h w = w) (x : restrictFixed X V) : restrictFixed X W :=
  ⟨X.act (some ⟨(β, w), hw_orth⟩) x.1, fun h =>
    (congrArg (X.act (some (jOfIso (W.rho h.1))))
      (X.gAct_act h.1.1 (some ⟨(β, w), hw_orth⟩) x.1)).trans
      ((X.act_comp (jOfIso (W.rho h.1)) ⟨(β, w), hw_orth⟩ (X.gAct V.dim h.1.1 x.1)).trans
        ((congrArg (fun q : JPoint (Euc V.dim) W.dim => X.act (some q) (X.gAct V.dim h.1.1 x.1))
          (Subtype.ext (Prod.ext
            (LinearIsometry.ext fun v => (hβ h.1 v).symm)
            (((zero_add _).trans (hw_fix h.1)).trans
              ((add_zero w).symm.trans (congrArg (w + ·) β.map_zero.symm)))))).trans
          ((X.act_comp ⟨(β, w), hw_orth⟩ (jOfIso (V.rho h.1))
            (X.gAct V.dim h.1.1 x.1)).symm.trans
            (congrArg (X.act (some ⟨(β, w), hw_orth⟩)) (x.2 h)))))⟩

/-- A coequalizer cocone in `OrthSpectrum` for the Mandell–May geometric fixed-point diagram of
`(X, H)` (Mandell–May Ch. V Def. 4.3), consisting of morphisms `F_{V^H}(X(V)^H) → P` equating
the `J_H^H`-structure action on `X(V)^H` with precomposition on `J(W^H, ℝ^k)`. -/
structure GeomFixedCocone {G : Type} [Group G] (X : OrthGSpectrum G) (H : Subgroup G)
    (P : OrthSpectrum) where
  iota : ∀ (V : OrthRep H) (k : ℕ),
    JSpace (fixedSubmodule V) k × restrictFixed X V → (P.space k).carrier
  continuous_iota : ∀ (V : OrthRep H) (k : ℕ),
    @Continuous (JSpace (fixedSubmodule V) k × restrictFixed X V) (P.space k).carrier
      (kProdTopology (JSpace (fixedSubmodule V) k) (restrictFixed X V)
        inferInstance inferInstance)
      (P.space k).topo (iota V k)
  iota_infty : ∀ (V : OrthRep H) (k : ℕ) (x : restrictFixed X V),
    iota V k (OnePoint.infty, x) = (P.space k).base
  iota_base : ∀ (V : OrthRep H) (k : ℕ) (j : JSpace (fixedSubmodule V) k),
    iota V k (j, restrictBase X V) = (P.space k).base
  iota_act : ∀ (V : OrthRep H) {k l : ℕ} (j : JSpace (Euc k) l)
    (j' : JSpace (fixedSubmodule V) k) (x : restrictFixed X V),
    P.act j (iota V k (j', x)) = iota V l (jCompSpace j j', x)
  iota_glue : ∀ {V W : OrthRep H} (k : ℕ) (β : Euc V.dim →ₗᵢ[ℝ] Euc W.dim)
    (hβ : ∀ (h : H) (v : Euc V.dim), β (V.rho h v) = W.rho h (β v))
    (w : Euc W.dim) (hw_orth : ∀ v : Euc V.dim, inner ℝ (β v) w = 0)
    (hw_fix : ∀ h : H, W.rho h w = w) (p : JPoint (fixedSubmodule W) k)
    (x : restrictFixed X V),
    iota W k (some p, actOnRestrictFixed X β hβ w hw_orth hw_fix x) =
      iota V k (some (jCompFixed p β hβ w hw_orth hw_fix), x)

/-- Universal property identifying `P` with the Mandell–May point-set geometric fixed-point
orthogonal spectrum `Φ^H(X)`: `c` is initial among all `GeomFixedCocone X H Q`. -/
def IsGeomFixedCocone {G : Type} [Group G] {X : OrthGSpectrum G} {H : Subgroup G}
    {P : OrthSpectrum} (c : GeomFixedCocone X H P) : Prop :=
  ∀ (Q : OrthSpectrum) (d : GeomFixedCocone X H Q),
    ∃! u : OrthSpectrumHom P Q,
      ∀ (V : OrthRep H) (k : ℕ) (p : JSpace (fixedSubmodule V) k × restrictFixed X V),
        u.app k (c.iota V k p) = d.iota V k p

/-- A morphism `fH : PX → PY` of orthogonal spectra represents `Φ^H(f) : Φ^H(X) → Φ^H(Y)` when
`PX` and `PY` carry universal geometric fixed-point cocones for `(X, H)` and `(Y, H)` intertwined
by `fH`. -/
def RepresentsGeomFixedMap {G : Type} [Group G] {X Y : OrthGSpectrum G}
    (f : OrthGSpectrumHom X Y) (H : Subgroup G) {PX PY : OrthSpectrum}
    (fH : OrthSpectrumHom PX PY) : Prop :=
  ∃ (cX : GeomFixedCocone X H PX) (cY : GeomFixedCocone Y H PY),
    IsGeomFixedCocone cX ∧ IsGeomFixedCocone cY ∧
      ∀ (V : OrthRep H) (k : ℕ) (j : JSpace (fixedSubmodule V) k) (x : restrictFixed X V),
        fH.app k (cX.iota V k (j, x)) = cY.iota V k (j, restrictFixedMap f V x)

/-- Is a morphism of orthogonal `G`-spectra a genuine `G`-stable fibration if and only if, for
every subgroup `H` of `G`, its induced morphism on geometric fixed points is a stable fibration of
orthogonal spectra? -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (X Y : OrthGSpectrum G) (f : OrthGSpectrumHom X Y),
      IsGStableFibration f ↔
        ∀ H : Subgroup G, ∃ (PX PY : OrthSpectrum) (fH : OrthSpectrumHom PX PY),
          RepresentsGeomFixedMap f H fH ∧ IsStableFibration fH := by
  sorry

end OMA.S_mo_134379
