import Mathlib.Algebra.Field.Defs
import Mathlib.Topology.Defs.Basic

/-!
# Vector bundles on the pro-étale topology over a field (`mo-471259`)

For a field `K` (such as a finite extension of `ℚ_p`) with absolute Galois group
`G = Gal(K̄/K)` and completed algebraic closure `C = K̄^`, the pro-étale site of
the one-point adic space `X = Spa K` is modeled by continuous `G`-spaces (`GSp G`)
with Galois cover `X̃ = Spa C` (modeled by `G` with left translation) and completed
structure sheaf `Ô_X(S) = Cont_G(S, C)`.

This file formalizes the full equivalence of categories between rank-`r`
`Ô_X`-vector bundles on `X_proet` and rank-`r` continuous semilinear
`C`-representations of `G` (for arbitrary rank `r : Nat`, arbitrary topological
group `G`, and arbitrary topological field `C` with continuous `G`-action),
including:
1. Structure sheaf identifications `Ô_X(*) ≃ C^G`, `Ô_X(X̃) ≃ C` (identifying
   pullback along right translation `R_g : x ↦ x * g` with `g : C → C`), and
   `Ô_X(X̃ ×_X X̃) ≃ Cont(G, C)`.
2. Explicit construction of the continuous `g`-semilinear left `G`-action
   `ρ_ℰ(g) := ℰ(R_g)` on the fiber `V = ℰ(X̃)` (directly answering how the `G`-action
   on sections over `C` is defined) and the Galois-invariants functor
   `Φ(V)(S) = Cont_G(S, V)` (with `Φ(V)(*) ≃ V^G`).
3. Full equivalence of categories `Φ : ContSemilinRep ⇄ ProEtVecBundle : Ψ` via
   explicit natural isomorphisms `Ψ ∘ Φ ≅ Id` (evaluation at `1 ∈ G`) and
   `Id ≅ Φ ∘ Ψ` (pullback along orbit maps `orb_s : x ↦ x · s`).
4. Classification of isomorphism classes of rank-`r` `Ô_X`-vector bundles on
   `X_proet` by the non-abelian continuous Galois cohomology set `H^1_cont(G, GL_r(C))`.
-/

namespace OMA.S_mo_471259

universe u

/-! ### 1. Finite Sums, Matrices, and Product Topology -/

/-- Finite sum over `Fin n`. -/
def sumFin {M : Type u} [AddCommGroup M] : (n : Nat) → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Square `r × r` matrices over `C`. -/
abbrev Mat (C : Type u) (r : Nat) : Type u := Fin r → Fin r → C

/-- Matrix multiplication. -/
def matMul {C : Type u} [Field C] {r : Nat} (A B : Mat C r) : Mat C r :=
  fun i k => sumFin r (fun j => A i j * B j k)

/-- Identity matrix. -/
def matOne {C : Type u} [Field C] (r : Nat) : Mat C r :=
  fun i j => if i = j then 1 else 0

/-- Invertible `r × r` matrix over `C`. -/
structure GLMat (C : Type u) [Field C] (r : Nat) where
  val : Mat C r
  inv : Mat C r
  mul_inv : matMul val inv = matOne r
  inv_mul : matMul inv val = matOne r

/-- Standard product topology on `X × Y`. -/
abbrev prodTop {X Y : Type u} (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    TopologicalSpace (X × Y) where
  IsOpen U := ∀ p, p ∈ U →
    ∃ (V : Set X) (W : Set Y), tX.IsOpen V ∧ tY.IsOpen W ∧
      p.1 ∈ V ∧ p.2 ∈ W ∧ ∀ a b, a ∈ V → b ∈ W → (a, b) ∈ U
  isOpen_univ := fun _ _ => ⟨Set.univ, Set.univ, tX.isOpen_univ, tY.isOpen_univ,
    trivial, trivial, fun _ _ _ _ => trivial⟩
  isOpen_inter s t hs ht := fun p ⟨hps, hpt⟩ => by
    rcases hs p hps with ⟨V₁, W₁, hV₁, hW₁, hp1, hp2, hsub1⟩
    rcases ht p hpt with ⟨V₂, W₂, hV₂, hW₂, hq1, hq2, hsub2⟩
    exact ⟨V₁ ∩ V₂, W₁ ∩ W₂, tX.isOpen_inter V₁ V₂ hV₁ hV₂, tY.isOpen_inter W₁ W₂ hW₁ hW₂,
      ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, fun a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
      ⟨hsub1 a b ha1 hb1, hsub2 a b ha2 hb2⟩⟩
  isOpen_sUnion S hS := fun p ⟨U, hUS, hpU⟩ => by
    rcases hS U hUS p hpU with ⟨V, W, hV, hW, hp1, hp2, hsub⟩
    exact ⟨V, W, hV, hW, hp1, hp2, fun a b ha hb => ⟨U, hUS, hsub a b ha hb⟩⟩

/-- Discrete topology on a type. -/
abbrev discTop (X : Type u) : TopologicalSpace X where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

instance instProdTop {X Y : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y] :
    TopologicalSpace (X × Y) := prodTop tX tY

instance instPUnitTop : TopologicalSpace PUnit := discTop PUnit

/-- Topological group structure on `(G, [Group G], [TopologicalSpace G])`. -/
structure IsTopGroup (G : Type u) [Group G] [tG : TopologicalSpace G] : Prop where
  continuous_mul : @Continuous (G × G) G (prodTop tG tG) tG (fun p => p.1 * p.2)
  continuous_inv : @Continuous G G tG tG (fun g => g⁻¹)

/-- Topological field / ring continuity on `(C, [Field C], [TopologicalSpace C])`. -/
structure IsTopRing (C : Type u) [Field C] [tC : TopologicalSpace C] : Prop where
  continuous_add : @Continuous (C × C) C (prodTop tC tC) tC (fun p => p.1 + p.2)
  continuous_neg : @Continuous C C tC tC (fun c => -c)
  continuous_mul : @Continuous (C × C) C (prodTop tC tC) tC (fun p => p.1 * p.2)

/-- A topological field `C` equipped with a continuous left `G`-action by field automorphisms
    (modeling `C = K̄^` with the action of `G = Gal(K̄/K)`). -/
structure GalField (G C : Type u) [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] where
  smul : G → C → C
  one_smul : ∀ c, smul 1 c = c
  mul_smul : ∀ g h c, smul (g * h) c = smul g (smul h c)
  map_zero : ∀ g, smul g 0 = 0
  map_one : ∀ g, smul g 1 = 1
  map_add : ∀ g a b, smul g (a + b) = smul g a + smul g b
  map_mul : ∀ g a b, smul g (a * b) = smul g a * smul g b
  continuous_smul : @Continuous (G × C) C (prodTop tG tC) tC (fun p => smul p.1 p.2)

/-! ### 2. The Pro-Étale Site of a Point (`GSp G`) and Completed Structure Sheaf `Ô_X` -/

/-- Continuous `G`-spaces, modeling the pro-étale site `(Spa K)_proet`. -/
structure GSp (G : Type u) [Group G] [tG : TopologicalSpace G] where
  carrier : Type u
  top : TopologicalSpace carrier
  act : G → carrier → carrier
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  continuous_act : @Continuous (G × carrier) carrier (prodTop tG top) top (fun p => act p.1 p.2)

instance instGSpTop {G : Type u} [Group G] [tG : TopologicalSpace G] (S : GSp G) :
    TopologicalSpace S.carrier := S.top

/-- Continuous `G`-equivariant morphisms in `GSp G`. -/
structure GHom {G : Type u} [Group G] [tG : TopologicalSpace G] (S T : GSp G) where
  toFun : S.carrier → T.carrier
  continuous_toFun : @Continuous S.carrier T.carrier S.top T.top toFun
  map_act : ∀ g x, toFun (S.act g x) = T.act g (toFun x)

/-- Identity morphism in `GSp G`. -/
def gHomId {G : Type u} [Group G] [tG : TopologicalSpace G] (S : GSp G) : GHom S S where
  toFun := id
  continuous_toFun := ⟨fun _ h => h⟩
  map_act _ _ := rfl

/-- Composition of morphisms in `GSp G`. -/
def gHomComp {G : Type u} [Group G] [tG : TopologicalSpace G] {R S T : GSp G}
    (g : GHom S T) (f : GHom R S) : GHom R T where
  toFun x := g.toFun (f.toFun x)
  continuous_toFun := ⟨fun U hU =>
    f.continuous_toFun.1 _ (g.continuous_toFun.1 U hU)⟩
  map_act a x := by rw [f.map_act, g.map_act]

/-- Terminal object `X = Spa K` (one-point space with trivial `G`-action). -/
def ptGSp (G : Type u) [Group G] [tG : TopologicalSpace G] : GSp G where
  carrier := PUnit
  top := discTop PUnit
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  continuous_act := ⟨fun _ _ _ hp =>
    ⟨Set.univ, Set.univ, tG.isOpen_univ, trivial, trivial, trivial,
      fun _ _ _ _ => hp⟩⟩

/-- Universal Galois pro-étale cover `X̃ = Spa C` (`G` with left translation). -/
def coverGSp (G : Type u) [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G) : GSp G where
  carrier := G
  top := tG
  act g x := g * x
  one_act := one_mul
  mul_act := mul_assoc
  continuous_act := hG.continuous_mul

/-- Underlying topological space of `S` equipped with the trivial `G`-action. -/
def trivGSp (G : Type u) [Group G] [tG : TopologicalSpace G] (S : GSp G) : GSp G where
  carrier := S.carrier
  top := S.top
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  continuous_act := ⟨fun U hU _ hp =>
    ⟨Set.univ, U, tG.isOpen_univ, hU, trivial, hp, fun _ _ _ hb => hb⟩⟩

/-- Product of two `G`-spaces with diagonal `G`-action. -/
def prodGSp {G : Type u} [Group G] [tG : TopologicalSpace G] (S T : GSp G) : GSp G where
  carrier := S.carrier × T.carrier
  top := prodTop S.top T.top
  act g p := (S.act g p.1, T.act g p.2)
  one_act p := by
    cases p with
    | mk s t => simp only [S.one_act, T.one_act]
  mul_act g h p := by
    cases p with
    | mk s t => simp only [S.mul_act, T.mul_act]
  continuous_act := ⟨fun U hU => by
    intro ⟨g, s, t⟩ hmem
    rcases hU (S.act g s, T.act g t) hmem with ⟨V, W, hV, hW, hVs, hWt, hVW⟩
    have h1 := S.continuous_act.1 V hV (g, s) hVs
    have h2 := T.continuous_act.1 W hW (g, t) hWt
    rcases h1 with ⟨A₁, B₁, hA₁, hB₁, hg1, hs1, hsub1⟩
    rcases h2 with ⟨A₂, B₂, hA₂, hB₂, hg2, ht2, hsub2⟩
    refine ⟨A₁ ∩ A₂, {q | q.1 ∈ B₁ ∧ q.2 ∈ B₂}, tG.isOpen_inter A₁ A₂ hA₁ hA₂, ?_,
      ⟨hg1, hg2⟩, ⟨hs1, ht2⟩, fun a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
      hVW _ _ (hsub1 a b.1 ha1 hb1) (hsub2 a b.2 ha2 hb2)⟩
    intro q ⟨hq1, hq2⟩
    exact ⟨B₁, B₂, hB₁, hB₂, hq1, hq2, fun x y hx hy => ⟨hx, hy⟩⟩⟩

/-- Right translation `R_g : x ↦ x * g` on the Galois cover `X̃ = G`
    (the deck transformation inducing the `G`-action on `ℰ(X̃)`). -/
def deckR {G : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G) (g : G) :
    GHom (coverGSp G hG) (coverGSp G hG) where
  toFun (x : G) := x * g
  continuous_toFun := ⟨fun U hU => by
    have hpre := hG.continuous_mul.1 U hU
    have hfam : (fun x : G => x * g) ⁻¹' U =
        Set.sUnion {V : Set G | tG.IsOpen V ∧ ∀ x, x ∈ V → x * g ∈ U} := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases hpre (x, g) hx with ⟨V, W, hV, _, hxV, hgW, hVW⟩
        exact ⟨V, ⟨hV, fun a ha => hVW a g ha hgW⟩, hxV⟩
      · rintro ⟨V, ⟨_, hsub⟩, hxV⟩
        exact hsub x hxV
    change tG.IsOpen ((fun x : G => x * g) ⁻¹' U)
    rw [hfam]
    exact tG.isOpen_sUnion _ (fun _ h => h.1)⟩
  map_act h x := mul_assoc h x g

/-- First projection `G × S_triv → G`. -/
def fstGSp {G : Type u} [Group G] [tG : TopologicalSpace G] (S T : GSp G) :
    GHom (prodGSp S T) S where
  toFun p := p.1
  continuous_toFun := ⟨fun U hU _ hp =>
    ⟨U, Set.univ, hU, T.top.isOpen_univ, hp, trivial, fun _ _ ha _ => ha⟩⟩
  map_act _ _ := rfl

/-- Projection `coverProj S : G × S → S`, `(x, s) ↦ s`. -/
def coverProj {G : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) : GHom (prodGSp (coverGSp G hG) S) S where
  toFun p := p.2
  continuous_toFun := ⟨fun U hU _ hp =>
    ⟨Set.univ, U, tG.isOpen_univ, hU, trivial, hp, fun _ _ _ hb => hb⟩⟩
  map_act _ _ := rfl

/-- First fiber-product projection `(G × G) × S → G × S`, `((x, y), s) ↦ (x, s)`. -/
def coverProj1 {G : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S)
         (prodGSp (coverGSp G hG) S) where
  toFun p := (p.1.1, p.2)
  continuous_toFun := ⟨fun U hU => by
    intro ⟨⟨x, y⟩, s⟩ hmem
    rcases hU (x, s) hmem with ⟨V, W, hV, hW, hxV, hsW, hVW⟩
    refine ⟨{q : G × G | q.1 ∈ V}, W, ?_, hW, hxV, hsW,
      fun q b hq hb => hVW q.1 b hq hb⟩
    intro q hq
    exact ⟨V, Set.univ, hV, tG.isOpen_univ, hq, trivial, fun _ _ ha _ => ha⟩⟩
  map_act _ _ := rfl

/-- Second fiber-product projection `(G × G) × S → G × S`, `((x, y), s) ↦ (y, s)`. -/
def coverProj2 {G : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S)
         (prodGSp (coverGSp G hG) S) where
  toFun p := (p.1.2, p.2)
  continuous_toFun := ⟨fun U hU => by
    intro ⟨⟨x, y⟩, s⟩ hmem
    rcases hU (y, s) hmem with ⟨V, W, hV, hW, hyV, hsW, hVW⟩
    refine ⟨{q : G × G | q.2 ∈ V}, W, ?_, hW, hyV, hsW,
      fun q b hq hb => hVW q.2 b hq hb⟩
    intro q hq
    exact ⟨Set.univ, V, tG.isOpen_univ, hV, trivial, hq, fun _ _ _ hb => hb⟩⟩
  map_act _ _ := rfl

/-- Sections of the completed structure sheaf `Ô_X(S) = Cont_G(S, C)`. -/
structure OhatSec {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (S : GSp G) where
  toFun : S.carrier → C
  continuous_toFun : @Continuous S.carrier C S.top tC toFun
  map_act : ∀ g s, toFun (S.act g s) = A.smul g (toFun s)

/-- Pullback of sections of `Ô_X` along a morphism `f : S → T`. -/
def ohatPull {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] {A : GalField G C} {S T : GSp G}
    (f : GHom S T) (φ : OhatSec A T) : OhatSec A S where
  toFun s := φ.toFun (f.toFun s)
  continuous_toFun := ⟨fun U hU =>
    f.continuous_toFun.1 _ (φ.continuous_toFun.1 U hU)⟩
  map_act g s := by rw [f.map_act, φ.map_act]

/-- Pointwise addition on `Ô_X(S)`. -/
def ohatAdd {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (hC : IsTopRing C) {A : GalField G C} {S : GSp G}
    (φ ψ : OhatSec A S) : OhatSec A S where
  toFun s := φ.toFun s + ψ.toFun s
  continuous_toFun := ⟨fun U hU => by
    have hpre := hC.continuous_add.1 U hU
    have hfam : (fun s : S.carrier => φ.toFun s + ψ.toFun s) ⁻¹' U =
        Set.sUnion {W : Set S.carrier | S.top.IsOpen W ∧ ∀ s, s ∈ W → φ.toFun s + ψ.toFun s ∈ U} := by
      apply Set.ext
      intro s
      constructor
      · intro hs
        rcases hpre (φ.toFun s, ψ.toFun s) hs with ⟨V₁, V₂, hV₁, hV₂, h1, h2, hsub⟩
        have hW₁ := φ.continuous_toFun.1 V₁ hV₁
        have hW₂ := ψ.continuous_toFun.1 V₂ hV₂
        exact ⟨φ.toFun ⁻¹' V₁ ∩ ψ.toFun ⁻¹' V₂,
          ⟨S.top.isOpen_inter _ _ hW₁ hW₂, fun x ⟨hx1, hx2⟩ => hsub _ _ hx1 hx2⟩,
          ⟨h1, h2⟩⟩
      · rintro ⟨W, ⟨_, hsub⟩, hsW⟩
        exact hsub s hsW
    rw [hfam]
    exact S.top.isOpen_sUnion _ (fun _ h => h.1)⟩
  map_act g s := by rw [φ.map_act, ψ.map_act, A.map_add]

/-- Pointwise multiplication on `Ô_X(S)`. -/
def ohatMul {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (hC : IsTopRing C) {A : GalField G C} {S : GSp G}
    (φ ψ : OhatSec A S) : OhatSec A S where
  toFun s := φ.toFun s * ψ.toFun s
  continuous_toFun := ⟨fun U hU => by
    have hpre := hC.continuous_mul.1 U hU
    have hfam : (fun s : S.carrier => φ.toFun s * ψ.toFun s) ⁻¹' U =
        Set.sUnion {W : Set S.carrier | S.top.IsOpen W ∧ ∀ s, s ∈ W → φ.toFun s * ψ.toFun s ∈ U} := by
      apply Set.ext
      intro s
      constructor
      · intro hs
        rcases hpre (φ.toFun s, ψ.toFun s) hs with ⟨V₁, V₂, hV₁, hV₂, h1, h2, hsub⟩
        have hW₁ := φ.continuous_toFun.1 V₁ hV₁
        have hW₂ := ψ.continuous_toFun.1 V₂ hV₂
        exact ⟨φ.toFun ⁻¹' V₁ ∩ ψ.toFun ⁻¹' V₂,
          ⟨S.top.isOpen_inter _ _ hW₁ hW₂, fun x ⟨hx1, hx2⟩ => hsub _ _ hx1 hx2⟩,
          ⟨h1, h2⟩⟩
      · rintro ⟨W, ⟨_, hsub⟩, hsW⟩
        exact hsub s hsW
    rw [hfam]
    exact S.top.isOpen_sUnion _ (fun _ h => h.1)⟩
  map_act g s := by rw [φ.map_act, ψ.map_act, A.map_mul]

/-- Unit section `1 ∈ Ô_X(S)`. -/
def ohatOne {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (S : GSp G) : OhatSec A S where
  toFun _ := 1
  continuous_toFun := ⟨fun U _ => by
    by_cases h1 : (1 : C) ∈ U
    · have : (fun _ : S.carrier => (1 : C)) ⁻¹' U = Set.univ := by
        apply Set.ext; intro _; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact h1
      rw [this]; exact S.top.isOpen_univ
    · have : (fun _ : S.carrier => (1 : C)) ⁻¹' U = ∅ :=
        Set.ext (fun _ => ⟨fun hx => h1 hx, False.elim⟩)
      rw [this]
      have hempty : (∅ : Set S.carrier) = Set.sUnion (∅ : Set (Set S.carrier)) :=
        Set.ext (fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => False.elim h⟩)
      rw [hempty]
      exact S.top.isOpen_sUnion ∅ (fun _ h => False.elim h)⟩
  map_act g _ := (A.map_one g).symm

/-- Evaluation of `Ô_X(X̃)` at `1 ∈ G`, identifying `Ô_X(X̃) ≃ C`. -/
def ohatEvalOne {G C : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
    [Field C] [tC : TopologicalSpace C] {A : GalField G C}
    (φ : OhatSec A (coverGSp G hG)) : C :=
  φ.toFun (1 : G)

/-- Inverse of `ohatEvalOne`: `c ↦ (x ↦ x · c) ∈ Ô_X(X̃)`. -/
def ohatOfScalar {G C : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (c : C) :
    OhatSec A (coverGSp G hG) where
  toFun x := A.smul x c
  continuous_toFun := ⟨fun U hU => by
    have hpre := A.continuous_smul.1 U hU
    have hfam : (fun x : G => A.smul x c) ⁻¹' U =
        Set.sUnion {V : Set G | tG.IsOpen V ∧ ∀ x, x ∈ V → A.smul x c ∈ U} := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases hpre (x, c) hx with ⟨V, W, hV, _, hxV, hcW, hVW⟩
        exact ⟨V, ⟨hV, fun a ha => hVW a c ha hcW⟩, hxV⟩
      · rintro ⟨V, ⟨_, hsub⟩, hxV⟩
        exact hsub x hxV
    change tG.IsOpen ((fun x : G => A.smul x c) ⁻¹' U)
    rw [hfam]
    exact tG.isOpen_sUnion _ (fun _ h => h.1)⟩
  map_act g x := A.mul_smul g x c

/-! ### 3. `Ô_X`-Vector Bundles on `X_proet` and Continuous Semilinear `C`-Representations -/

/-- A rank-`r` `Ô_X`-vector bundle on `X_proet`: a sheaf of `Ô_X`-modules on `GSp G`
    satisfying the pro-étale descent equalizer condition along `G × S → S` and
    trivializing to a free rank-`r` module over the Galois cover `X̃ = G`.
    Note: NO `G`-action is stored in this structure; it is constructed canonically
    from functorial pullback along `deckR g`. -/
structure ProEtVecBundle {G C : Type u} [Group G] [tG : TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [tC : TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) where
  sec : GSp G → Type u
  add : ∀ {S}, sec S → sec S → sec S
  zero : ∀ {S}, sec S
  neg : ∀ {S}, sec S → sec S
  smul : ∀ {S}, OhatSec A S → sec S → sec S
  add_assoc : ∀ {S} (x y z : sec S), add (add x y) z = add x (add y z)
  add_comm : ∀ {S} (x y : sec S), add x y = add y x
  zero_add : ∀ {S} (x : sec S), add zero x = x
  neg_add_cancel : ∀ {S} (x : sec S), add (neg x) x = zero
  one_smul : ∀ {S} (x : sec S), smul (ohatOne A S) x = x
  mul_smul : ∀ {S} (φ ψ : OhatSec A S) (x : sec S),
    smul (ohatMul hC φ ψ) x = smul φ (smul ψ x)
  smul_add : ∀ {S} (φ : OhatSec A S) (x y : sec S),
    smul φ (add x y) = add (smul φ x) (smul φ y)
  add_smul : ∀ {S} (φ ψ : OhatSec A S) (x : sec S),
    smul (ohatAdd hC φ ψ) x = add (smul φ x) (smul ψ x)
  pull : ∀ {S T : GSp G}, GHom S T → sec T → sec S
  pull_id : ∀ {S} (x : sec S), pull (gHomId S) x = x
  pull_comp : ∀ {R S T} (g : GHom S T) (f : GHom R S) (x : sec T),
    pull (gHomComp g f) x = pull f (pull g x)
  pull_add : ∀ {S T} (f : GHom S T) (x y : sec T),
    pull f (add x y) = add (pull f x) (pull f y)
  pull_smul : ∀ {S T} (f : GHom S T) (φ : OhatSec A T) (x : sec T),
    pull f (smul φ x) = smul (ohatPull f φ) (pull f x)
  sheaf_inj : ∀ (S : GSp G) (x y : sec S),
    pull (coverProj hG S) x = pull (coverProj hG S) y → x = y
  sheaf_glue : ∀ (S : GSp G) (τ : sec (prodGSp (coverGSp G hG) S)),
    pull (coverProj1 hG S) τ = pull (coverProj2 hG S) τ →
    ∃ σ : sec S, pull (coverProj hG S) σ = τ
  locally_free : ∃ e : Fin r → sec (coverGSp G hG),
    ∀ (S : GSp G) (τ : sec (prodGSp (coverGSp G hG) (trivGSp G S))),
      ∃! coords : Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S)),
        τ = (Nat.rec zero (fun k acc =>
              if hk : k < r then
                add acc (smul (coords ⟨k, hk⟩)
                  (pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e ⟨k, hk⟩)))
              else acc) r)

/-- Morphism of rank-`r` `Ô_X`-vector bundles on `X_proet`. -/
structure BundleHom {G C : Type u} [Group G] [tG : TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [tC : TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} (ℰ ℱ : ProEtVecBundle hG hC A r) where
  app : ∀ (S : GSp G), ℰ.sec S → ℱ.sec S
  map_add : ∀ S x y, app S (ℰ.add x y) = ℱ.add (app S x) (app S y)
  map_smul : ∀ S φ x, app S (ℰ.smul φ x) = ℱ.smul φ (app S x)
  naturality : ∀ {S T} (f : GHom S T) (x : ℰ.sec T),
    app S (ℰ.pull f x) = ℱ.pull f (app T x)

/-- Isomorphism of `Ô_X`-vector bundles. -/
def IsBundleIso {G C : Type u} [Group G] [tG : TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [tC : TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} {ℰ ℱ : ProEtVecBundle hG hC A r}
    (f : BundleHom ℰ ℱ) : Prop :=
  ∃ g : BundleHom ℱ ℰ,
    (∀ S x, g.app S (f.app S x) = x) ∧ (∀ S y, f.app S (g.app S y) = y)

/-- Finite `C`-linear combination `∑_{k < r} c_k • v_k` in a `C`-module. -/
def modLinComb {C V : Type u} (add : V → V → V) (zero : V) (smul : C → V → V)
    (r : Nat) (c : Fin r → C) (v : Fin r → V) : V :=
  Nat.rec zero (fun k acc =>
    if hk : k < r then add acc (smul (c ⟨k, hk⟩) (v ⟨k, hk⟩)) else acc) r

/-- A rank-`r` continuous semilinear `C`-representation of `G`. -/
structure ContSemilinRep {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (r : Nat) where
  carrier : Type u
  add : carrier → carrier → carrier
  zero : carrier
  neg : carrier → carrier
  smul : C → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  act : G → carrier → carrier
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_smul : ∀ g c x, act g (smul c x) = smul (A.smul g c) (act g x)
  has_cont_basis : ∃ (b : Fin r → carrier) (M : G → Mat C r),
    (∀ v : carrier, ∃! c : Fin r → C, v = modLinComb add zero smul r c b) ∧
    (∀ g j, act g (b j) = modLinComb add zero smul r (fun i => M g i j) b) ∧
    (∀ i j, @Continuous G C tG tC (fun g => M g i j))

/-- Morphism of continuous semilinear `C`-representations of `G`. -/
structure RepHom {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V W : ContSemilinRep A r) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)
  map_act : ∀ g x, toFun (V.act g x) = W.act g (toFun x)

/-- Isomorphism of continuous semilinear `C`-representations of `G`. -/
def IsRepIso {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] {A : GalField G C} {r : Nat}
    {V W : ContSemilinRep A r} (f : RepHom V W) : Prop :=
  ∃ g : RepHom W V,
    (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y)

/-! ### 4. Continuous Non-Abelian Galois 1-Cocycles `Z^1_cont(G, GL_r(C))` -/

/-- Entrywise `G`-action on `r × r` matrices over `C`. -/
def matGalAct {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) {r : Nat}
    (g : G) (M : Mat C r) : Mat C r :=
  fun i j => A.smul g (M i j)

/-- A continuous 1-cocycle `Z : G → GL_r(C)` satisfying `Z(gh) = Z(g) * g(Z(h))`. -/
structure ContCocycle {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (r : Nat) where
  toGL : G → GLMat C r
  continuous_entries : ∀ i j, @Continuous G C tG tC (fun g => (toGL g).val i j)
  cocycle_mul : ∀ g h, (toGL (g * h)).val = matMul (toGL g).val (matGalAct A g (toGL h).val)

/-- Cohomologous continuous 1-cocycles (equivalence relation defining `H^1_cont(G, GL_r(C))`):
    `Z'(g) = P⁻¹ * Z(g) * g(P)` for some `P ∈ GL_r(C)`. -/
def IsCohomologous {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] {A : GalField G C} {r : Nat}
    (Z₁ Z₂ : ContCocycle A r) : Prop :=
  ∃ P : GLMat C r, ∀ g,
    (Z₂.toGL g).val = matMul (matMul P.inv (Z₁.toGL g).val) (matGalAct A g P.val)

/-! ### 5. Main Theorem (`mo-471259`) -/

/-- Full answer to MathOverflow 471259 (*Vector bundles on pro-étale topology over a field*):
    For every topological group `G`, topological field `C` with continuous `G`-action `A`,
    and arbitrary rank `r : Nat`:
    1. **Structure sheaf on `X`, `X̃`, `X̃ ×_X X̃`**:
       - `Ô_X(*)` identifies with the Galois invariants `C^G`;
       - `ohatEvalOne : Ô_X(X̃) ≃ C` is a bijection with inverse `ohatOfScalar`, and
         pullback along the deck transformation `deckR g` corresponds to `A.smul g : C → C`;
       - `Ô_X(X̃ ×_X X̃)` identifies with continuous functions `G → C` via `φ ↦ (g ↦ φ(1, g))`.
    2. **Equivalence of categories `ContSemilinRep A r ≃ ProEtVecBundle hG hC A r`**:
       There exist functors `Φ : ContSemilinRep → ProEtVecBundle` (with `Φ(V)(*) ≃ V^G`,
       Galois invariants) and `Ψ : ProEtVecBundle → ContSemilinRep` whose underlying
       `C`-vector space is `ℰ(X̃)` with `C`-scalar action via `ohatOfScalar` and whose
       `G`-action is explicitly given by deck-transformation pullback
       `Ψ(ℰ).act g x = ℰ.pull (deckR hG g) x`, together with natural isomorphisms
       `ε : Ψ ∘ Φ ≅ Id` and `η : Id ≅ Φ ∘ Ψ` (the latter given on every `S` by pullback
       along orbit maps `orbMap hG S s`).
    3. **Non-abelian Galois cohomology classification `H^1_cont(G, GL_r(C))`**:
       Isomorphism classes of rank-`r` `Ô_X`-vector bundles on `X_proet` correspond
       bijectively to continuous 1-cocycles `ContCocycle A r` modulo `IsCohomologous`. -/
theorem main :
    ∀ {G C : Type u} [Group G] [tG : TopologicalSpace G] (hG : IsTopGroup G)
      [Field C] [tC : TopologicalSpace C] (hC : IsTopRing C)
      (A : GalField G C) (r : Nat),
      -- Part 1: Structure sheaf evaluations on `X = *`, `X̃ = G`, `X̃ ×_X X̃ = G × G`
      ((∀ φ : OhatSec A (ptGSp G), ∀ g, A.smul g (φ.toFun PUnit.unit) = φ.toFun PUnit.unit) ∧
       (∀ c : C, (∀ g, A.smul g c = c) →
          ∃! φ : OhatSec A (ptGSp G), φ.toFun PUnit.unit = c) ∧
       (∀ c : C, ohatEvalOne hG (ohatOfScalar hG A c) = c) ∧
       (∀ φ : OhatSec A (coverGSp G hG), ohatOfScalar hG A (ohatEvalOne hG φ) = φ) ∧
       (∀ (g : G) (φ : OhatSec A (coverGSp G hG)),
          ohatEvalOne hG (ohatPull (deckR hG g) φ) = A.smul g (ohatEvalOne hG φ)) ∧
       (∀ f : G → C, @Continuous G C tG tC f →
          ∃! φ : OhatSec A (prodGSp (coverGSp G hG) (coverGSp G hG)),
            ∀ g : G, φ.toFun ((1 : G), g) = f g)) ∧
      -- Part 2: Full equivalence of categories `ContSemilinRep A r ≃ ProEtVecBundle hG hC A r`
      (∃ (Φ : ContSemilinRep A r → ProEtVecBundle hG hC A r)
         (Φ_map : ∀ {V W}, RepHom V W → BundleHom (Φ V) (Φ W))
         (Ψ : ProEtVecBundle hG hC A r → ContSemilinRep A r)
         (Ψ_map : ∀ {ℰ ℱ}, BundleHom ℰ ℱ → RepHom (Ψ ℰ) (Ψ ℱ)),
         -- Explicit formula for `Ψ`: sections on `X̃ = G`, scalar action via `ohatOfScalar`,
         -- and `G`-action via deck-transformation pullback `deckR g`
         (∃ hcar : ∀ ℰ, (Ψ ℰ).carrier = ℰ.sec (coverGSp G hG),
            (∀ ℰ (c : C) (x : ℰ.sec (coverGSp G hG)),
              (Ψ ℰ).smul c (cast (hcar ℰ).symm x) =
                cast (hcar ℰ).symm (ℰ.smul (ohatOfScalar hG A c) x)) ∧
            (∀ ℰ (g : G) (x : ℰ.sec (coverGSp G hG)),
              (Ψ ℰ).act g (cast (hcar ℰ).symm x) =
                cast (hcar ℰ).symm (ℰ.pull (deckR hG g) x))) ∧
         -- `Φ(V)(*)` recovers Galois invariants `V^G`
         (∀ (V : ContSemilinRep A r),
            ∃ invMap : (Φ V).sec (ptGSp G) → V.carrier,
              (∀ σ g, V.act g (invMap σ) = invMap σ) ∧
              (∀ v : V.carrier, (∀ g, V.act g v = v) → ∃! σ, invMap σ = v)) ∧
         -- Functoriality of `Φ` and `Ψ`
         (∀ {V W Z} (f : RepHom V W) (g : RepHom W Z) S x,
            (Φ_map ⟨fun v => g.toFun (f.toFun v),
              fun x y => by rw [f.map_add, g.map_add],
              fun c x => by rw [f.map_smul, g.map_smul],
              fun a x => by rw [f.map_act, g.map_act]⟩).app S x =
            (Φ_map g).app S ((Φ_map f).app S x)) ∧
         (∀ {ℰ ℱ 𝒢} (f : BundleHom ℰ ℱ) (g : BundleHom ℱ 𝒢) x,
            (Ψ_map ⟨fun S s => g.app S (f.app S s),
              fun S x y => by rw [f.map_add, g.map_add],
              fun S φ x => by rw [f.map_smul, g.map_smul],
              fun h x => by rw [f.naturality, g.naturality]⟩).toFun x =
            (Ψ_map g).toFun ((Ψ_map f).toFun x)) ∧
         -- Natural isomorphism `ε : Ψ ∘ Φ ≅ Id`
         (∃ ε : ∀ V, RepHom (Ψ (Φ V)) V,
            (∀ V, IsRepIso (ε V)) ∧
            (∀ {V W} (f : RepHom V W) x,
              f.toFun ((ε V).toFun x) = (ε W).toFun ((Ψ_map (Φ_map f)).toFun x))) ∧
         -- Natural isomorphism `η : Id ≅ Φ ∘ Ψ`
         (∃ η : ∀ ℰ, BundleHom ℰ (Φ (Ψ ℰ)),
            (∀ ℰ, IsBundleIso (η ℰ)) ∧
            (∀ {ℰ ℱ} (f : BundleHom ℰ ℱ) S x,
              (Φ_map (Ψ_map f)).app S ((η ℰ).app S x) = (η ℱ).app S (f.app S x)))) ∧
      -- Part 3: Classification by continuous non-abelian Galois cohomology `H^1_cont(G, GL_r(C))`
      (∃ bundleOfCocycle : ContCocycle A r → ProEtVecBundle hG hC A r,
         (∀ ℰ : ProEtVecBundle hG hC A r,
            ∃ Z : ContCocycle A r, ∃ f : BundleHom ℰ (bundleOfCocycle Z), IsBundleIso f) ∧
         (∀ Z₁ Z₂ : ContCocycle A r,
            (∃ f : BundleHom (bundleOfCocycle Z₁) (bundleOfCocycle Z₂), IsBundleIso f) ↔
            IsCohomologous Z₁ Z₂)) := by
  sorry

end OMA.S_mo_471259
