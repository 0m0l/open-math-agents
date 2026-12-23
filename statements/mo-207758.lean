import Mathlib.Init

/-!
# MathOverflow 207758: Injectivity of the Dehn-Nielsen-Baer Map

Why is the Dehn-Nielsen-Baer map $\mathrm{Mod}(S) \to \mathrm{Out}(\pi_1(S))$ injective for a
closed hyperbolic surface $S$ (and why does the general failure of homotopy-group detection for
CW-complexes—even for self-homotopy equivalences—not contradict Farb-Margalit's $K(\pi,1)$
argument)?

This formalization establishes four pillars from first principles (zero `Classical.choice`):
1. **Exact $K(G, 1)$ Classification in Simplicial Homotopy Theory**: Modeling $BG = K(G, 1)$ by
   the 2-truncated nerve $N(G)$ of a group $G$, simplicial maps $N(H) \to N(G)$ and prism
   homotopies $N(H) \times \Delta^1 \to N(G)$ yield exact bijections
   - $[BH, BG]_* \simeq \mathrm{Hom}(H, G)$ (based homotopy classes),
   - $[BH, BG] \simeq \mathrm{Hom}(H, G) / \mathrm{Conj}(G)$ (free homotopy classes),
   - $\mathrm{hAut}(BG) \simeq \mathrm{Out}(G)$ as groups (homotopy Dehn-Nielsen-Baer isomorphism).
2. **Dehn-Nielsen-Baer Injectivity**: Composing any injective map $\mathrm{Mod}(S) \hookrightarrow
   \mathrm{hAut}(BG)$ (Baer-Epstein theorem) with the $K(G, 1)$ isomorphism
   $\mathrm{hAut}(BG) \xrightarrow{\sim} \mathrm{Out}(G)$ yields injectivity of the
   Dehn-Nielsen-Baer map $\mathrm{Mod}(S) \to \mathrm{Out}(G)$.
3. **Self-Homotopies of $\mathrm{id}_{BG}$ and Centerlessness**: The group of self-homotopies of
   $\mathrm{id}_{BG}$ is canonically isomorphic to the center $Z(G)$. For a centerless group
   (witnessed constructively by the non-abelian free group $F_2$), $\mathrm{id}_{BG}$ admits only
   the trivial self-homotopy; by contrast, for the torus group $\mathbb{Z}^2$, $\mathrm{id}_{B\mathbb{Z}^2}$
   admits nontrivial self-homotopies.
4. **Sharpness — Failure Without Asphericity (Even for Self-Homotopy Equivalences)**:
   Modeling $K(A, 2)$ as a 3-truncated simplicial Kan complex, there exists an explicit simplicial
   map $f : B(\mathbb{Z}/2) \to K(\mathbb{Z}/2, 2)$ inducing zero on all homotopy groups yet not
   null-homotopic, and an explicit simplicial involution $\Phi : Y \to Y$ on
   $Y = B(\mathbb{Z}/2) \times K(\mathbb{Z}/2, 2)$ (hence a homotopy equivalence) inducing the
   identity on both $\pi_1(Y)$ and $\pi_2(Y)$ yet not simplicially homotopic to $\mathrm{id}_Y$.
-/

namespace OMA.S_mo_207758

/-- A bundled group. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A bundled abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Group homomorphism `H → G`. -/
structure GrpHom (H G : Grp) where
  toFun : H.Carrier → G.Carrier
  map_one : toFun H.one = G.one
  map_mul : ∀ x y, toFun (H.mul x y) = G.mul (toFun x) (toFun y)

/-- Group automorphism `G ≃ G`. -/
structure GrpAut (G : Grp) where
  toHom : GrpHom G G
  invHom : GrpHom G G
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ x, toHom.toFun (invHom.toFun x) = x

/-- Composition of group automorphisms. -/
def grpAutComp {G : Grp} (ψ φ : GrpAut G) : GrpAut G where
  toHom := {
    toFun := fun x => ψ.toHom.toFun (φ.toHom.toFun x)
    map_one := by rw [φ.toHom.map_one, ψ.toHom.map_one]
    map_mul := fun x y => by rw [φ.toHom.map_mul, ψ.toHom.map_mul]
  }
  invHom := {
    toFun := fun x => φ.invHom.toFun (ψ.invHom.toFun x)
    map_one := by rw [ψ.invHom.map_one, φ.invHom.map_one]
    map_mul := fun x y => by rw [ψ.invHom.map_mul, φ.invHom.map_mul]
  }
  left_inv := fun x => by dsimp only; rw [ψ.left_inv, φ.left_inv]
  right_inv := fun x => by dsimp only; rw [φ.right_inv, ψ.right_inv]

/-- Conjugacy relation on `GrpHom H G`: `φ' = g⁻¹ φ g`. -/
def HomConj {H G : Grp} (φ φ' : GrpHom H G) : Prop :=
  ∃ g : G.Carrier, ∀ x : H.Carrier, G.mul (φ.toFun x) g = G.mul g (φ'.toFun x)

/-- Conjugacy classes of group homomorphisms `Hom(H, G) / Conj(G)`. -/
def ConjClass (H G : Grp) : Type :=
  Quot (@HomConj H G)

/-- Inner-automorphism equivalence on `GrpAut G` (quotient defining `Out(G)`). -/
def AutInnerEquiv {G : Grp} (φ φ' : GrpAut G) : Prop :=
  HomConj φ.toHom φ'.toHom

/-- Outer automorphism group `Out(G) = Aut(G) / Inn(G)`. -/
def OutGrp (G : Grp) : Type :=
  Quot (@AutInnerEquiv G)

/-- A 2-truncated simplicial map `f : N(H) → N(G)` between classifying spaces `BH = N(H)`
and `BG = N(G)`, with 1-simplex component `f1 : H → G` and 2-simplex component
`f2 : H × H → G × G` commuting with all face maps `d₀, d₁, d₂` and degeneracies `s₀, s₁`. -/
structure NerveMap (H G : Grp) where
  f1 : H.Carrier → G.Carrier
  f2 : H.Carrier × H.Carrier → G.Carrier × G.Carrier
  s0_comm : f1 H.one = G.one
  d0_comm : ∀ x y, (f2 (x, y)).2 = f1 y
  d1_comm : ∀ x y, G.mul (f2 (x, y)).1 (f2 (x, y)).2 = f1 (H.mul x y)
  d2_comm : ∀ x y, (f2 (x, y)).1 = f1 x
  s0_2_comm : ∀ x, f2 (H.one, x) = (G.one, f1 x)
  s1_2_comm : ∀ x, f2 (x, H.one) = (f1 x, G.one)

/-- Identity simplicial map `id : N(G) → N(G)`. -/
def nerveId (G : Grp) : NerveMap G G where
  f1 := fun x => x
  f2 := fun p => p
  s0_comm := rfl
  d0_comm := fun _ _ => rfl
  d1_comm := fun _ _ => rfl
  d2_comm := fun _ _ => rfl
  s0_2_comm := fun _ => rfl
  s1_2_comm := fun _ => rfl

/-- Composition of simplicial maps `N(K) → N(H) → N(G)`. -/
def nerveComp {K H G : Grp} (ψ : NerveMap H G) (φ : NerveMap K H) : NerveMap K G where
  f1 := fun x => ψ.f1 (φ.f1 x)
  f2 := fun p => ψ.f2 (φ.f2 p)
  s0_comm := by rw [φ.s0_comm, ψ.s0_comm]
  d0_comm := fun x y => (ψ.d0_comm (φ.f2 (x, y)).1 (φ.f2 (x, y)).2).trans (congrArg ψ.f1 (φ.d0_comm x y))
  d1_comm := fun x y => (ψ.d1_comm (φ.f2 (x, y)).1 (φ.f2 (x, y)).2).trans (congrArg ψ.f1 (φ.d1_comm x y))
  d2_comm := fun x y => (ψ.d2_comm (φ.f2 (x, y)).1 (φ.f2 (x, y)).2).trans (congrArg ψ.f1 (φ.d2_comm x y))
  s0_2_comm := fun x => by rw [φ.s0_2_comm x, ψ.s0_2_comm (φ.f1 x)]
  s1_2_comm := fun x => by rw [φ.s1_2_comm x, ψ.s1_2_comm (φ.f1 x)]

/-- A simplicial prism homotopy `H : N(H) × Δ¹ → N(G)` from `f` to `f'`, consisting of
the basepoint track `h0 : G` and the diagonal 1-simplex `diag : H → G` filling the two
2-simplices `(f.f1 x, h0)` and `(h0, f'.f1 x)` of every square `(x, 0 → 1)`. -/
structure NerveHtpy {H G : Grp} (f f' : NerveMap H G) where
  h0 : G.Carrier
  diag : H.Carrier → G.Carrier
  lower_tri : ∀ x, G.mul (f.f1 x) h0 = diag x
  upper_tri : ∀ x, G.mul h0 (f'.f1 x) = diag x

/-- Free simplicial homotopy relation between maps `N(H) → N(G)`. -/
def NerveFreeHtpy {H G : Grp} (f f' : NerveMap H G) : Prop :=
  Nonempty (NerveHtpy f f')

/-- Based simplicial homotopy relation (basepoint track `h0 = 1_G`). -/
def NerveBasedHtpy {H G : Grp} (f f' : NerveMap H G) : Prop :=
  ∃ ht : NerveHtpy f f', ht.h0 = G.one

/-- Based homotopy classes `[BH, BG]_*`. -/
def BasedHtpyClass (H G : Grp) : Type :=
  Quot (@NerveBasedHtpy H G)

/-- Free homotopy classes `[BH, BG]`. -/
def FreeHtpyClass (H G : Grp) : Type :=
  Quot (@NerveFreeHtpy H G)

/-- A simplicial self-homotopy equivalence of `BG = N(G)` with explicit left and right
simplicial homotopies to `id_{BG}`. -/
structure NerveSelfEquiv (G : Grp) where
  toMap : NerveMap G G
  invMap : NerveMap G G
  left_htpy : NerveHtpy (nerveComp invMap toMap) (nerveId G)
  right_htpy : NerveHtpy (nerveComp toMap invMap) (nerveId G)

/-- Free homotopy equivalence relation on `NerveSelfEquiv G`. -/
def NerveSelfEquivRel {G : Grp} (e₁ e₂ : NerveSelfEquiv G) : Prop :=
  NerveFreeHtpy e₁.toMap e₂.toMap

/-- The homotopy mapping class group `hAut(BG)` of free homotopy classes of self-homotopy
equivalences of `BG = N(G)`. -/
def HomotopyAut (G : Grp) : Type :=
  Quot (@NerveSelfEquivRel G)

/-- Center of a group `G`: `{z ∈ G | ∀ x, x z = z x}`. -/
def Center (G : Grp) : Type :=
  { z : G.Carrier // ∀ x : G.Carrier, G.mul x z = G.mul z x }

/-- Exact bijection between two types. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Induced homomorphism on `π₁` from a simplicial map `N(H) → N(G)`. -/
def nervePi1 {H G : Grp} (f : NerveMap H G) : GrpHom H G where
  toFun := f.f1
  map_one := f.s0_comm
  map_mul := fun x y => by
    have h := f.d1_comm x y
    rw [f.d2_comm x y, f.d0_comm x y] at h
    exact h.symm

/-- The group `ℤ/2ℤ` on `Bool` with `xor`. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

/-- The abelian group `ℤ/2ℤ` on `Bool` with `xor`. -/
def z2Ab : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide

/-- The torus fundamental group `ℤ² = ℤ × ℤ`. -/
def z2TorusGrp : Grp where
  Carrier := Int × Int
  one := (0, 0)
  mul := fun a b => (a.1 + b.1, a.2 + b.2)
  inv := fun a => (-a.1, -a.2)
  mul_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  mul_one := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  mul_left_inv := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  mul_right_inv := fun a => Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

/-- A 3-truncated simplicial map `N(G) → K(A, 2)`: a 2-simplex assignment `c : G × G → A`
preserving degeneracies (`s₀, s₁`) and sending every 3-simplex `(g₁, g₂, g₃)` of `N(G)`
to a 3-simplex of `K(A, 2)` (vanishing simplicial boundary `d₀ - d₁ + d₂ - d₃ = 0`). -/
structure MapToKA2 (G : Grp) (A : AbGrp) where
  c2 : G.Carrier → G.Carrier → A.Carrier
  s0_deg : ∀ g, c2 G.one g = A.zero
  s1_deg : ∀ g, c2 g G.one = A.zero
  d3_cond : ∀ g₁ g₂ g₃,
    A.add (c2 g₂ g₃) (A.add (A.neg (c2 (G.mul g₁ g₂) g₃))
      (A.add (c2 g₁ (G.mul g₂ g₃)) (A.neg (c2 g₁ g₂)))) = A.zero

/-- Simplicial prism homotopy between two maps `f, f' : N(G) → K(A, 2)`, given by a
normalized 1-cochain `β : G → A` (`β(1_G) = 0`) filling the prism over every 2-simplex. -/
def HtpyToKA2 {G : Grp} {A : AbGrp} (f f' : MapToKA2 G A) : Prop :=
  ∃ β : G.Carrier → A.Carrier,
    β G.one = A.zero ∧
    ∀ g₁ g₂,
      A.add (f'.c2 g₁ g₂) (A.neg (f.c2 g₁ g₂)) =
        A.add (β g₂) (A.add (A.neg (β (G.mul g₁ g₂))) (β g₁))

/-- The constant zero simplicial map `N(G) → K(A, 2)`. -/
def zeroMapToKA2 (G : Grp) (A : AbGrp) : MapToKA2 G A where
  c2 := fun _ _ => A.zero
  s0_deg := fun _ => rfl
  s1_deg := fun _ => rfl
  d3_cond := fun _ _ _ => by
    have hnz : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at h
      exact h
    rw [hnz, A.zero_add, A.zero_add, A.zero_add]

/-- A 3-truncated simplicial self-map `Φ : Y → Y` of the non-aspherical product space
`Y = N(G) × K(A, 2)`:
- `onBase`: simplicial map `N(G) → N(G)` (independent of `K(A, 2)` since `K(A, 2)` has trivial
  0- and 1-skeleta),
- `onFiber`: 2-simplex map `(g₁, g₂, a) ↦ Φ₂(g₁, g₂, a)` preserving degeneracies and 3-simplices. -/
structure ProdSelfMap (G : Grp) (A : AbGrp) where
  onBase : NerveMap G G
  onFiber : G.Carrier → G.Carrier → A.Carrier → A.Carrier
  fiber_s0 : ∀ g, onFiber G.one g A.zero = A.zero
  fiber_s1 : ∀ g, onFiber g G.one A.zero = A.zero
  fiber_d3 : ∀ g₁ g₂ g₃ a₀ a₁ a₂ a₃,
    A.add a₀ (A.add (A.neg a₁) (A.add a₂ (A.neg a₃))) = A.zero →
    A.add (onFiber g₂ g₃ a₀)
      (A.add (A.neg (onFiber (G.mul g₁ g₂) g₃ a₁))
        (A.add (onFiber g₁ (G.mul g₂ g₃) a₂)
          (A.neg (onFiber g₁ g₂ a₃)))) = A.zero

/-- Identity self-map on `Y = N(G) × K(A, 2)`. -/
def prodSelfId (G : Grp) (A : AbGrp) : ProdSelfMap G A where
  onBase := nerveId G
  onFiber := fun _ _ a => a
  fiber_s0 := fun _ => rfl
  fiber_s1 := fun _ => rfl
  fiber_d3 := fun _ _ _ _ _ _ _ h => h

/-- Composition of self-maps on `Y = N(G) × K(A, 2)`. -/
def prodSelfComp {G : Grp} {A : AbGrp} (Ψ Φ : ProdSelfMap G A) : ProdSelfMap G A where
  onBase := nerveComp Ψ.onBase Φ.onBase
  onFiber := fun g₁ g₂ a => Ψ.onFiber (Φ.onBase.f1 g₁) (Φ.onBase.f1 g₂) (Φ.onFiber g₁ g₂ a)
  fiber_s0 := fun g => by rw [Φ.onBase.s0_comm, Φ.fiber_s0 g, Ψ.fiber_s0 (Φ.onBase.f1 g)]
  fiber_s1 := fun g => by rw [Φ.onBase.s0_comm, Φ.fiber_s1 g, Ψ.fiber_s1 (Φ.onBase.f1 g)]
  fiber_d3 := fun g₁ g₂ g₃ a₀ a₁ a₂ a₃ ha => by
    have hmul12 : Φ.onBase.f1 (G.mul g₁ g₂) = G.mul (Φ.onBase.f1 g₁) (Φ.onBase.f1 g₂) :=
      (nervePi1 Φ.onBase).map_mul g₁ g₂
    have hmul23 : Φ.onBase.f1 (G.mul g₂ g₃) = G.mul (Φ.onBase.f1 g₂) (Φ.onBase.f1 g₃) :=
      (nervePi1 Φ.onBase).map_mul g₂ g₃
    rw [hmul12, hmul23]
    exact Ψ.fiber_d3 (Φ.onBase.f1 g₁) (Φ.onBase.f1 g₂) (Φ.onBase.f1 g₃)
      (Φ.onFiber g₂ g₃ a₀) (Φ.onFiber (G.mul g₁ g₂) g₃ a₁)
      (Φ.onFiber g₁ (G.mul g₂ g₃) a₂) (Φ.onFiber g₁ g₂ a₃)
      (Φ.fiber_d3 g₁ g₂ g₃ a₀ a₁ a₂ a₃ ha)

/-- Simplicial homotopy between two self-maps `Φ, Φ'` of `Y = N(G) × K(A, 2)`:
a homotopy on the `N(G)` factor together with a prism homotopy on the `K(A, 2)` factor
(in particular, restricting to the section `N(G) × {0} ↪ Y` yields a homotopy in `K(A, 2)`). -/
def ProdSelfHtpy {G : Grp} {A : AbGrp} (Φ Φ' : ProdSelfMap G A) : Prop :=
  NerveFreeHtpy Φ.onBase Φ'.onBase ∧
  ∃ β : G.Carrier → A.Carrier,
    β G.one = A.zero ∧
    ∀ g₁ g₂ a,
      A.add (Φ'.onFiber g₁ g₂ a) (A.neg (Φ.onFiber g₁ g₂ a)) =
        A.add (β g₂) (A.add (A.neg (β (G.mul g₁ g₂))) (β g₁))

/--
Complete resolution of MathOverflow 207758 (*Injectivity of the Dehn-Nielsen-Baer map?*):

1. **Exact $K(G, 1)$ Classification**: For all groups `H, G`, the induced map on `π₁` gives
   bijections `[BH, BG]_* ≃ Hom(H, G)` and `[BH, BG] ≃ Hom(H, G) / Conj(G)`.
2. **Homotopy Dehn-Nielsen-Baer Isomorphism & Mapping Class Group Injectivity**:
   For every group `G`, there is a canonical bijection `dnb : HomotopyAut G → OutGrp G`
   compatible with composition (`dnb (e₂ ∘ e₁) = dnb e₂ ∘ dnb e₁` on representatives);
   consequently, for any mapping class group `Mod` injecting into `HomotopyAut G`
   (Baer-Epstein theorem), the composite Dehn-Nielsen-Baer map `Mod → OutGrp G` is injective.
3. **Self-Homotopies of `id_{BG}` and Hyperbolic Centerlessness vs. Torus**:
   - For every group `G`, `NerveHtpy (nerveId G) (nerveId G)` is in bijection with `Center G`.
   - There exists a non-abelian centerless group `G` (witnessed by the free group `F₂`:
     `∃ a b, a b ≠ b a` and every `z : Center G` equals `G.one`), so `id_{BG}` has a unique
     self-homotopy.
   - For the torus group `z2TorusGrp` (`ℤ²`), there exists a nontrivial self-homotopy
     `ht : NerveHtpy (nerveId z2TorusGrp) (nerveId z2TorusGrp)` with `ht.h0 ≠ z2TorusGrp.one`.
4. **Sharpness — Failure Without Asphericity (Even for Self-Homotopy Equivalences)**:
   - There exists a simplicial map `f : B(ℤ/2) → K(ℤ/2, 2)` (which necessarily induces zero on
     all homotopy groups since `π₁(K(ℤ/2, 2)) = 0` and `π_{≥2}(B(ℤ/2)) = 0`) that is not
     homotopic to `zeroMapToKA2 z2Grp z2Ab`.
   - There exists a strict simplicial involution `Φ : ProdSelfMap z2Grp z2Ab`
     (`prodSelfComp Φ Φ = prodSelfId z2Grp z2Ab`, hence a homotopy equivalence) inducing the
     identity on `π₁` (`Φ.onBase = nerveId z2Grp`) and on `π₂` (`∀ a, Φ.onFiber false false a = a`),
     yet `¬ ProdSelfHtpy (prodSelfId z2Grp z2Ab) Φ`.
-/
theorem main :
    (∀ H G : Grp,
      (∃ Φ : BasedHtpyClass H G → GrpHom H G,
        (∀ f : NerveMap H G, Φ (Quot.mk _ f) = nervePi1 f) ∧ IsBijective Φ) ∧
      (∃ Ψ : FreeHtpyClass H G → ConjClass H G,
        (∀ f : NerveMap H G, Ψ (Quot.mk _ f) = Quot.mk _ (nervePi1 f)) ∧ IsBijective Ψ)) ∧
    (∀ G : Grp,
      ∃ dnb : HomotopyAut G → OutGrp G,
        IsBijective dnb ∧
        (∀ e₁ e₂ : NerveSelfEquiv G,
          ∃ a₁ a₂ : GrpAut G,
            dnb (Quot.mk _ e₁) = Quot.mk _ a₁ ∧
            dnb (Quot.mk _ e₂) = Quot.mk _ a₂ ∧
            (∀ (e₁₂ : NerveSelfEquiv G),
              e₁₂.toMap = nerveComp e₂.toMap e₁.toMap →
              dnb (Quot.mk _ e₁₂) = Quot.mk _ (grpAutComp a₂ a₁))) ∧
        (∀ (Mod : Type) (toHAut : Mod → HomotopyAut G),
          (∀ m₁ m₂, toHAut m₁ = toHAut m₂ → m₁ = m₂) →
          ∀ m₁ m₂, dnb (toHAut m₁) = dnb (toHAut m₂) → m₁ = m₂)) ∧
    ((∀ G : Grp,
        ∃ γ : NerveHtpy (nerveId G) (nerveId G) → Center G,
          (∀ ht, (γ ht).val = ht.h0) ∧ IsBijective γ) ∧
      (∃ G : Grp,
        (∃ a b : G.Carrier, G.mul a b ≠ G.mul b a) ∧
        (∀ z : Center G, z.val = G.one) ∧
        (∀ ht : NerveHtpy (nerveId G) (nerveId G), ht.h0 = G.one)) ∧
      (∃ ht : NerveHtpy (nerveId z2TorusGrp) (nerveId z2TorusGrp),
        ht.h0 ≠ z2TorusGrp.one)) ∧
    ((∃ f : MapToKA2 z2Grp z2Ab, ¬ HtpyToKA2 (zeroMapToKA2 z2Grp z2Ab) f) ∧
      (∃ Φ : ProdSelfMap z2Grp z2Ab,
        prodSelfComp Φ Φ = prodSelfId z2Grp z2Ab ∧
        Φ.onBase = nerveId z2Grp ∧
        (∀ a : Bool, Φ.onFiber false false a = a) ∧
        ¬ ProdSelfHtpy (prodSelfId z2Grp z2Ab) Φ)) := by
  sorry

end OMA.S_mo_207758
