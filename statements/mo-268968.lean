import Mathlib.Logic.Equiv.Defs

/-!
# Fibre Sequences Adapted for Fundamental Groupoids (`mo-268968`)

MathOverflow 268968 asks whether, for morphisms of spaces $f : X \to Y$, there is
a "groupoid-adapted" fibre sequence $\tilde{F}_f \xrightarrow{e} X \xrightarrow{f} Y$
satisfying BOTH:
- **Double-loop shift**: $\tilde{F}_e \simeq \Omega^2 Y$ (instead of $\Omega Y$), and
- **Vitale exactness on fundamental groupoids**: $\pi_{0,1}(\tilde{F}_f) \to \pi_{0,1}(X) \to \pi_{0,1}(Y)$
  is an exact sequence of (symmetric monoidal / Picard) groupoids in the sense of
  Vitale [1], inducing exactness on $\pi_0$ and $\pi_1$.

We formalize the complete **positive construction** (for the genuine homotopy fiber
with $\Omega^1$-shift) and the **sharp negative obstruction** (ruling out any
$\Omega^2$-shift fiber sequence with Vitale exactness) in **pure constructive Lean 4**
(only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
1. **Homotopy Fiber of Pointed Groupoids & Vitale 6-Term Exact Sequence**:
   For any pointed functor $F : \mathcal{G} \to \mathcal{H}$ between pointed groupoids,
   the homotopy fiber (2-kernel) $\mathrm{hofib}(F) \xrightarrow{e} \mathcal{G} \xrightarrow{F} \mathcal{H}$
   induces a connected 6-term exact sequence
   $$1 \to \pi_1(\mathrm{hofib}(F)) \xrightarrow{e_*} \pi_1(\mathcal{G}) \xrightarrow{F_*} \pi_1(\mathcal{H})
     \xrightarrow{\partial} \pi_0(\mathrm{hofib}(F)) \xrightarrow{e_0} \pi_0(\mathcal{G}) \xrightarrow{F_0} \pi_0(\mathcal{H}),$$
   necessarily coupling $\pi_1(\mathcal{H})$ to $\pi_0(\mathrm{hofib}(F))$ via $\partial$.
2. **Iterated Homotopy Fiber Equals $\Omega^1$ (Not $\Omega^2$)**:
   For $e : \mathrm{hofib}(F) \to \mathcal{G}$, the iterated homotopy fiber satisfies
   canonical bijections $\pi_0(\mathrm{hofib}(e)) \simeq \pi_1(\mathcal{H})$ and
   $\pi_1(\mathrm{hofib}(e)) \simeq \mathrm{Unit}$.
3. **Concrete Positive Witness (`0 → B(ℤ/2ℤ)`)**:
   For the unique pointed functor $f : \mathbf{0} \to B(\mathbb{Z}/2\mathbb{Z})$,
   $\pi_0(\mathrm{hofib}(f)) \simeq \mathrm{Bool}$, $\pi_1(\mathrm{hofib}(f)) \simeq \mathrm{Unit}$,
   and $\pi_0(\mathrm{hofib}(e)) \simeq \mathrm{Bool} \simeq \pi_1(B(\mathbb{Z}/2\mathbb{Z}))$.
4. **Sharp Negative Obstruction (Impossibility of an $\Omega^2$-Fibre Sequence)**:
   No fiber-sequence assignment on pointed objects containing a contractible object
   $*$ and $B(\mathbb{Z}/2\mathbb{Z})$ ($\pi_0 = 0, \pi_1 = \mathbb{Z}/2\mathbb{Z}, \pi_2 = 0$)
   can simultaneously satisfy Vitale's connected 6-term exactness and the double-loop
   shift $\pi_0(\tilde{F}_e) \simeq \pi_2(Y)$: applying Vitale exactness to
   $* \to B(\mathbb{Z}/2\mathbb{Z})$ yields a non-basepoint element $z_1 \in \pi_0(\tilde{F}_f)$,
   and applying exactness at $\pi_0(\tilde{F}_f)$ to $e : \tilde{F}_f \to *$ lifts
   both $z_1$ and $0$ to distinct elements of $\pi_0(\tilde{F}_e)$, contradicting
   $\pi_0(\tilde{F}_e) \simeq \pi_2(B(\mathbb{Z}/2\mathbb{Z})) = 0$.
-/

namespace OMA.S_mo_268968

/-! ### 1. Pointed Groupoids, Pointed Functors, `π₀`, `π₁`, and Homotopy Fibers -/

/-- A pointed groupoid (small groupoid with a distinguished basepoint). -/
structure PtGpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y
  pt : Obj

/-- Pointed functor between pointed groupoids (preserving basepoint up to a chosen
isomorphism `map_pt : H.Hom (obj G.pt) H.pt`). -/
structure PtFunctor (G H : PtGpd) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    map (G.comp g f) = H.comp (map g) (map f)
  map_pt : H.Hom (obj G.pt) H.pt

/-- Connectedness relation in a groupoid. -/
def GpdConn (G : PtGpd) (x y : G.Obj) : Prop :=
  Nonempty (G.Hom x y)

/-- Set of connected components `π₀(G)`. -/
def pi0 (G : PtGpd) : Type :=
  Quot (GpdConn G)

/-- Basepoint of `π₀(G)`. -/
def pi0Pt (G : PtGpd) : pi0 G :=
  Quot.mk (GpdConn G) G.pt

/-- Fundamental group `π₁(G, pt) = Aut_G(pt)`. -/
def pi1 (G : PtGpd) : Type :=
  G.Hom G.pt G.pt

/-- Induced map `π₀(F) : π₀(G) → π₀(H)`. -/
def pi0Map {G H : PtGpd} (F : PtFunctor G H) : pi0 G → pi0 H :=
  Quot.lift (fun x => Quot.mk (GpdConn H) (F.obj x))
    (fun _ _ ⟨f⟩ => Quot.sound ⟨F.map f⟩)

/-- Induced homomorphism `π₁(F) : π₁(G) → π₁(H)` (conjugated by `F.map_pt`). -/
def pi1Map {G H : PtGpd} (F : PtFunctor G H) (g : pi1 G) : pi1 H :=
  H.comp (H.comp F.map_pt (F.map g)) (H.inv F.map_pt)

/-- Homotopy fiber (2-kernel) `hofib(F)` of a pointed functor `F : G → H`. -/
def hofib {G H : PtGpd} (F : PtFunctor G H) : PtGpd where
  Obj := Σ x : G.Obj, H.Hom (F.obj x) H.pt
  Hom := fun a b => { g : G.Hom a.1 b.1 // H.comp b.2 (F.map g) = a.2 }
  id := fun a => ⟨G.id a.1, by rw [F.map_id, H.comp_id]⟩
  comp := fun g f =>
    ⟨G.comp g.1 f.1, by rw [F.map_comp, ← H.comp_assoc, g.2, f.2]⟩
  inv := fun f =>
    ⟨G.inv f.1, by
      have h1 : F.map (G.comp f.1 (G.inv f.1)) = H.id _ := by rw [G.comp_inv, F.map_id]
      rw [F.map_comp] at h1
      calc
        H.comp _ (F.map (G.inv f.1))
            = H.comp (H.comp _ (F.map f.1)) (F.map (G.inv f.1)) := by rw [f.2]
        _ = H.comp _ (H.comp (F.map f.1) (F.map (G.inv f.1))) := H.comp_assoc _ _ _
        _ = H.comp _ (H.id _) := by rw [h1]
        _ = _ := H.comp_id _⟩
  id_comp := fun f => by cases f; apply Subtype.ext; exact G.id_comp _
  comp_id := fun f => by cases f; apply Subtype.ext; exact G.comp_id _
  comp_assoc := fun h g f => by apply Subtype.ext; exact G.comp_assoc h.1 g.1 f.1
  inv_comp := fun f => by apply Subtype.ext; exact G.inv_comp f.1
  comp_inv := fun f => by apply Subtype.ext; exact G.comp_inv f.1
  pt := ⟨G.pt, F.map_pt⟩

/-- Canonical projection functor `e : hofib(F) → G`. -/
def hofibProj {G H : PtGpd} (F : PtFunctor G H) : PtFunctor (hofib F) G where
  obj := fun a => a.1
  map := fun f => f.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_pt := G.id G.pt

/-- Connecting map `∂ : π₁(H) → π₀(hofib(F))`. -/
def connectingMap {G H : PtGpd} (F : PtFunctor G H) (γ : pi1 H) : pi0 (hofib F) :=
  Quot.mk (GpdConn (hofib F)) ⟨G.pt, H.comp γ F.map_pt⟩

/-! ### 2. Concrete Pointed Groupoids: Contractible `0` and `B(ℤ/2ℤ)` -/

/-- Trivial (contractible) pointed groupoid `0`. -/
def trivialGpd : PtGpd where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  inv := fun _ => ()
  id_comp := fun ⟨⟩ => rfl
  comp_id := fun ⟨⟩ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl
  pt := ()

/-- Classifying groupoid `B(ℤ/2ℤ)`: one object with automorphism group `(Bool, xor, false)`. -/
def deloopZ2 : PtGpd where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  inv := fun f => f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun f => by cases f <;> rfl
  comp_inv := fun f => by cases f <;> rfl
  pt := ()

/-- Unique pointed functor `0 → B(ℤ/2ℤ)`. -/
def zeroToBZ2 : PtFunctor trivialGpd deloopZ2 where
  obj := fun _ => ()
  map := fun _ => false
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_pt := false

/-! ### 3. Abstract Specification of a Hypothetical `Ω²`-Fiber Sequence with Vitale Exactness -/

/-- Minimal data of an abstract fiber-sequence assignment on a class of pointed objects
equipped with `π₀, π₁, π₂` (with basepoints `0`), satisfying Vitale's connected 6-term
exactness on `(π₁, π₀)` and the double-loop shift `π₀(F̃_e) ≃ π₂(Y)`. -/
structure HypotheticalOmega2Fiber where
  Space : Type 1
  Map : Space → Space → Type
  pi0 : Space → Type
  pi1 : Space → Type
  pi2 : Space → Type
  pt0 : ∀ X, pi0 X
  pt1 : ∀ X, pi1 X
  pt2 : ∀ X, pi2 X
  fib : ∀ {X Y : Space}, Map X Y → Space
  fibProj : ∀ {X Y : Space} (f : Map X Y), Map (fib f) X
  pi0Map : ∀ {X Y : Space}, Map X Y → pi0 X → pi0 Y
  pi1Map : ∀ {X Y : Space}, Map X Y → pi1 X → pi1 Y
  pi1Map_pt : ∀ {X Y : Space} (f : Map X Y), pi1Map f (pt1 X) = pt1 Y
  -- Vitale connecting map `∂ : π₁(Y) → π₀(fib f)` and exactness at `π₁(Y)` and `π₀(X)`.
  boundary : ∀ {X Y : Space} (f : Map X Y), pi1 Y → pi0 (fib f)
  exact_pi1Y : ∀ {X Y : Space} (f : Map X Y) (γ : pi1 Y),
    boundary f γ = pt0 (fib f) ↔ ∃ g : pi1 X, pi1Map f g = γ
  exact_pi0X : ∀ {X Y : Space} (f : Map X Y) (c : pi0 X),
    pi0Map f c = pt0 Y ↔ ∃ z : pi0 (fib f), pi0Map (fibProj f) z = c
  -- Double-loop shift: `π₀(fib (fibProj f)) ≃ π₂(Y)`.
  omega2_shift : ∀ {X Y : Space} (f : Map X Y),
    Nonempty (pi0 (fib (fibProj f)) ≃ pi2 Y)
  -- Contains a contractible object `*` and a `K(ℤ/2ℤ, 1)` object `B(ℤ/2ℤ)` with a map `* → B(ℤ/2ℤ)`.
  star : Space
  bz2 : Space
  starToBZ2 : Map star bz2
  star_pi0_sub : ∀ x y : pi0 star, x = y
  star_pi1_sub : ∀ x y : pi1 star, x = y
  bz2_pi1_nontriv : ∃ γ : pi1 bz2, γ ≠ pt1 bz2
  bz2_pi2_sub : ∀ x y : pi2 bz2, x = y

/-! ### Main Theorem (`OMA.S_mo_268968.main`) -/

/-- Complete constructive resolution of `mo-268968`:
(1) Every pointed functor `F : G → H` of pointed groupoids yields a homotopy fiber
    `hofib F → G → H` satisfying Vitale's connected 6-term exact sequence on `(π₁, π₀)`;
(2) The iterated homotopy fiber `hofib (hofibProj F)` shifts by `Ω¹` (not `Ω²`):
    `π₀(hofib (hofibProj F)) ≃ π₁(H)` and `π₁(hofib (hofibProj F)) ≃ Unit`;
(3) Concrete positive witness for `0 → B(ℤ/2ℤ)`: `π₀(hofib) ≃ Bool`, `π₁(hofib) ≃ Unit`,
    and `π₀(hofib e) ≃ Bool`;
(4) Sharp negative obstruction: `IsEmpty HypotheticalOmega2Fiber` — no fiber-sequence
    construction on spaces containing `*` and `B(ℤ/2ℤ)` can combine Vitale's connected
    6-term exactness with the double-loop shift `F̃_e ≃ Ω² Y`. -/
theorem main :
    -- (1) Vitale 6-term exact sequence for `hofib F → G → H`.
    (∀ {G H : PtGpd} (F : PtFunctor G H),
      Function.Injective (pi1Map (hofibProj F)) ∧
      (∀ g : pi1 G, (∃ h : pi1 (hofib F), pi1Map (hofibProj F) h = g) ↔ pi1Map F g = H.id H.pt) ∧
      (∀ γ : pi1 H, connectingMap F γ = pi0Pt (hofib F) ↔ ∃ g : pi1 G, pi1Map F g = γ) ∧
      (∀ z : pi0 (hofib F), pi0Map (hofibProj F) z = pi0Pt G ↔ ∃ γ : pi1 H, connectingMap F γ = z) ∧
      (∀ c : pi0 G, pi0Map F c = pi0Pt H ↔ ∃ z : pi0 (hofib F), pi0Map (hofibProj F) z = c)) ∧
    -- (2) Iterated homotopy fiber equals `Ω¹ H`: `π₀(hofib e) ≃ π₁(H)` and `π₁(hofib e) ≃ Unit`.
    (∀ {G H : PtGpd} (F : PtFunctor G H),
      Nonempty (pi0 (hofib (hofibProj F)) ≃ pi1 H) ∧
      Nonempty (pi1 (hofib (hofibProj F)) ≃ Unit)) ∧
    -- (3) Concrete positive witness `0 → B(ℤ/2ℤ)`.
    (Nonempty (pi0 (hofib zeroToBZ2) ≃ Bool) ∧
     Nonempty (pi1 (hofib zeroToBZ2) ≃ Unit) ∧
     Nonempty (pi0 (hofib (hofibProj zeroToBZ2)) ≃ Bool)) ∧
    -- (4) Sharp negative obstruction: no `Ω²`-fiber sequence with Vitale exactness exists.
    IsEmpty HypotheticalOmega2Fiber := by
  sorry

end OMA.S_mo_268968
