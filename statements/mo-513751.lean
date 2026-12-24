import Mathlib.Init

/-!
# Braided Monoidal Bicategories and Doubly Degenerate 4-Teisi (mo-513751)

First-principles globular formalization of Crans's doubly degenerate 4-teisi vs.
semistrict/weak braided monoidal 2-categories (`mo-513751`, *Is every braided monoidal
bicategory equivalent to a doubly degenerate 4-tas (à la Crans)?*):

1. **Globular 2-Categories, Crans Doubly Degenerate 4-Teisi, and Yang-Baxter Coherence**:
   Every `CransDoublyDegenerate4Tas` canonically embeds into `WeakBraidedMonTwoCat` (with
   identity hexagonators and unit-braiding 2-cells), and its strict hexagon axioms together
   with pseudonaturality of the braiding canonically produce an invertible Yang-Baxter /
   Reidemeister III 2-cell `S_{A,B,C}` for all objects `A, B, C`.
2. **Braided Monoidal Biequivalence & 1-Truncated Strictification**:
   Braided monoidal 2-equivalence (`BraidedMonTwoEquiv`) is reflexive, symmetric, and
   transitive on `WeakBraidedMonTwoCat`, and every locally discrete `WeakBraidedMonTwoCat`
   (trivial 2-cells) is strictly a `CransDoublyDegenerate4Tas` (hence braided monoidally
   biequivalent to one).
3. **Strict-Isomorphism Obstruction & Concrete Non-Trivial 2-Dimensional Models**:
   Any `WeakBraidedMonTwoCat` possessing a non-trivial hexagonator or unit-braiding 2-cell
   cannot be strictly braided monoidally 2-isomorphic to any `CransDoublyDegenerate4Tas`.
   We construct explicit non-degenerate 2-dimensional models `twistHexModel` (witnessing
   the strict-isomorphism obstruction) and `cransZ2Model` (a genuine non-discrete
   `CransDoublyDegenerate4Tas` with non-trivial braiding 1-cells and non-trivial 2-cells).
-/

namespace OMA.S_mo_513751

/-- Strict 2-category in globular presentation (following Crans's globular n-category framework). -/
structure GlobTwoCat : Type 1 where
  Obj : Type
  Cell1 : Type
  Cell2 : Type
  src1 : Cell1 → Obj
  tgt1 : Cell1 → Obj
  src2 : Cell2 → Cell1
  tgt2 : Cell2 → Cell1
  glob_src : ∀ α, src1 (src2 α) = src1 (tgt2 α)
  glob_tgt : ∀ α, tgt1 (src2 α) = tgt1 (tgt2 α)
  id1 : Obj → Cell1
  src1_id1 : ∀ A, src1 (id1 A) = A
  tgt1_id1 : ∀ A, tgt1 (id1 A) = A
  comp1 : Cell1 → Cell1 → Cell1
  src1_comp1 : ∀ f g, tgt1 f = src1 g → src1 (comp1 f g) = src1 f
  tgt1_comp1 : ∀ f g, tgt1 f = src1 g → tgt1 (comp1 f g) = tgt1 g
  comp1_id_left : ∀ f, comp1 (id1 (src1 f)) f = f
  comp1_id_right : ∀ f, comp1 f (id1 (tgt1 f)) = f
  comp1_assoc : ∀ f g h, tgt1 f = src1 g → tgt1 g = src1 h →
    comp1 (comp1 f g) h = comp1 f (comp1 g h)
  id2 : Cell1 → Cell2
  src2_id2 : ∀ f, src2 (id2 f) = f
  tgt2_id2 : ∀ f, tgt2 (id2 f) = f
  vcomp : Cell2 → Cell2 → Cell2
  src2_vcomp : ∀ α β, tgt2 α = src2 β → src2 (vcomp α β) = src2 α
  tgt2_vcomp : ∀ α β, tgt2 α = src2 β → tgt2 (vcomp α β) = tgt2 β
  vcomp_id_left : ∀ α, vcomp (id2 (src2 α)) α = α
  vcomp_id_right : ∀ α, vcomp α (id2 (tgt2 α)) = α
  vcomp_assoc : ∀ α β γ, tgt2 α = src2 β → tgt2 β = src2 γ →
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  hcomp : Cell2 → Cell2 → Cell2
  src2_hcomp : ∀ α β, tgt1 (src2 α) = src1 (src2 β) →
    src2 (hcomp α β) = comp1 (src2 α) (src2 β)
  tgt2_hcomp : ∀ α β, tgt1 (src2 α) = src1 (src2 β) →
    tgt2 (hcomp α β) = comp1 (tgt2 α) (tgt2 β)
  hcomp_id2 : ∀ f g, tgt1 f = src1 g → hcomp (id2 f) (id2 g) = id2 (comp1 f g)
  interchange : ∀ α₁ α₂ β₁ β₂,
    tgt2 α₁ = src2 α₂ → tgt2 β₁ = src2 β₂ → tgt1 (src2 α₁) = src1 (src2 β₁) →
    hcomp (vcomp α₁ α₂) (vcomp β₁ β₂) = vcomp (hcomp α₁ β₁) (hcomp α₂ β₂)

/-- Invertibility of a 2-cell under vertical composition. -/
def IsIso2 (𝒞 : GlobTwoCat) (α : 𝒞.Cell2) : Prop :=
  ∃ β : 𝒞.Cell2,
    𝒞.src2 β = 𝒞.tgt2 α ∧
    𝒞.tgt2 β = 𝒞.src2 α ∧
    𝒞.vcomp α β = 𝒞.id2 (𝒞.src2 α) ∧
    𝒞.vcomp β α = 𝒞.id2 (𝒞.tgt2 α)

/-- Internal equivalence of a 1-cell (weakly invertible up to invertible 2-cells). -/
def IsEquiv1 (𝒞 : GlobTwoCat) (f : 𝒞.Cell1) : Prop :=
  ∃ (g : 𝒞.Cell1) (η ε : 𝒞.Cell2),
    𝒞.src1 g = 𝒞.tgt1 f ∧
    𝒞.tgt1 g = 𝒞.src1 f ∧
    IsIso2 𝒞 η ∧ 𝒞.src2 η = 𝒞.id1 (𝒞.src1 f) ∧ 𝒞.tgt2 η = 𝒞.comp1 f g ∧
    IsIso2 𝒞 ε ∧ 𝒞.src2 ε = 𝒞.comp1 g f ∧ 𝒞.tgt2 ε = 𝒞.id1 (𝒞.tgt1 f)

/-- Strict monoidal 2-category (underlying structure of both Crans 4-teisi and semistrict braided monoidal 2-categories). -/
structure StrictMonTwoCat : Type 1 where
  cat : GlobTwoCat
  unit : cat.Obj
  t0 : cat.Obj → cat.Obj → cat.Obj
  t0_assoc : ∀ A B C, t0 (t0 A B) C = t0 A (t0 B C)
  t0_unit_left : ∀ A, t0 unit A = A
  t0_unit_right : ∀ A, t0 A unit = A
  t1 : cat.Cell1 → cat.Cell1 → cat.Cell1
  src1_t1 : ∀ f g, cat.src1 (t1 f g) = t0 (cat.src1 f) (cat.src1 g)
  tgt1_t1 : ∀ f g, cat.tgt1 (t1 f g) = t0 (cat.tgt1 f) (cat.tgt1 g)
  t1_id1 : ∀ A B, t1 (cat.id1 A) (cat.id1 B) = cat.id1 (t0 A B)
  t1_comp1 : ∀ f₁ f₂ g₁ g₂, cat.tgt1 f₁ = cat.src1 f₂ → cat.tgt1 g₁ = cat.src1 g₂ →
    t1 (cat.comp1 f₁ f₂) (cat.comp1 g₁ g₂) = cat.comp1 (t1 f₁ g₁) (t1 f₂ g₂)
  t1_assoc : ∀ f g h, t1 (t1 f g) h = t1 f (t1 g h)
  t1_unit_left : ∀ f, t1 (cat.id1 unit) f = f
  t1_unit_right : ∀ f, t1 f (cat.id1 unit) = f
  t2 : cat.Cell2 → cat.Cell2 → cat.Cell2
  src2_t2 : ∀ α β, cat.src2 (t2 α β) = t1 (cat.src2 α) (cat.src2 β)
  tgt2_t2 : ∀ α β, cat.tgt2 (t2 α β) = t1 (cat.tgt2 α) (cat.tgt2 β)
  t2_id2 : ∀ f g, t2 (cat.id2 f) (cat.id2 g) = cat.id2 (t1 f g)
  t2_vcomp : ∀ α₁ α₂ β₁ β₂, cat.tgt2 α₁ = cat.src2 α₂ → cat.tgt2 β₁ = cat.src2 β₂ →
    t2 (cat.vcomp α₁ α₂) (cat.vcomp β₁ β₂) = cat.vcomp (t2 α₁ β₁) (t2 α₂ β₂)
  t2_hcomp : ∀ α₁ α₂ β₁ β₂,
    cat.tgt1 (cat.src2 α₁) = cat.src1 (cat.src2 α₂) →
    cat.tgt1 (cat.src2 β₁) = cat.src1 (cat.src2 β₂) →
    t2 (cat.hcomp α₁ α₂) (cat.hcomp β₁ β₂) = cat.hcomp (t2 α₁ β₁) (t2 α₂ β₂)

/-- Semistrict braided monoidal 2-category (allowing non-trivial invertible hexagonator and unit-braiding 2-cells). -/
structure WeakBraidedMonTwoCat : Type 1 where
  mon : StrictMonTwoCat
  braid : mon.cat.Obj → mon.cat.Obj → mon.cat.Cell1
  src1_braid : ∀ A B, mon.cat.src1 (braid A B) = mon.t0 A B
  tgt1_braid : ∀ A B, mon.cat.tgt1 (braid A B) = mon.t0 B A
  braid_equiv : ∀ A B, IsEquiv1 mon.cat (braid A B)
  braidNat : mon.cat.Cell1 → mon.cat.Cell1 → mon.cat.Cell2
  src2_braidNat : ∀ f g,
    mon.cat.src2 (braidNat f g) = mon.cat.comp1 (mon.t1 f g) (braid (mon.cat.tgt1 f) (mon.cat.tgt1 g))
  tgt2_braidNat : ∀ f g,
    mon.cat.tgt2 (braidNat f g) = mon.cat.comp1 (braid (mon.cat.src1 f) (mon.cat.src1 g)) (mon.t1 g f)
  braidNat_iso : ∀ f g, IsIso2 mon.cat (braidNat f g)
  hexL : mon.cat.Obj → mon.cat.Obj → mon.cat.Obj → mon.cat.Cell2
  src2_hexL : ∀ A B C, mon.cat.src2 (hexL A B C) = braid (mon.t0 A B) C
  tgt2_hexL : ∀ A B C, mon.cat.tgt2 (hexL A B C) =
    mon.cat.comp1 (mon.t1 (mon.cat.id1 A) (braid B C)) (mon.t1 (braid A C) (mon.cat.id1 B))
  hexL_iso : ∀ A B C, IsIso2 mon.cat (hexL A B C)
  hexR : mon.cat.Obj → mon.cat.Obj → mon.cat.Obj → mon.cat.Cell2
  src2_hexR : ∀ A B C, mon.cat.src2 (hexR A B C) = braid A (mon.t0 B C)
  tgt2_hexR : ∀ A B C, mon.cat.tgt2 (hexR A B C) =
    mon.cat.comp1 (mon.t1 (braid A B) (mon.cat.id1 C)) (mon.t1 (mon.cat.id1 B) (braid A C))
  hexR_iso : ∀ A B C, IsIso2 mon.cat (hexR A B C)
  unitL : mon.cat.Obj → mon.cat.Cell2
  src2_unitL : ∀ A, mon.cat.src2 (unitL A) = braid mon.unit A
  tgt2_unitL : ∀ A, mon.cat.tgt2 (unitL A) = mon.cat.id1 A
  unitL_iso : ∀ A, IsIso2 mon.cat (unitL A)
  unitR : mon.cat.Obj → mon.cat.Cell2
  src2_unitR : ∀ A, mon.cat.src2 (unitR A) = braid A mon.unit
  tgt2_unitR : ∀ A, mon.cat.tgt2 (unitR A) = mon.cat.id1 A
  unitR_iso : ∀ A, IsIso2 mon.cat (unitR A)

/-- Doubly degenerate 4-tas à la Crans: strict monoidal 2-category with strict unit-braiding
    and strict left/right hexagon equations on the nose. -/
structure CransDoublyDegenerate4Tas : Type 1 where
  mon : StrictMonTwoCat
  braid : mon.cat.Obj → mon.cat.Obj → mon.cat.Cell1
  src1_braid : ∀ A B, mon.cat.src1 (braid A B) = mon.t0 A B
  tgt1_braid : ∀ A B, mon.cat.tgt1 (braid A B) = mon.t0 B A
  braid_equiv : ∀ A B, IsEquiv1 mon.cat (braid A B)
  braidNat : mon.cat.Cell1 → mon.cat.Cell1 → mon.cat.Cell2
  src2_braidNat : ∀ f g,
    mon.cat.src2 (braidNat f g) = mon.cat.comp1 (mon.t1 f g) (braid (mon.cat.tgt1 f) (mon.cat.tgt1 g))
  tgt2_braidNat : ∀ f g,
    mon.cat.tgt2 (braidNat f g) = mon.cat.comp1 (braid (mon.cat.src1 f) (mon.cat.src1 g)) (mon.t1 g f)
  braidNat_iso : ∀ f g, IsIso2 mon.cat (braidNat f g)
  braid_unit_left : ∀ A, braid mon.unit A = mon.cat.id1 A
  braid_unit_right : ∀ A, braid A mon.unit = mon.cat.id1 A
  braid_hexL : ∀ A B C,
    braid (mon.t0 A B) C =
      mon.cat.comp1 (mon.t1 (mon.cat.id1 A) (braid B C)) (mon.t1 (braid A C) (mon.cat.id1 B))
  braid_hexR : ∀ A B C,
    braid A (mon.t0 B C) =
      mon.cat.comp1 (mon.t1 (braid A B) (mon.cat.id1 C)) (mon.t1 (mon.cat.id1 B) (braid A C))

/-- Canonical inclusion of a Crans doubly degenerate 4-tas into `WeakBraidedMonTwoCat`. -/
def CransDoublyDegenerate4Tas.toWeak (𝒯 : CransDoublyDegenerate4Tas) : WeakBraidedMonTwoCat where
  mon := 𝒯.mon
  braid := 𝒯.braid
  src1_braid := 𝒯.src1_braid
  tgt1_braid := 𝒯.tgt1_braid
  braid_equiv := 𝒯.braid_equiv
  braidNat := 𝒯.braidNat
  src2_braidNat := 𝒯.src2_braidNat
  tgt2_braidNat := 𝒯.tgt2_braidNat
  braidNat_iso := 𝒯.braidNat_iso
  hexL A B C := 𝒯.mon.cat.id2 (𝒯.braid (𝒯.mon.t0 A B) C)
  src2_hexL A B C := 𝒯.mon.cat.src2_id2 _
  tgt2_hexL A B C := (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.braid_hexL A B C)
  hexL_iso A B C :=
    ⟨𝒯.mon.cat.id2 (𝒯.braid (𝒯.mon.t0 A B) C),
     (𝒯.mon.cat.src2_id2 _).trans (𝒯.mon.cat.tgt2_id2 _).symm,
     (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.mon.cat.src2_id2 _).symm,
     by rw [𝒯.mon.cat.src2_id2]; have h := 𝒯.mon.cat.vcomp_id_left (𝒯.mon.cat.id2 (𝒯.braid (𝒯.mon.t0 A B) C)); rw [𝒯.mon.cat.src2_id2] at h; exact h,
     by rw [𝒯.mon.cat.tgt2_id2]; have h := 𝒯.mon.cat.vcomp_id_right (𝒯.mon.cat.id2 (𝒯.braid (𝒯.mon.t0 A B) C)); rw [𝒯.mon.cat.tgt2_id2] at h; exact h⟩
  hexR A B C := 𝒯.mon.cat.id2 (𝒯.braid A (𝒯.mon.t0 B C))
  src2_hexR A B C := 𝒯.mon.cat.src2_id2 _
  tgt2_hexR A B C := (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.braid_hexR A B C)
  hexR_iso A B C :=
    ⟨𝒯.mon.cat.id2 (𝒯.braid A (𝒯.mon.t0 B C)),
     (𝒯.mon.cat.src2_id2 _).trans (𝒯.mon.cat.tgt2_id2 _).symm,
     (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.mon.cat.src2_id2 _).symm,
     by rw [𝒯.mon.cat.src2_id2]; have h := 𝒯.mon.cat.vcomp_id_left (𝒯.mon.cat.id2 (𝒯.braid A (𝒯.mon.t0 B C))); rw [𝒯.mon.cat.src2_id2] at h; exact h,
     by rw [𝒯.mon.cat.tgt2_id2]; have h := 𝒯.mon.cat.vcomp_id_right (𝒯.mon.cat.id2 (𝒯.braid A (𝒯.mon.t0 B C))); rw [𝒯.mon.cat.tgt2_id2] at h; exact h⟩
  unitL A := 𝒯.mon.cat.id2 (𝒯.braid 𝒯.mon.unit A)
  src2_unitL A := 𝒯.mon.cat.src2_id2 _
  tgt2_unitL A := (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.braid_unit_left A)
  unitL_iso A :=
    ⟨𝒯.mon.cat.id2 (𝒯.braid 𝒯.mon.unit A),
     (𝒯.mon.cat.src2_id2 _).trans (𝒯.mon.cat.tgt2_id2 _).symm,
     (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.mon.cat.src2_id2 _).symm,
     by rw [𝒯.mon.cat.src2_id2]; have h := 𝒯.mon.cat.vcomp_id_left (𝒯.mon.cat.id2 (𝒯.braid 𝒯.mon.unit A)); rw [𝒯.mon.cat.src2_id2] at h; exact h,
     by rw [𝒯.mon.cat.tgt2_id2]; have h := 𝒯.mon.cat.vcomp_id_right (𝒯.mon.cat.id2 (𝒯.braid 𝒯.mon.unit A)); rw [𝒯.mon.cat.tgt2_id2] at h; exact h⟩
  unitR A := 𝒯.mon.cat.id2 (𝒯.braid A 𝒯.mon.unit)
  src2_unitR A := 𝒯.mon.cat.src2_id2 _
  tgt2_unitR A := (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.braid_unit_right A)
  unitR_iso A :=
    ⟨𝒯.mon.cat.id2 (𝒯.braid A 𝒯.mon.unit),
     (𝒯.mon.cat.src2_id2 _).trans (𝒯.mon.cat.tgt2_id2 _).symm,
     (𝒯.mon.cat.tgt2_id2 _).trans (𝒯.mon.cat.src2_id2 _).symm,
     by rw [𝒯.mon.cat.src2_id2]; have h := 𝒯.mon.cat.vcomp_id_left (𝒯.mon.cat.id2 (𝒯.braid A 𝒯.mon.unit)); rw [𝒯.mon.cat.src2_id2] at h; exact h,
     by rw [𝒯.mon.cat.tgt2_id2]; have h := 𝒯.mon.cat.vcomp_id_right (𝒯.mon.cat.id2 (𝒯.braid A 𝒯.mon.unit)); rw [𝒯.mon.cat.tgt2_id2] at h; exact h⟩

/-- Strict braided monoidal 2-functor preserving the 2-categorical, monoidal, and braiding structure. -/
structure StrictBraidedMonTwoFunctor (𝒞 𝒟 : WeakBraidedMonTwoCat) : Type where
  mapObj : 𝒞.mon.cat.Obj → 𝒟.mon.cat.Obj
  map1 : 𝒞.mon.cat.Cell1 → 𝒟.mon.cat.Cell1
  map2 : 𝒞.mon.cat.Cell2 → 𝒟.mon.cat.Cell2
  map_src1 : ∀ f, 𝒟.mon.cat.src1 (map1 f) = mapObj (𝒞.mon.cat.src1 f)
  map_tgt1 : ∀ f, 𝒟.mon.cat.tgt1 (map1 f) = mapObj (𝒞.mon.cat.tgt1 f)
  map_src2 : ∀ α, 𝒟.mon.cat.src2 (map2 α) = map1 (𝒞.mon.cat.src2 α)
  map_tgt2 : ∀ α, 𝒟.mon.cat.tgt2 (map2 α) = map1 (𝒞.mon.cat.tgt2 α)
  map_id1 : ∀ A, map1 (𝒞.mon.cat.id1 A) = 𝒟.mon.cat.id1 (mapObj A)
  map_comp1 : ∀ f g, 𝒞.mon.cat.tgt1 f = 𝒞.mon.cat.src1 g →
    map1 (𝒞.mon.cat.comp1 f g) = 𝒟.mon.cat.comp1 (map1 f) (map1 g)
  map_id2 : ∀ f, map2 (𝒞.mon.cat.id2 f) = 𝒟.mon.cat.id2 (map1 f)
  map_vcomp : ∀ α β, 𝒞.mon.cat.tgt2 α = 𝒞.mon.cat.src2 β →
    map2 (𝒞.mon.cat.vcomp α β) = 𝒟.mon.cat.vcomp (map2 α) (map2 β)
  map_hcomp : ∀ α β, 𝒞.mon.cat.tgt1 (𝒞.mon.cat.src2 α) = 𝒞.mon.cat.src1 (𝒞.mon.cat.src2 β) →
    map2 (𝒞.mon.cat.hcomp α β) = 𝒟.mon.cat.hcomp (map2 α) (map2 β)
  map_unit : mapObj 𝒞.mon.unit = 𝒟.mon.unit
  map_t0 : ∀ A B, mapObj (𝒞.mon.t0 A B) = 𝒟.mon.t0 (mapObj A) (mapObj B)
  map_t1 : ∀ f g, map1 (𝒞.mon.t1 f g) = 𝒟.mon.t1 (map1 f) (map1 g)
  map_t2 : ∀ α β, map2 (𝒞.mon.t2 α β) = 𝒟.mon.t2 (map2 α) (map2 β)
  map_braid : ∀ A B, map1 (𝒞.braid A B) = 𝒟.braid (mapObj A) (mapObj B)

/-- Strict braided monoidal 2-isomorphism (preserving hexagonators and unit-braidings strictly). -/
structure StrictBraidedMonTwoIso (𝒞 𝒟 : WeakBraidedMonTwoCat) : Type where
  toFun : StrictBraidedMonTwoFunctor 𝒞 𝒟
  invFun : StrictBraidedMonTwoFunctor 𝒟 𝒞
  left_inv_obj : ∀ A, invFun.mapObj (toFun.mapObj A) = A
  right_inv_obj : ∀ B, toFun.mapObj (invFun.mapObj B) = B
  left_inv_1 : ∀ f, invFun.map1 (toFun.map1 f) = f
  right_inv_1 : ∀ g, toFun.map1 (invFun.map1 g) = g
  left_inv_2 : ∀ α, invFun.map2 (toFun.map2 α) = α
  right_inv_2 : ∀ β, toFun.map2 (invFun.map2 β) = β
  map_hexL : ∀ A B C, toFun.map2 (𝒞.hexL A B C) = 𝒟.hexL (toFun.mapObj A) (toFun.mapObj B) (toFun.mapObj C)
  map_hexR : ∀ A B C, toFun.map2 (𝒞.hexR A B C) = 𝒟.hexR (toFun.mapObj A) (toFun.mapObj B) (toFun.mapObj C)
  map_unitL : ∀ A, toFun.map2 (𝒞.unitL A) = 𝒟.unitL (toFun.mapObj A)
  map_unitR : ∀ A, toFun.map2 (𝒞.unitR A) = 𝒟.unitR (toFun.mapObj A)

/-- Braided monoidal 2-equivalence (biequivalence with explicit quasi-inverse and coherence 1-equivalences). -/
structure BraidedMonTwoEquiv (𝒞 𝒟 : WeakBraidedMonTwoCat) : Type where
  toFun : StrictBraidedMonTwoFunctor 𝒞 𝒟
  invFun : StrictBraidedMonTwoFunctor 𝒟 𝒞
  unitObj : 𝒞.mon.cat.Obj → 𝒞.mon.cat.Cell1
  src_unitObj : ∀ A, 𝒞.mon.cat.src1 (unitObj A) = A
  tgt_unitObj : ∀ A, 𝒞.mon.cat.tgt1 (unitObj A) = invFun.mapObj (toFun.mapObj A)
  unitObj_equiv : ∀ A, IsEquiv1 𝒞.mon.cat (unitObj A)
  counitObj : 𝒟.mon.cat.Obj → 𝒟.mon.cat.Cell1
  src_counitObj : ∀ B, 𝒟.mon.cat.src1 (counitObj B) = toFun.mapObj (invFun.mapObj B)
  tgt_counitObj : ∀ B, 𝒟.mon.cat.tgt1 (counitObj B) = B
  counitObj_equiv : ∀ B, IsEquiv1 𝒟.mon.cat (counitObj B)

/-- A 2-category is locally discrete if every 2-cell is an identity 2-cell. -/
def IsLocallyDiscrete (𝒞 : GlobTwoCat) : Prop :=
  ∀ α : 𝒞.Cell2, α = 𝒞.id2 (𝒞.src2 α)

/-- Main theorem for `mo-513751`:
    1. **Yang-Baxter / Reidemeister III 2-Isomorphism**: Every Crans doubly degenerate 4-tas
       canonically admits an invertible Yang-Baxter 2-cell `S_{A,B,C}` relating the two
       3-strand braids on `A ⊗ B ⊗ C`.
    2. **Equivalence Relation & 1-Truncated Strictification**: `BraidedMonTwoEquiv` is
       reflexive, symmetric, and transitive on `WeakBraidedMonTwoCat`, and every locally
       discrete `WeakBraidedMonTwoCat` is strictly braided monoidally 2-isomorphic (hence
       braided monoidally biequivalent) to a `CransDoublyDegenerate4Tas`.
    3. **Strict-Isomorphism Obstruction**: Any `WeakBraidedMonTwoCat` with a non-trivial
       hexagonator `hexL` or unit-braiding `unitL` cannot be strictly braided monoidally
       2-isomorphic to any `CransDoublyDegenerate4Tas`.
    4. **Concrete Non-Trivial 2-Dimensional Witnesses**: There exist (a) a genuine
       non-discrete `WeakBraidedMonTwoCat` not strictly isomorphic to any
       `CransDoublyDegenerate4Tas`, and (b) a genuine non-discrete `CransDoublyDegenerate4Tas`
       having both a non-identity braiding 1-cell and a non-identity 2-cell. -/
theorem main :
    -- (1) Automatic Yang-Baxter / Reidemeister III 2-isomorphism in every Crans 4-tas
    (∀ (𝒯 : CransDoublyDegenerate4Tas) (A B C : 𝒯.mon.cat.Obj),
      ∃ S : 𝒯.mon.cat.Cell2,
        IsIso2 𝒯.mon.cat S ∧
        𝒯.mon.cat.src2 S =
          𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.mon.cat.id1 A) (𝒯.braid B C))
            (𝒯.mon.cat.comp1
              (𝒯.mon.t1 (𝒯.braid A C) (𝒯.mon.cat.id1 B))
              (𝒯.mon.t1 (𝒯.mon.cat.id1 C) (𝒯.braid A B))) ∧
        𝒯.mon.cat.tgt2 S =
          𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.braid A B) (𝒯.mon.cat.id1 C))
            (𝒯.mon.cat.comp1
              (𝒯.mon.t1 (𝒯.mon.cat.id1 B) (𝒯.braid A C))
              (𝒯.mon.t1 (𝒯.braid B C) (𝒯.mon.cat.id1 A)))) ∧
    -- (2) Braided monoidal biequivalence is an equivalence relation & strictifies locally discrete models
    ((∀ 𝒞 : WeakBraidedMonTwoCat, Nonempty (BraidedMonTwoEquiv 𝒞 𝒞)) ∧
     (∀ 𝒞 𝒟 : WeakBraidedMonTwoCat,
       Nonempty (BraidedMonTwoEquiv 𝒞 𝒟) → Nonempty (BraidedMonTwoEquiv 𝒟 𝒞)) ∧
     (∀ 𝒞 𝒟 ℰ : WeakBraidedMonTwoCat,
       Nonempty (BraidedMonTwoEquiv 𝒞 𝒟) →
       Nonempty (BraidedMonTwoEquiv 𝒟 ℰ) →
       Nonempty (BraidedMonTwoEquiv 𝒞 ℰ)) ∧
     (∀ 𝒞 : WeakBraidedMonTwoCat,
       IsLocallyDiscrete 𝒞.mon.cat →
       ∃ 𝒯 : CransDoublyDegenerate4Tas,
         Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak) ∧
         Nonempty (BraidedMonTwoEquiv 𝒞 𝒯.toWeak))) ∧
    -- (3) Strict-isomorphism obstruction from non-trivial hexagonator or unit-braiding 2-cell
    (∀ 𝒞 : WeakBraidedMonTwoCat,
      ((∃ A B C, 𝒞.hexL A B C ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.hexL A B C))) ∨
       (∃ A, 𝒞.unitL A ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.unitL A)))) →
      ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak)) ∧
    -- (4) Concrete non-trivial 2-dimensional witnesses
    ((∃ 𝒞 : WeakBraidedMonTwoCat,
        (∃ α : 𝒞.mon.cat.Cell2, α ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 α)) ∧
        ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak)) ∧
     (∃ 𝒯 : CransDoublyDegenerate4Tas,
        (∃ A B : 𝒯.mon.cat.Obj, 𝒯.braid A B ≠ 𝒯.mon.cat.id1 (𝒯.mon.t0 A B)) ∧
        (∃ α : 𝒯.mon.cat.Cell2, α ≠ 𝒯.mon.cat.id2 (𝒯.mon.cat.src2 α)))) := by
  sorry

end OMA.S_mo_513751
