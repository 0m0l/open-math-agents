import Mathlib.Init

/-!
# MathOverflow 252276: The Baum-Connes Conjecture — Davis-Lück Spectrum Approach vs. Equivariant KK-Theory

Formalizes the first-principles equivariant homology comparison theorem answering MO-252276:
comparing the Davis-Lück equivariant homology theory `H_*(-, K^{top})` (induced by the
`Or(G)`-spectrum `K^{top}` with `π_*(K^{top}(G/H)) ≅ K_*(C_r^*(H))`) and equivariant
Kasparov `K`-homology `KK_*^G(C_0(-), C)` on proper finite `G`-CW-complexes and, via
directed colimits of finite subcomplexes, on arbitrary proper `G`-CW-complexes.

1. **Constructive Five Lemma**: For any commutative 5-term ladder of exact sequences of
   abelian groups with `φ₁` surjective, `φ₂, φ₄` isomorphisms, and `φ₅` injective, `φ₃`
   is an isomorphism.
2. **Davis-Lück Comparison on Proper Finite `G`-CW-Complexes**: For any discrete group `G`,
   any two equivariant `G`-homology theories `E, F`, and any natural transformation
   `τ : E => F`, if `τ` is an isomorphism on all finite-stabilizer orbits `G/H` in all
   degrees, then `τ` is an isomorphism on every proper finite `G`-CW-complex `X` in every
   degree.
3. **Directed Colimit Extension to Arbitrary Proper `G`-CW-Complexes**: For any directed
   system of proper finite `G`-CW-subcomplexes modeling a general proper `G`-CW-complex
   `X = colim_i X_i`, an orbitwise isomorphism `τ : E => F` induces an isomorphism on
   colimit homology `colim_i E_n(X_i) ≅ colim_i F_n(X_i)` in every degree.
4. **Concrete Bott-Periodic `Z/2` Realization & Orbit Necessity**:
   - (4a) Concrete `2`-periodic Bott-periodic `Z/2`-homology theories realizing
     `K_0(C_r^*(1)) ≅ Z`, `K_0(C_r^*(Z/2)) ≅ Z ⊕ Z`, and `K_1(C_r^*(Z/2)) = 0`, together
     with an explicit orbitwise isomorphism between them.
   - (4b) Necessity: conversely, any natural transformation that is an isomorphism on all
     proper finite `G`-CW-complexes must be an isomorphism on every finite-stabilizer orbit
     `G/H` (and the doubling transformation on the `Z/2` theory fails on `(Z/2)/(Z/2)`).
-/

namespace OMA.S_mo_252276

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  fn : A.Carrier → B.Carrier
  map_zero : fn A.zero = B.zero
  map_add : ∀ x y, fn (A.add x y) = B.add (fn x) (fn y)
  map_neg : ∀ x, fn (A.neg x) = B.neg (fn x)

/-- Injectivity of an abelian group homomorphism. -/
def IsInjective {A B : AbGroup} (f : AbHom A B) : Prop :=
  ∀ x y, f.fn x = f.fn y → x = y

/-- Surjectivity of an abelian group homomorphism. -/
def IsSurjective {A B : AbGroup} (f : AbHom A B) : Prop :=
  ∀ y, ∃ x, f.fn x = y

/-- Isomorphism (bijective homomorphism) of abelian groups. -/
def IsIso {A B : AbGroup} (f : AbHom A B) : Prop :=
  IsInjective f ∧ IsSurjective f

/-- Exactness of `A --f--> B --g--> C` at `B`: `im(f) = ker(g)`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.Carrier, g.fn b = C.zero ↔ ∃ a : A.Carrier, f.fn a = b

/-- A discrete group. -/
structure DiscGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one

/-- A finite subgroup `H ≤ G`, witnessed by an explicit finite enumeration `elems`. -/
structure FinSubgroup (G : DiscGroup) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {x y}, mem x → mem y → mem (G.mul x y)
  inv_mem : ∀ {x}, mem x → mem (G.inv x)
  elems : List G.Carrier
  complete : ∀ x, mem x → x ∈ elems

/-- Proper finite `G`-CW-complexes built inductively by attaching equivariant cells
    `G/H × D^d` along `G/H × S^{d-1}` with finite stabilizers `H ≤ G`. -/
inductive ProperFinGCW (G : DiscGroup) : Type
  | empty : ProperFinGCW G
  | attachCell (X : ProperFinGCW G) (d : Nat) (H : FinSubgroup G) : ProperFinGCW G

/-- An equivariant `G`-homology theory on proper finite `G`-CW-complexes, equipped with
    orbit values `orbitH H k` (representing `H_k(G/H)`) and the cellular pair / Mayer-Vietoris
    long exact sequence for every equivariant cell attachment `X' = X ∪_{G/H × S^{d-1}} (G/H × D^d)`:
    `⋯ → H_n(X) --incl--> H_n(X') --quot--> H_{n-d}(G/H) --bdry--> H_{n-1}(X) → ⋯`. -/
structure EquivHomologyTheory (G : DiscGroup) where
  H : ProperFinGCW G → Int → AbGroup
  orbitH : FinSubgroup G → Int → AbGroup
  empty_zero : ∀ (n : Int) (x : (H ProperFinGCW.empty n).Carrier),
    x = (H ProperFinGCW.empty n).zero
  incl : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    AbHom (H X n) (H (ProperFinGCW.attachCell X d H_sub) n)
  quot : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    AbHom (H (ProperFinGCW.attachCell X d H_sub) n) (orbitH H_sub (n - (d : Int)))
  bdry : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    AbHom (orbitH H_sub (n - (d : Int))) (H X (n - 1))
  exact_at_attach : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    ExactAt (incl X d H_sub n) (quot X d H_sub n)
  exact_at_orbit : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    ExactAt (quot X d H_sub n) (bdry X d H_sub n)
  exact_at_base : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int),
    ExactAt (bdry X d H_sub n) (incl X d H_sub (n - 1))

/-- A natural transformation `τ : E => F` between equivariant `G`-homology theories,
    commuting with all maps of the cellular long exact sequence. -/
structure HomologyNatTrans {G : DiscGroup} (E F : EquivHomologyTheory G) where
  atObj : ∀ (X : ProperFinGCW G) (n : Int), AbHom (E.H X n) (F.H X n)
  atOrbit : ∀ (H_sub : FinSubgroup G) (k : Int), AbHom (E.orbitH H_sub k) (F.orbitH H_sub k)
  comm_incl : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int)
      (x : (E.H X n).Carrier),
    (atObj (ProperFinGCW.attachCell X d H_sub) n).fn ((E.incl X d H_sub n).fn x) =
      (F.incl X d H_sub n).fn ((atObj X n).fn x)
  comm_quot : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int)
      (x : (E.H (ProperFinGCW.attachCell X d H_sub) n).Carrier),
    (atOrbit H_sub (n - (d : Int))).fn ((E.quot X d H_sub n).fn x) =
      (F.quot X d H_sub n).fn ((atObj (ProperFinGCW.attachCell X d H_sub) n).fn x)
  comm_bdry : ∀ (X : ProperFinGCW G) (d : Nat) (H_sub : FinSubgroup G) (n : Int)
      (x : (E.orbitH H_sub (n - (d : Int))).Carrier),
    (atObj X (n - 1)).fn ((E.bdry X d H_sub n).fn x) =
      (F.bdry X d H_sub n).fn ((atOrbit H_sub (n - (d : Int))).fn x)

/-- A constructive nonempty directed preorder `(I, ≤, join)` indexing finite subcomplexes
    of a general proper `G`-CW-complex. -/
structure DirectedIndex where
  Idx : Type
  base : Idx
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  join : Idx → Idx → Idx
  le_join_left : ∀ i j, le i (join i j)
  le_join_right : ∀ i j, le j (join i j)

/-- A directed system of abelian groups indexed by `D : DirectedIndex`. -/
structure DirectSystem (D : DirectedIndex) where
  A : D.Idx → AbGroup
  map : ∀ {i j : D.Idx}, D.le i j → AbHom (A i) (A j)
  map_refl : ∀ (i : D.Idx) (x : (A i).Carrier), (map (D.le_refl i)).fn x = x
  map_comp : ∀ {i j k : D.Idx} (hij : D.le i j) (hjk : D.le j k) (x : (A i).Carrier),
    (map hjk).fn ((map hij).fn x) = (map (D.le_trans hij hjk)).fn x

/-- Eventual equality relation on `Σ i, (S.A i).Carrier` defining the algebraic directed colimit. -/
def ColimRel {D : DirectedIndex} (S : DirectSystem D)
    (p q : Sigma (fun i => (S.A i).Carrier)) : Prop :=
  ∃ (k : D.Idx) (hik : D.le p.1 k) (hjk : D.le q.1 k),
    (S.map hik).fn p.2 = (S.map hjk).fn q.2

/-- Underlying type of the directed colimit `colim_{i ∈ D} S.A i`. -/
abbrev ColimCarrier {D : DirectedIndex} (S : DirectSystem D) : Type :=
  Quot (ColimRel S)

/-- A morphism of directed systems of abelian groups over the same directed index `D`. -/
structure DirectSystemMor {D : DirectedIndex} (S T : DirectSystem D) where
  atIdx : ∀ i : D.Idx, AbHom (S.A i) (T.A i)
  comm : ∀ {i j : D.Idx} (hij : D.le i j) (x : (S.A i).Carrier),
    (atIdx j).fn ((S.map hij).fn x) = (T.map hij).fn ((atIdx i).fn x)

/-- Induced map on directed colimit carriers `colim_i S.A i → colim_i T.A i`. -/
def colimMapFn {D : DirectedIndex} {S T : DirectSystem D} (Φ : DirectSystemMor S T) :
    ColimCarrier S → ColimCarrier T :=
  Quot.lift (fun p => Quot.mk (ColimRel T) ⟨p.1, (Φ.atIdx p.1).fn p.2⟩) (by
    intro p q ⟨k, hik, hjk, heq⟩
    apply Quot.sound
    refine ⟨k, hik, hjk, ?_⟩
    rw [← Φ.comm hik p.2, ← Φ.comm hjk q.2, heq])

/-- A directed system of proper finite `G`-CW-subcomplexes with compatible transition
    homomorphisms in `E` and `F` for a natural transformation `τ : E => F`. -/
structure ProperGCWColimData {G : DiscGroup} {E F : EquivHomologyTheory G}
    (τ : HomologyNatTrans E F) (D : DirectedIndex) (n : Int) where
  sub : D.Idx → ProperFinGCW G
  sysE : DirectSystem D
  sysF : DirectSystem D
  objE : ∀ i, sysE.A i = E.H (sub i) n
  objF : ∀ i, sysF.A i = F.H (sub i) n
  mor : DirectSystemMor sysE sysF
  mor_eq : ∀ i x,
    (objF i ▸ (mor.atIdx i).fn x : (F.H (sub i) n).Carrier) =
      (τ.atObj (sub i) n).fn (objE i ▸ x)

/-- Concrete discrete group `Z/2` on `Bool` (`false = 1`, `true = g`, `mul = xor`). -/
abbrev z2Group : DiscGroup where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_left_inv x := by cases x <;> rfl

/-- The trivial finite subgroup `{1} ≤ Z/2`. -/
abbrev z2TrivialSubgroup : FinSubgroup z2Group where
  mem x := x = false
  one_mem := rfl
  mul_mem hx hy := by rw [hx, hy]; rfl
  inv_mem hx := hx
  elems := [false]
  complete x hx := by rw [hx]; exact List.Mem.head _

/-- The full finite subgroup `Z/2 ≤ Z/2`. -/
abbrev z2FullSubgroup : FinSubgroup z2Group where
  mem _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial
  elems := [false, true]
  complete x _ := by cases x; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _)

/-- The additive abelian group `Z`. -/
abbrev intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The additive abelian group `Z ⊕ Z`, modeling `K_0(C_r^*(Z/2)) ≅ R(Z/2)`. -/
abbrev intProdAbGroup : AbGroup where
  Carrier := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_assoc x y z := Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
  add_zero x := Prod.ext (Int.add_zero x.1) (Int.add_zero x.2)
  add_left_neg x := Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
  add_comm x y := Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)

/-- Main theorem (MO-252276):
    1. Constructive Five Lemma for exact sequences of abelian groups.
    2. Davis-Lück comparison theorem on proper finite `G`-CW-complexes: an orbitwise
       isomorphism `τ : E => F` on all finite-stabilizer orbits `G/H` is an isomorphism
       on every proper finite `G`-CW-complex `X` in every degree `n`.
    3. Directed colimit extension to arbitrary proper `G`-CW-complexes: an orbitwise
       isomorphism `τ : E => F` induces a bijection `colim_i E_n(X_i) ≃ colim_i F_n(X_i)`
       for every directed system of proper finite `G`-CW-subcomplexes.
    4. Concrete Bott-periodic `Z/2` realization & necessity:
       - (4a) Concrete `2`-periodic `Z/2`-homology theories realizing `K_0(C_r^*(1)) ≅ Z`,
         `K_0(C_r^*(Z/2)) ≅ Z ⊕ Z`, `K_1(C_r^*(Z/2)) = 0` with an orbitwise isomorphism
         (and a concrete doubling endomorphism failing on `(Z/2)/(Z/2)`).
       - (4b) Necessity: conversely, if `τ` is an isomorphism on all proper finite
         `G`-CW-complexes, then `τ` is an isomorphism on every finite-stabilizer orbit `G/H`. -/
theorem main :
    (∀ {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
        (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
        (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
        (φ1 : AbHom A1 B1) (φ2 : AbHom A2 B2) (φ3 : AbHom A3 B3)
        (φ4 : AbHom A4 B4) (φ5 : AbHom A5 B5),
      ExactAt f1 f2 → ExactAt f2 f3 → ExactAt f3 f4 →
      ExactAt g1 g2 → ExactAt g2 g3 → ExactAt g3 g4 →
      (∀ x, φ2.fn (f1.fn x) = g1.fn (φ1.fn x)) →
      (∀ x, φ3.fn (f2.fn x) = g2.fn (φ2.fn x)) →
      (∀ x, φ4.fn (f3.fn x) = g3.fn (φ3.fn x)) →
      (∀ x, φ5.fn (f4.fn x) = g4.fn (φ4.fn x)) →
      IsSurjective φ1 → IsIso φ2 → IsIso φ4 → IsInjective φ5 →
      IsIso φ3) ∧
    (∀ (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F),
      (∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) →
      ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n)) ∧
    (∀ (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
        (D : DirectedIndex) (n : Int) (sys : ProperGCWColimData τ D n),
      (∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) →
      (∀ x y, colimMapFn sys.mor x = colimMapFn sys.mor y → x = y) ∧
      (∀ y, ∃ x, colimMapFn sys.mor x = y)) ∧
    ((∃ (E F : EquivHomologyTheory z2Group) (τ : HomologyNatTrans E F),
        (∃ i0 : AbHom (E.orbitH z2TrivialSubgroup 0) intAbGroup, IsIso i0) ∧
        (∃ i2 : AbHom (E.orbitH z2FullSubgroup 0) intProdAbGroup, IsIso i2) ∧
        (∀ x : (E.orbitH z2FullSubgroup 1).Carrier, x = (E.orbitH z2FullSubgroup 1).zero) ∧
        (∀ (H_sub : FinSubgroup z2Group) (k : Int), IsIso (τ.atOrbit H_sub k)) ∧
        (∃ σ : HomologyNatTrans E E,
          ¬ IsIso (σ.atObj (ProperFinGCW.attachCell ProperFinGCW.empty 0 z2FullSubgroup) 0))) ∧
     (∀ (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F),
       (∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n)) →
       ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k))) := by
  sorry

end OMA.S_mo_252276
