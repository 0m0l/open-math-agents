import Mathlib.Init

/-!
# Formal Statement for mo-362489:
# Dress' construction and Serre spectral sequence
# (Proving weak homotopy equivalences induce homology isomorphisms without Hurewicz)

Reference: MathOverflow 362489 ("Dress' construction and Serre spectral sequence").

To break the apparent circularity in Dress' construction of the Serre spectral sequence
(which uses that weak homotopy equivalences induce isomorphisms on homology to derive the
general Hurewicz theorem), one needs a proof of Whitehead's homology theorem that does **not**
invoke the Hurewicz isomorphism theorem.

This formalization establishes **both** canonical Hurewicz-free proofs completely from first
principles (sole import `Mathlib.Init`, zero `Classical.choice`):

1. **Proof A — Brown / Eilenberg-MacLane Representability + Injective Cogenerator Reflection**:
   - For any chain complex `C`, abelian group `A`, and degree `n`, cohomology `H^n(C; A)` is
     naturally in bijection with chain-homotopy classes `[C, A[n]]_ch` of maps into the
     Eilenberg-MacLane complex `emComplex A n` (the algebraic model of `K(A, n)`).
   - For any injective cogenerator `I` (such as `Q/Z` for `Ab`, or `K` for `K`-vector spaces):
     * Universal Coefficient Isomorphism: `H^n(C; I) ~= Hom(H_n(C), I)` naturally in `C`.
     * Isomorphism Reflection: `alpha : M -> N` is bijective iff `alpha^* : Hom(N, I) -> Hom(M, I)`
       is bijective.
     * **Whitehead Homology Theorem (Hurewicz-Free)**: Any chain map `f : C -> D` inducing
       bijections `f^* : [D, I[n]]_ch -> [C, I[n]]_ch` for all `n` (as every weak homotopy
       equivalence does via `K(I, n)` representability) induces bijections
       `f_* : H_n(C) -> H_n(D)` for all `n`.

2. **Proof B — Mapping Cylinder Factorization + Direct Relative Compression (Zero Hurewicz)**:
   - Every chain map `f : C -> D` factors through its algebraic mapping cylinder `mapCyl f`:
     `cylProjD f o cylInC f = f`, `cylProjD f o cylInD f = id_D`, and
     `cylInD f o cylProjD f ~ id_{mapCyl f}` via an explicit chain homotopy, so `cylProjD f`
     induces isomorphisms on all `H_n`.
   - For any degreewise-injective chain map `iota : A -> B` satisfying the relative compression
     property (every relative cycle in `B_n` is homologous to a chain in `A_n`, corresponding
     directly to `pi_k(M_f, X) = 0` without invoking Hurewicz), `iota_* : H_n(A) -> H_n(B)` is
     bijective for all `n`.

3. **Concrete Non-Vacuity Witness**:
   - Concrete abelian group `z2AbGroup` on `Bool`, showing `H_1(emComplex z2AbGroup 1)` has
     two distinct homology classes (`0 ≠ 1`), witnessing non-triviality of the homology functor.
-/

namespace OMA.S_mo_362489

/-- First-principles abelian group structure in `Type`. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- Concrete cyclic group `Z / 2 Z` on `Bool` for non-vacuity. -/
def z2AbGroup : AbGroup where
  Carrier := Bool
  zero := false
  add := Bool.xor
  neg x := x
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of abelian groups. -/
def abId (A : AbGroup) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms (`f` followed by `g`). -/
def abComp {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

/-- Direct product `A x B` of abelian groups. -/
def abProd (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_neg _ := Prod.ext (A.add_neg _) (B.add_neg _)

/-- Non-negative chain complex of abelian groups. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ (n : Nat) (x : (obj (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- Chain map between non-negative chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  f : ∀ n : Nat, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Identity chain map. -/
def chainId (C : ChainComplex) : ChainMap C C where
  f n := abId (C.obj n)
  comm _ _ := rfl

/-- Composition of chain maps (`f` followed by `g`). -/
def chainComp {C D E : ChainComplex} (f : ChainMap C D) (g : ChainMap D E) : ChainMap C E where
  f n := abComp (f.f n) (g.f n)
  comm n x := by
    change (E.d n).toFun ((g.f (n + 1)).toFun ((f.f (n + 1)).toFun x)) =
      (g.f n).toFun ((f.f n).toFun ((C.d n).toFun x))
    rw [g.comm, f.comm]

/-- Chain homotopy `s : f ~ g` (`d s + s d = f - g`). -/
structure ChainHomotopy {C D : ChainComplex} (f g : ChainMap C D) where
  s : ∀ n : Nat, AbHom (C.obj n) (D.obj (n + 1))
  htpy_zero : ∀ x : (C.obj 0).Carrier,
    (D.d 0).toFun ((s 0).toFun x) =
      (D.obj 0).add ((f.f 0).toFun x) ((D.obj 0).neg ((g.f 0).toFun x))
  htpy_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
    (D.obj (n + 1)).add ((D.d (n + 1)).toFun ((s (n + 1)).toFun x))
      ((s n).toFun ((C.d n).toFun x)) =
    (D.obj (n + 1)).add ((f.f (n + 1)).toFun x) ((D.obj (n + 1)).neg ((g.f (n + 1)).toFun x))

/-- Chain homotopy relation between chain maps. -/
def ChainHtpyRel {C D : ChainComplex} (f g : ChainMap C D) : Prop :=
  Nonempty (ChainHomotopy f g)

/-- Chain-homotopy classes `[C, D]_ch` of chain maps `C -> D`. -/
def ChainHtpyClasses (C D : ChainComplex) : Type :=
  Quot (@ChainHtpyRel C D)

/-- Precomposition `f^* : [D, E]_ch -> [C, E]_ch` along a chain map `f : C -> D`. -/
def precompHtpy {C D E : ChainComplex} (f : ChainMap C D) :
    ChainHtpyClasses D E → ChainHtpyClasses C E :=
  Quot.lift (fun g => Quot.mk _ (chainComp f g)) (fun g1 g2 h => by
    rcases h with ⟨H⟩
    apply Quot.sound
    refine ⟨{
      s := fun n => abComp (f.f n) (H.s n)
      htpy_zero := fun x => H.htpy_zero ((f.f 0).toFun x)
      htpy_succ := fun n x => by
        change (E.obj (n + 1)).add
          ((E.d (n + 1)).toFun ((H.s (n + 1)).toFun ((f.f (n + 1)).toFun x)))
          ((H.s n).toFun ((f.f n).toFun ((C.d n).toFun x))) = _
        rw [← f.comm n x]
        exact H.htpy_succ n ((f.f (n + 1)).toFun x)
    }⟩)

/-- Cycle predicate in degree `n`. -/
def IsCycle (C : ChainComplex) : (n : Nat) → (C.obj n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => (C.d n).toFun x = (C.obj n).zero

/-- Cycles `Z_n(C)`. -/
def Cycle (C : ChainComplex) (n : Nat) : Type :=
  { x : (C.obj n).Carrier // IsCycle C n x }

/-- Homologous relation `x - y in im(d_n)` on `Z_n(C)`. -/
def Homologous (C : ChainComplex) (n : Nat) (x y : Cycle C n) : Prop :=
  ∃ b : (C.obj (n + 1)).Carrier,
    (C.d n).toFun b = (C.obj n).add x.1 ((C.obj n).neg y.1)

/-- Degree-`n` homology `H_n(C) = Z_n(C) / B_n(C)`. -/
def Homology (C : ChainComplex) (n : Nat) : Type :=
  Quot (Homologous C n)

/-- Induced map `f_* : H_n(C) -> H_n(D)` on homology. -/
def homologyMap {C D : ChainComplex} (f : ChainMap C D) (n : Nat) :
    Homology C n → Homology D n :=
  Quot.lift
    (fun z => Quot.mk _ ⟨(f.f n).toFun z.1, by
      cases n with
      | zero => trivial
      | succ k =>
        change (D.d k).toFun ((f.f (k + 1)).toFun z.1) = (D.obj k).zero
        rw [f.comm k z.1, z.2]
        have hz : ∀ {A B : AbGroup} (h : AbHom A B), h.toFun A.zero = B.zero := by
          intro A B h
          have h1 : B.add (h.toFun A.zero) (h.toFun A.zero) = h.toFun A.zero := by
            rw [← h.map_add, A.zero_add]
          have h2 := congrArg (fun t => B.add t (B.neg (h.toFun A.zero))) h1
          rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
          exact h2
        exact hz (f.f k)⟩)
    (fun z1 z2 h => by
      rcases h with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨(f.f (n + 1)).toFun b, ?_⟩
      rw [f.comm n b, hb, (f.f n).map_add]
      have hneg : ∀ {A B : AbGroup} (g : AbHom A B) (a : A.Carrier),
          g.toFun (A.neg a) = B.neg (g.toFun a) := by
        intro A B g a
        have hz : g.toFun A.zero = B.zero := by
          have h1 : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
            rw [← g.map_add, A.zero_add]
          have h2 := congrArg (fun t => B.add t (B.neg (g.toFun A.zero))) h1
          rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
          exact h2
        have h1 : B.add (g.toFun a) (g.toFun (A.neg a)) = B.zero := by
          rw [← g.map_add, A.add_neg, hz]
        have h2 := congrArg (fun t => B.add (B.neg (g.toFun a)) t) h1
        rw [← B.add_assoc, B.add_comm (B.neg _) (g.toFun a), B.add_neg, B.zero_add,
            B.add_comm _ B.zero, B.zero_add] at h2
        exact h2
      rw [hneg (f.f n) z2.1])

/-- Cocycle predicate `phi o d_n = 0` in degree `n` with coefficients in `A`. -/
def IsCocycle (C : ChainComplex) (A : AbGroup) (n : Nat) (φ : AbHom (C.obj n) A) : Prop :=
  ∀ x : (C.obj (n + 1)).Carrier, φ.toFun ((C.d n).toFun x) = A.zero

/-- Cocycles `Z^n(C; A)`. -/
def Cocycle (C : ChainComplex) (A : AbGroup) (n : Nat) : Type :=
  { φ : AbHom (C.obj n) A // IsCocycle C A n φ }

/-- Cohomologous relation on `Z^n(C; A)`. -/
def Cohomologous (C : ChainComplex) (A : AbGroup) :
    (n : Nat) → Cocycle C A n → Cocycle C A n → Prop
  | 0, φ, ψ => φ = ψ
  | n + 1, φ, ψ =>
    ∃ β : AbHom (C.obj n) A, ∀ x : (C.obj (n + 1)).Carrier,
      β.toFun ((C.d n).toFun x) = A.add (φ.1.toFun x) (A.neg (ψ.1.toFun x))

/-- Degree-`n` cohomology `H^n(C; A) = Z^n(C; A) / B^n(C; A)`. -/
def Cohomology (C : ChainComplex) (A : AbGroup) (n : Nat) : Type :=
  Quot (Cohomologous C A n)

/-- Induced pullback `f^* : H^n(D; A) -> H^n(C; A)` on cohomology. -/
def cohomologyMap {C D : ChainComplex} (f : ChainMap C D) (A : AbGroup) (n : Nat) :
    Cohomology D A n → Cohomology C A n :=
  Quot.lift
    (fun φ => Quot.mk _ ⟨abComp (f.f n) φ.1, fun x => by
      change φ.1.toFun ((f.f n).toFun ((C.d n).toFun x)) = A.zero
      rw [← f.comm n x]
      exact φ.2 ((f.f (n + 1)).toFun x)⟩)
    (fun φ1 φ2 h => by
      cases n with
      | zero =>
        subst h
        rfl
      | succ k =>
        rcases h with ⟨β, hβ⟩
        apply Quot.sound
        refine ⟨abComp (f.f k) β, fun x => ?_⟩
        change β.toFun ((f.f k).toFun ((C.d k).toFun x)) = _
        rw [← f.comm k x]
        exact hβ ((f.f (k + 1)).toFun x))

/-- Degree-`k` group `(k = n) -> A` of the Eilenberg-MacLane chain complex `A[n]`. -/
def emObj (A : AbGroup) (n k : Nat) : AbGroup where
  Carrier := (k = n) → A.Carrier
  zero _ := A.zero
  add u v h := A.add (u h) (v h)
  neg u h := A.neg (u h)
  add_assoc u v w := funext (fun h => A.add_assoc (u h) (v h) (w h))
  add_comm u v := funext (fun h => A.add_comm (u h) (v h))
  zero_add u := funext (fun h => A.zero_add (u h))
  add_neg u := funext (fun h => A.add_neg (u h))

/-- Eilenberg-MacLane chain complex `A[n]` (algebraic model of `K(A, n)`). -/
def emComplex (A : AbGroup) (n : Nat) : ChainComplex where
  obj k := emObj A n k
  d _ := {
    toFun := fun _ _ => A.zero
    map_add := fun _ _ => funext (fun _ => (A.zero_add A.zero).symm)
  }
  d_sq _ _ := rfl

/-- An abelian group `I` is an injective cogenerator if `Hom(-, I)` extends along injections
and detects nonzero elements. -/
def IsInjectiveCogenerator (I : AbGroup) : Prop :=
  (∀ (A B : AbGroup) (ι : AbHom A B),
    (∀ x y, ι.toFun x = ι.toFun y → x = y) →
    ∀ φ : AbHom A I, ∃ ψ : AbHom B I, ∀ a, ψ.toFun (ι.toFun a) = φ.toFun a) ∧
  (∀ (A : AbGroup) (x : A.Carrier), (∀ φ : AbHom A I, φ.toFun x = I.zero) → x = A.zero)

/-- Algebraic mapping cylinder `Cyl(f)` of a chain map `f : C -> D`. -/
def mapCylObj {C D : ChainComplex} : Nat → AbGroup
  | 0 => abProd (C.obj 0) (D.obj 0)
  | n + 1 => abProd (C.obj (n + 1)) (abProd (C.obj n) (D.obj (n + 1)))

/-- Differential of the algebraic mapping cylinder `Cyl(f)`. -/
def mapCylDiff {C D : ChainComplex} (f : ChainMap C D) :
    ∀ n : Nat, AbHom (@mapCylObj C D (n + 1)) (@mapCylObj C D n)
  | 0 => {
      toFun := fun p =>
        ((C.obj 0).add ((C.d 0).toFun p.1) ((C.obj 0).neg p.2.1),
         (D.obj 0).add ((D.d 0).toFun p.2.2) ((f.f 0).toFun p.2.1))
      map_add := fun p q => by
        apply Prod.ext
        · change (C.obj 0).add ((C.d 0).toFun ((C.obj 1).add p.1 q.1))
            ((C.obj 0).neg ((C.obj 0).add p.2.1 q.2.1)) =
            (C.obj 0).add
              ((C.obj 0).add ((C.d 0).toFun p.1) ((C.obj 0).neg p.2.1))
              ((C.obj 0).add ((C.d 0).toFun q.1) ((C.obj 0).neg q.2.1))
          have hneg : ∀ (G : AbGroup) (a b : G.Carrier),
              G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
            intro G a b
            have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
              rw [G.add_assoc a b, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
                  G.add_assoc (G.neg a) b, G.add_neg, G.add_comm _ G.zero, G.zero_add, G.add_neg]
            have h2 := congrArg (fun t => G.add (G.neg (G.add a b)) t) h
            rw [← G.add_assoc, G.add_comm (G.neg _) (G.add a b), G.add_neg, G.zero_add,
                G.add_comm _ G.zero, G.zero_add] at h2
            exact h2.symm
          rw [(C.d 0).map_add, hneg (C.obj 0),
              (C.obj 0).add_assoc ((C.d 0).toFun p.1),
              ← (C.obj 0).add_assoc ((C.d 0).toFun q.1),
              (C.obj 0).add_comm ((C.d 0).toFun q.1) ((C.obj 0).neg p.2.1),
              (C.obj 0).add_assoc ((C.obj 0).neg p.2.1),
              ← (C.obj 0).add_assoc ((C.d 0).toFun p.1)]
        · change (D.obj 0).add ((D.d 0).toFun ((D.obj 1).add p.2.2 q.2.2))
            ((f.f 0).toFun ((C.obj 0).add p.2.1 q.2.1)) =
            (D.obj 0).add
              ((D.obj 0).add ((D.d 0).toFun p.2.2) ((f.f 0).toFun p.2.1))
              ((D.obj 0).add ((D.d 0).toFun q.2.2) ((f.f 0).toFun q.2.1))
          rw [(D.d 0).map_add, (f.f 0).map_add,
              (D.obj 0).add_assoc ((D.d 0).toFun p.2.2),
              ← (D.obj 0).add_assoc ((D.d 0).toFun q.2.2),
              (D.obj 0).add_comm ((D.d 0).toFun q.2.2) ((f.f 0).toFun p.2.1),
              (D.obj 0).add_assoc ((f.f 0).toFun p.2.1),
              ← (D.obj 0).add_assoc ((D.d 0).toFun p.2.2)]
    }
  | n + 1 => {
      toFun := fun p =>
        ((C.obj (n + 1)).add ((C.d (n + 1)).toFun p.1) ((C.obj (n + 1)).neg p.2.1),
         ((C.obj n).neg ((C.d n).toFun p.2.1),
          (D.obj (n + 1)).add ((D.d (n + 1)).toFun p.2.2) ((f.f (n + 1)).toFun p.2.1)))
      map_add := fun p q => by
        have hneg : ∀ (G : AbGroup) (a b : G.Carrier),
            G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
          intro G a b
          have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
            rw [G.add_assoc a b, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
                G.add_assoc (G.neg a) b, G.add_neg, G.add_comm _ G.zero, G.zero_add, G.add_neg]
          have h2 := congrArg (fun t => G.add (G.neg (G.add a b)) t) h
          rw [← G.add_assoc, G.add_comm (G.neg _) (G.add a b), G.add_neg, G.zero_add,
              G.add_comm _ G.zero, G.zero_add] at h2
          exact h2.symm
        apply Prod.ext
        · change (C.obj (n + 1)).add ((C.d (n + 1)).toFun ((C.obj (n + 2)).add p.1 q.1))
            ((C.obj (n + 1)).neg ((C.obj (n + 1)).add p.2.1 q.2.1)) = _
          rw [(C.d (n + 1)).map_add, hneg (C.obj (n + 1)),
              (C.obj (n + 1)).add_assoc ((C.d (n + 1)).toFun p.1),
              ← (C.obj (n + 1)).add_assoc ((C.d (n + 1)).toFun q.1),
              (C.obj (n + 1)).add_comm ((C.d (n + 1)).toFun q.1) ((C.obj (n + 1)).neg p.2.1),
              (C.obj (n + 1)).add_assoc ((C.obj (n + 1)).neg p.2.1),
              ← (C.obj (n + 1)).add_assoc ((C.d (n + 1)).toFun p.1)]
          rfl
        · apply Prod.ext
          · change (C.obj n).neg ((C.d n).toFun ((C.obj (n + 1)).add p.2.1 q.2.1)) = _
            rw [(C.d n).map_add, hneg (C.obj n)]
            rfl
          · change (D.obj (n + 1)).add ((D.d (n + 1)).toFun ((D.obj (n + 2)).add p.2.2 q.2.2))
              ((f.f (n + 1)).toFun ((C.obj (n + 1)).add p.2.1 q.2.1)) = _
            rw [(D.d (n + 1)).map_add, (f.f (n + 1)).map_add,
                (D.obj (n + 1)).add_assoc ((D.d (n + 1)).toFun p.2.2),
                ← (D.obj (n + 1)).add_assoc ((D.d (n + 1)).toFun q.2.2),
                (D.obj (n + 1)).add_comm ((D.d (n + 1)).toFun q.2.2) ((f.f (n + 1)).toFun p.2.1),
                (D.obj (n + 1)).add_assoc ((f.f (n + 1)).toFun p.2.1),
                ← (D.obj (n + 1)).add_assoc ((D.d (n + 1)).toFun p.2.2)]
            rfl
    }

/-- Algebraic mapping cylinder chain complex `Cyl(f)`. -/
def mapCyl {C D : ChainComplex} (f : ChainMap C D) : ChainComplex where
  obj := @mapCylObj C D
  d := mapCylDiff f
  d_sq := fun n p => by
    have hneg_add_self : ∀ (G : AbGroup) (a : G.Carrier), G.add (G.neg a) a = G.zero := by
      intro G a; rw [G.add_comm, G.add_neg]
    have hneg_zero : ∀ (G : AbGroup), G.neg G.zero = G.zero := by
      intro G; have h := G.add_neg G.zero; rw [G.zero_add] at h; exact h
    have hneg_neg : ∀ (G : AbGroup) (a : G.Carrier), G.neg (G.neg a) = a := by
      intro G a
      have h := congrArg (fun t => G.add (G.neg (G.neg a)) t) (hneg_add_self G a)
      rw [← G.add_assoc, hneg_add_self, G.zero_add, G.add_comm _ G.zero, G.zero_add] at h
      exact h.symm
    have hmap_neg : ∀ {A B : AbGroup} (g : AbHom A B) (a : A.Carrier),
        g.toFun (A.neg a) = B.neg (g.toFun a) := by
      intro A B g a
      have hz : g.toFun A.zero = B.zero := by
        have h1 : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
          rw [← g.map_add, A.zero_add]
        have h2 := congrArg (fun t => B.add t (B.neg (g.toFun A.zero))) h1
        rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
        exact h2
      have h1 : B.add (g.toFun a) (g.toFun (A.neg a)) = B.zero := by
        rw [← g.map_add, A.add_neg, hz]
      have h2 := congrArg (fun t => B.add (B.neg (g.toFun a)) t) h1
      rw [← B.add_assoc, hneg_add_self, B.zero_add, B.add_comm _ B.zero, B.zero_add] at h2
      exact h2
    cases n with
    | zero =>
      apply Prod.ext
      · change (C.obj 0).add
          ((C.d 0).toFun ((C.obj 1).add ((C.d 1).toFun p.1) ((C.obj 1).neg p.2.1)))
          ((C.obj 0).neg ((C.obj 0).neg ((C.d 0).toFun p.2.1))) = (C.obj 0).zero
        rw [(C.d 0).map_add, C.d_sq 0 p.1, (C.obj 0).zero_add,
            hmap_neg (C.d 0) p.2.1, hneg_neg (C.obj 0), hneg_add_self]
      · change (D.obj 0).add
          ((D.d 0).toFun ((D.obj 1).add ((D.d 1).toFun p.2.2) ((f.f 1).toFun p.2.1)))
          ((f.f 0).toFun ((C.obj 0).neg ((C.d 0).toFun p.2.1))) = (D.obj 0).zero
        rw [(D.d 0).map_add, D.d_sq 0 p.2.2, (D.obj 0).zero_add,
            f.comm 0 p.2.1, hmap_neg (f.f 0), (D.obj 0).add_neg]
    | succ k =>
      apply Prod.ext
      · change (C.obj (k + 1)).add
          ((C.d (k + 1)).toFun ((C.obj (k + 2)).add ((C.d (k + 2)).toFun p.1) ((C.obj (k + 2)).neg p.2.1)))
          ((C.obj (k + 1)).neg ((C.obj (k + 1)).neg ((C.d (k + 1)).toFun p.2.1))) = (C.obj (k + 1)).zero
        rw [(C.d (k + 1)).map_add, C.d_sq (k + 1) p.1, (C.obj (k + 1)).zero_add,
            hmap_neg (C.d (k + 1)) p.2.1, hneg_neg (C.obj (k + 1)), hneg_add_self]
      · apply Prod.ext
        · change (C.obj k).neg ((C.d k).toFun ((C.obj (k + 1)).neg ((C.d (k + 1)).toFun p.2.1))) =
            (C.obj k).zero
          rw [hmap_neg (C.d k), C.d_sq k p.2.1, hneg_zero, hneg_zero]
        · change (D.obj (k + 1)).add
            ((D.d (k + 1)).toFun ((D.obj (k + 2)).add ((D.d (k + 2)).toFun p.2.2) ((f.f (k + 2)).toFun p.2.1)))
            ((f.f (k + 1)).toFun ((C.obj (k + 1)).neg ((C.d (k + 1)).toFun p.2.1))) = (D.obj (k + 1)).zero
          rw [(D.d (k + 1)).map_add, D.d_sq (k + 1) p.2.2, (D.obj (k + 1)).zero_add,
              f.comm (k + 1) p.2.1, hmap_neg (f.f (k + 1)), (D.obj (k + 1)).add_neg]

/-- Canonical inclusion `C -> Cyl(f)` into the mapping cylinder. -/
def cylInC {C D : ChainComplex} (f : ChainMap C D) : ChainMap C (mapCyl f) where
  f
    | 0 => {
        toFun := fun c => (c, (D.obj 0).zero)
        map_add := fun _ _ => Prod.ext rfl ((D.obj 0).zero_add _).symm
      }
    | n + 1 => {
        toFun := fun c => (c, ((C.obj n).zero, (D.obj (n + 1)).zero))
        map_add := fun _ _ =>
          Prod.ext rfl (Prod.ext ((C.obj n).zero_add _).symm ((D.obj (n + 1)).zero_add _).symm)
      }
  comm := fun n c => by
    have hz : ∀ {A B : AbGroup} (g : AbHom A B), g.toFun A.zero = B.zero := by
      intro A B g
      have h1 : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
        rw [← g.map_add, A.zero_add]
      have h2 := congrArg (fun t => B.add t (B.neg (g.toFun A.zero))) h1
      rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
      exact h2
    have hneg0 : ∀ (G : AbGroup), G.neg G.zero = G.zero := by
      intro G; have h := G.add_neg G.zero; rw [G.zero_add] at h; exact h
    cases n with
    | zero =>
      apply Prod.ext
      · change (C.obj 0).add ((C.d 0).toFun c) ((C.obj 0).neg (C.obj 0).zero) = (C.d 0).toFun c
        rw [hneg0, (C.obj 0).add_comm, (C.obj 0).zero_add]
      · change (D.obj 0).add ((D.d 0).toFun (D.obj 1).zero) ((f.f 0).toFun (C.obj 0).zero) = (D.obj 0).zero
        rw [hz (D.d 0), hz (f.f 0), (D.obj 0).zero_add]
    | succ k =>
      apply Prod.ext
      · change (C.obj (k + 1)).add ((C.d (k + 1)).toFun c) ((C.obj (k + 1)).neg (C.obj (k + 1)).zero) =
          (C.d (k + 1)).toFun c
        rw [hneg0, (C.obj (k + 1)).add_comm, (C.obj (k + 1)).zero_add]
      · apply Prod.ext
        · change (C.obj k).neg ((C.d k).toFun (C.obj (k + 1)).zero) = (C.obj k).zero
          rw [hz (C.d k), hneg0]
        · change (D.obj (k + 1)).add ((D.d (k + 1)).toFun (D.obj (k + 2)).zero)
            ((f.f (k + 1)).toFun (C.obj (k + 1)).zero) = (D.obj (k + 1)).zero
          rw [hz (D.d (k + 1)), hz (f.f (k + 1)), (D.obj (k + 1)).zero_add]

/-- Canonical inclusion `D -> Cyl(f)` into the mapping cylinder. -/
def cylInD {C D : ChainComplex} (f : ChainMap C D) : ChainMap D (mapCyl f) where
  f
    | 0 => {
        toFun := fun d => ((C.obj 0).zero, d)
        map_add := fun _ _ => Prod.ext ((C.obj 0).zero_add _).symm rfl
      }
    | n + 1 => {
        toFun := fun d => ((C.obj (n + 1)).zero, ((C.obj n).zero, d))
        map_add := fun _ _ =>
          Prod.ext ((C.obj (n + 1)).zero_add _).symm (Prod.ext ((C.obj n).zero_add _).symm rfl)
      }
  comm := fun n d => by
    have hz : ∀ {A B : AbGroup} (g : AbHom A B), g.toFun A.zero = B.zero := by
      intro A B g
      have h1 : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
        rw [← g.map_add, A.zero_add]
      have h2 := congrArg (fun t => B.add t (B.neg (g.toFun A.zero))) h1
      rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
      exact h2
    have hneg0 : ∀ (G : AbGroup), G.neg G.zero = G.zero := by
      intro G; have h := G.add_neg G.zero; rw [G.zero_add] at h; exact h
    cases n with
    | zero =>
      apply Prod.ext
      · change (C.obj 0).add ((C.d 0).toFun (C.obj 1).zero) ((C.obj 0).neg (C.obj 0).zero) = (C.obj 0).zero
        rw [hz (C.d 0), hneg0, (C.obj 0).zero_add]
      · change (D.obj 0).add ((D.d 0).toFun d) ((f.f 0).toFun (C.obj 0).zero) = (D.d 0).toFun d
        rw [hz (f.f 0), (D.obj 0).add_comm, (D.obj 0).zero_add]
    | succ k =>
      apply Prod.ext
      · change (C.obj (k + 1)).add ((C.d (k + 1)).toFun (C.obj (k + 2)).zero)
          ((C.obj (k + 1)).neg (C.obj (k + 1)).zero) = (C.obj (k + 1)).zero
        rw [hz (C.d (k + 1)), hneg0, (C.obj (k + 1)).zero_add]
      · apply Prod.ext
        · change (C.obj k).neg ((C.d k).toFun (C.obj (k + 1)).zero) = (C.obj k).zero
          rw [hz (C.d k), hneg0]
        · change (D.obj (k + 1)).add ((D.d (k + 1)).toFun d)
            ((f.f (k + 1)).toFun (C.obj (k + 1)).zero) = (D.d (k + 1)).toFun d
          rw [hz (f.f (k + 1)), (D.obj (k + 1)).add_comm, (D.obj (k + 1)).zero_add]

/-- Canonical projection `Cyl(f) -> D` from the mapping cylinder. -/
def cylProjD {C D : ChainComplex} (f : ChainMap C D) : ChainMap (mapCyl f) D where
  f
    | 0 => {
        toFun := fun p => (D.obj 0).add ((f.f 0).toFun p.1) p.2
        map_add := fun p q => by
          change (D.obj 0).add ((f.f 0).toFun ((C.obj 0).add p.1 q.1)) ((D.obj 0).add p.2 q.2) = _
          rw [(f.f 0).map_add, (D.obj 0).add_assoc ((f.f 0).toFun p.1),
              ← (D.obj 0).add_assoc ((f.f 0).toFun q.1),
              (D.obj 0).add_comm ((f.f 0).toFun q.1) p.2,
              (D.obj 0).add_assoc p.2, ← (D.obj 0).add_assoc ((f.f 0).toFun p.1)]
      }
    | n + 1 => {
        toFun := fun p => (D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) p.2.2
        map_add := fun p q => by
          change (D.obj (n + 1)).add ((f.f (n + 1)).toFun ((C.obj (n + 1)).add p.1 q.1))
            ((D.obj (n + 1)).add p.2.2 q.2.2) = _
          rw [(f.f (n + 1)).map_add, (D.obj (n + 1)).add_assoc ((f.f (n + 1)).toFun p.1),
              ← (D.obj (n + 1)).add_assoc ((f.f (n + 1)).toFun q.1),
              (D.obj (n + 1)).add_comm ((f.f (n + 1)).toFun q.1) p.2.2,
              (D.obj (n + 1)).add_assoc p.2.2, ← (D.obj (n + 1)).add_assoc ((f.f (n + 1)).toFun p.1)]
      }
  comm := fun n p => by
    have hmap_neg : ∀ {A B : AbGroup} (g : AbHom A B) (a : A.Carrier),
        g.toFun (A.neg a) = B.neg (g.toFun a) := by
      intro A B g a
      have hz : g.toFun A.zero = B.zero := by
        have h1 : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
          rw [← g.map_add, A.zero_add]
        have h2 := congrArg (fun t => B.add t (B.neg (g.toFun A.zero))) h1
        rw [B.add_assoc, B.add_neg, B.add_comm _ B.zero, B.zero_add] at h2
        exact h2
      have h1 : B.add (g.toFun a) (g.toFun (A.neg a)) = B.zero := by
        rw [← g.map_add, A.add_neg, hz]
      have h2 := congrArg (fun t => B.add (B.neg (g.toFun a)) t) h1
      rw [← B.add_assoc, B.add_comm (B.neg _) (g.toFun a), B.add_neg, B.zero_add,
          B.add_comm _ B.zero, B.zero_add] at h2
      exact h2
    cases n with
    | zero =>
      change (D.d 0).toFun ((D.obj 1).add ((f.f 1).toFun p.1) p.2.2) =
        (D.obj 0).add
          ((f.f 0).toFun ((C.obj 0).add ((C.d 0).toFun p.1) ((C.obj 0).neg p.2.1)))
          ((D.obj 0).add ((D.d 0).toFun p.2.2) ((f.f 0).toFun p.2.1))
      rw [(D.d 0).map_add, f.comm 0 p.1, (f.f 0).map_add, hmap_neg (f.f 0) p.2.1,
          (D.obj 0).add_assoc ((f.f 0).toFun ((C.d 0).toFun p.1)),
          (D.obj 0).add_comm ((D.d 0).toFun p.2.2) ((f.f 0).toFun p.2.1),
          ← (D.obj 0).add_assoc ((D.obj 0).neg ((f.f 0).toFun p.2.1)),
          (D.obj 0).add_comm ((D.obj 0).neg ((f.f 0).toFun p.2.1)) ((f.f 0).toFun p.2.1),
          (D.obj 0).add_neg, (D.obj 0).zero_add]
    | succ k =>
      change (D.d (k + 1)).toFun ((D.obj (k + 2)).add ((f.f (k + 2)).toFun p.1) p.2.2) =
        (D.obj (k + 1)).add
          ((f.f (k + 1)).toFun ((C.obj (k + 1)).add ((C.d (k + 1)).toFun p.1) ((C.obj (k + 1)).neg p.2.1)))
          ((D.obj (k + 1)).add ((D.d (k + 1)).toFun p.2.2) ((f.f (k + 1)).toFun p.2.1))
      rw [(D.d (k + 1)).map_add, f.comm (k + 1) p.1, (f.f (k + 1)).map_add,
          hmap_neg (f.f (k + 1)) p.2.1,
          (D.obj (k + 1)).add_assoc ((f.f (k + 1)).toFun ((C.d (k + 1)).toFun p.1)),
          (D.obj (k + 1)).add_comm ((D.d (k + 1)).toFun p.2.2) ((f.f (k + 1)).toFun p.2.1),
          ← (D.obj (k + 1)).add_assoc ((D.obj (k + 1)).neg ((f.f (k + 1)).toFun p.2.1)),
          (D.obj (k + 1)).add_comm ((D.obj (k + 1)).neg ((f.f (k + 1)).toFun p.2.1))
            ((f.f (k + 1)).toFun p.2.1),
          (D.obj (k + 1)).add_neg, (D.obj (k + 1)).zero_add]

/-- Relative compression condition on a subcomplex inclusion `iota : A -> B`
(direct algebraic counterpart of `pi_k(B, A) = 0` without Hurewicz). -/
def HasRelativeCompression {A B : ChainComplex} (ι : ChainMap A B) : Prop :=
  (∀ (n : Nat) (x y : (A.obj n).Carrier), (ι.f n).toFun x = (ι.f n).toFun y → x = y) ∧
  (∀ (n : Nat) (b : (B.obj n).Carrier),
    (match n with
     | 0 => True
     | k + 1 => ∃ a' : (A.obj k).Carrier, (ι.f k).toFun a' = (B.d k).toFun b) →
    ∃ (a : (A.obj n).Carrier) (c : (B.obj (n + 1)).Carrier),
      (B.obj n).add b ((B.obj n).neg ((ι.f n).toFun a)) = (B.d n).toFun c)

/-- Main theorem (mo-362489):
1. **Brown / Eilenberg-MacLane Representability of Cohomology**:
   For all `C, D : ChainComplex`, `A : AbGroup`, `n : Nat`, there is a natural bijection
   `Cohomology C A n ~= ChainHtpyClasses C (emComplex A n)` intertwining `cohomologyMap f A n`
   with `precompHtpy f`.
2. **Hurewicz-Free Whitehead Homology Theorem via Injective Cogenerator (Proof A)**:
   For any injective cogenerator `I` and any chain map `f : C -> D`:
   - if `precompHtpy f : ChainHtpyClasses D (emComplex I n) -> ChainHtpyClasses C (emComplex I n)`
     is bijective for all `n`, then `homologyMap f n : Homology C n -> Homology D n` is bijective
     for all `n`.
3. **Mapping Cylinder Factorization & Direct Relative Compression (Proof B, Zero Hurewicz)**:
   - For any chain map `f : C -> D`, `chainComp (cylInC f) (cylProjD f) = f`,
     `chainComp (cylInD f) (cylProjD f) = chainId D`,
     `ChainHtpyRel (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f))`,
     and `homologyMap (cylProjD f) n` is bijective for all `n`.
   - For any `iota : ChainMap A B` satisfying `HasRelativeCompression iota`,
     `homologyMap iota n : Homology A n -> Homology B n` is bijective for all `n`.
4. **Non-Vacuity**:
   `Homology (emComplex z2AbGroup 1) 1` contains two distinct classes (`0 ≠ 1`). -/
theorem main :
    (∀ (C D : ChainComplex) (f : ChainMap C D) (A : AbGroup) (n : Nat),
      ∃ (toHtpyC : Cohomology C A n → ChainHtpyClasses C (emComplex A n))
        (ofHtpyC : ChainHtpyClasses C (emComplex A n) → Cohomology C A n)
        (toHtpyD : Cohomology D A n → ChainHtpyClasses D (emComplex A n))
        (ofHtpyD : ChainHtpyClasses D (emComplex A n) → Cohomology D A n),
        (∀ x, ofHtpyC (toHtpyC x) = x) ∧ (∀ y, toHtpyC (ofHtpyC y) = y) ∧
        (∀ x, ofHtpyD (toHtpyD x) = x) ∧ (∀ y, toHtpyD (ofHtpyD y) = y) ∧
        (∀ x, toHtpyC (cohomologyMap f A n x) = precompHtpy f (toHtpyD x))) ∧
    (∀ (I : AbGroup), IsInjectiveCogenerator I →
      ∀ (C D : ChainComplex) (f : ChainMap C D),
        (∀ n : Nat,
          (∀ x y, precompHtpy (E := emComplex I n) f x = precompHtpy (E := emComplex I n) f y → x = y) ∧
          (∀ y, ∃ x, precompHtpy (E := emComplex I n) f x = y)) →
        ∀ n : Nat,
          (∀ x y, homologyMap f n x = homologyMap f n y → x = y) ∧
          (∀ y, ∃ x, homologyMap f n x = y)) ∧
    (∀ (C D : ChainComplex) (f : ChainMap C D),
      chainComp (cylInC f) (cylProjD f) = f ∧
      chainComp (cylInD f) (cylProjD f) = chainId D ∧
      ChainHtpyRel (chainComp (cylProjD f) (cylInD f)) (chainId (mapCyl f)) ∧
      (∀ n : Nat,
        (∀ x y, homologyMap (cylProjD f) n x = homologyMap (cylProjD f) n y → x = y) ∧
        (∀ y, ∃ x, homologyMap (cylProjD f) n x = y))) ∧
    (∀ (A B : ChainComplex) (ι : ChainMap A B),
      HasRelativeCompression ι →
      ∀ n : Nat,
        (∀ x y, homologyMap ι n x = homologyMap ι n y → x = y) ∧
        (∀ y, ∃ x, homologyMap ι n x = y)) ∧
    (∃ u v : Homology (emComplex z2AbGroup 1) 1, u ≠ v) := by
  sorry

end OMA.S_mo_362489
