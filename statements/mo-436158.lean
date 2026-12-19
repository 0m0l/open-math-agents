import Mathlib.Init

/-!
# MathOverflow 436158: Can Cyclic Homology Be Recovered from Topological Cyclic Homology?

We formalize the algebraic-topological answer to MathOverflow 436158 via mixed
complexes (the algebraic model of connective `S^1`-chain complexes / `S^1`-spectra),
Connes's cyclic bicomplex `CC(M)` (homotopy orbits `M_{hS^1}`), Connes's SBI
long exact sequence, and Frobenius equalizers (`AlgTC`):
1. **Connes SBI exact sequence**: Every mixed complex `M` admits the exact
   sequence `HH_{n+2}(M) --I--> HC_{n+2}(M) --S--> HC_n(M) --B--> HH_{n+1}(M) --I--> HC_{n+1}(M)`,
   together with `I_0 : HH_0(M) ≃ HC_0(M)` and exactness of
   `HC_0(M) --B--> HH_1(M) --I--> HC_1(M) → 0`.
2. **Positive recovery from `S^1`-equivariant base-change**: Any morphism of
   mixed complexes `φ : M → N` that is a quasi-isomorphism on Hochschild
   homology (`IsQuasiIso φ`) induces bijections on cyclic homology
   `mapHC φ n : HC_n(M) ≃ HC_n(N)` for every `n : Nat` (modeling recovery of
   `HC(S/R)` from `S^1`-equivariant `THH(S) ⊗_{THH(R)} HR` before taking
   homotopy orbits).
3. **Failure of naive base-change `E ⊗_E HR ≃ HR`**: For every abelian group `R`
   and `k : Nat`, there is a bijection `HC (trivialMixed R) (2 * k) ≃ R` while
   `HH (trivialMixed R) (2 * (k + 1))` is trivial, so even for `S = R` a
   degree-0 base-change `HR` cannot recover `HC(R/R)`.
4. **Non-recoverability of `HC` from Frobenius-equalizer `AlgTC`**: There exist
   two cyclotomic mixed complexes `(M1, φ1)` and `(M2, φ2)` whose Frobenius
   equalizers `AlgTC M1 φ1 n` and `AlgTC M2 φ2 n` are in bijection for every
   `n : Nat`, yet `HC M1 1` is trivial while `HC M2 1` has two distinct elements.
-/

namespace OMA.S_mo_436158

/-- First-principles abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (A.neg a) = B.neg (toFun a)

/-- Bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A mixed complex `(M, d, B)` modeling a connective `S^1`-chain complex. -/
structure MixedComplex where
  obj : Nat → AbGrp
  d : (n : Nat) → AbHom (obj (n + 1)) (obj n)
  B : (n : Nat) → AbHom (obj n) (obj (n + 1))
  d_sq : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero
  B_sq : ∀ n x, (B (n + 1)).toFun ((B n).toFun x) = (obj (n + 2)).zero
  dB_Bd : ∀ n x,
    (obj (n + 1)).add ((d (n + 1)).toFun ((B (n + 1)).toFun x))
      ((B n).toFun ((d n).toFun x)) = (obj (n + 1)).zero
  dB_zero : ∀ x, (d 0).toFun ((B 0).toFun x) = (obj 0).zero

/-- A morphism of mixed complexes (modeling an `S^1`-equivariant map). -/
structure MixedMor (M N : MixedComplex) where
  f : (n : Nat) → AbHom (M.obj n) (N.obj n)
  comm_d : ∀ n x, (f n).toFun ((M.d n).toFun x) = (N.d n).toFun ((f (n + 1)).toFun x)
  comm_B : ∀ n x, (f (n + 1)).toFun ((M.B n).toFun x) = (N.B n).toFun ((f n).toFun x)

/-- Hochschild `n`-cycles in `M`. -/
def HHCycle (M : MixedComplex) : Nat → Type
  | 0 => (M.obj 0).carrier
  | n + 1 => { x : (M.obj (n + 1)).carrier // (M.d n).toFun x = (M.obj n).zero }

/-- Underlying chain of a Hochschild `n`-cycle. -/
def hhVal {M : MixedComplex} : {n : Nat} → HHCycle M n → (M.obj n).carrier
  | 0, x => x
  | _ + 1, x => x.1

/-- Hochschild boundary equivalence relation in degree `n`. -/
def HHRel (M : MixedComplex) (n : Nat) (u v : HHCycle M n) : Prop :=
  ∃ y : (M.obj (n + 1)).carrier,
    (M.obj n).add (hhVal u) ((M.obj n).neg (hhVal v)) = (M.d n).toFun y

/-- Hochschild homology `HH_n(M) = H_n(M, d)`. -/
def HH (M : MixedComplex) (n : Nat) : Type :=
  Quot (HHRel M n)

/-- Zero cycle in `HHCycle M n`. -/
def hhZeroCycle (M : MixedComplex) : (n : Nat) → HHCycle M n
  | 0 => (M.obj 0).zero
  | n + 1 => ⟨(M.obj (n + 1)).zero, (M.d n).map_zero⟩

/-- Zero element of `HH M n`. -/
def hhZero (M : MixedComplex) (n : Nat) : HH M n :=
  Quot.mk (HHRel M n) (hhZeroCycle M n)

/-- Pushforward of a Hochschild `n`-cycle along a mixed-complex morphism. -/
def mapHHCycle {M N : MixedComplex} (φ : MixedMor M N) :
    (n : Nat) → HHCycle M n → HHCycle N n
  | 0, x => (φ.f 0).toFun x
  | n + 1, x => ⟨(φ.f (n + 1)).toFun x.1, by rw [← φ.comm_d, x.2, (φ.f n).map_zero]⟩

/-- Induced map `HH_n(M) → HH_n(N)`. -/
def mapHH {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) : HH M n → HH N n :=
  Quot.lift (fun u => Quot.mk (HHRel N n) (mapHHCycle φ n u))
    (fun u v ⟨y, hy⟩ => Quot.sound ⟨(φ.f (n + 1)).toFun y, by
      have hval : ∀ {k : Nat} (c : HHCycle M k),
          hhVal (mapHHCycle φ k c) = (φ.f k).toFun (hhVal c) := by
        intro k c
        cases k with
        | zero => rfl
        | succ _ => rfl
      rw [hval u, hval v, ← (φ.f n).map_neg, ← (φ.f n).map_add, hy, φ.comm_d]⟩)

/-- A mixed-complex morphism is a quasi-isomorphism if it induces bijections on all `HH_n`. -/
def IsQuasiIso {M N : MixedComplex} (φ : MixedMor M N) : Prop :=
  ∀ n : Nat, IsBijective (mapHH φ n)

/-- Direct product of two abelian groups. -/
def prodAbGrp (A B : AbGrp) : AbGrp where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun p q r => Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero := fun p => Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg := fun p => Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm := fun p q => Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

/-- Product of two abelian group homomorphisms. -/
def prodAbHom {A1 A2 B1 B2 : AbGrp} (f : AbHom A1 B1) (g : AbHom A2 B2) :
    AbHom (prodAbGrp A1 A2) (prodAbGrp B1 B2) where
  toFun := fun p => (f.toFun p.1, g.toFun p.2)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add := fun p q => Prod.ext (f.map_add p.1 q.1) (g.map_add p.2 q.2)
  map_neg := fun p => Prod.ext (f.map_neg p.1) (g.map_neg p.2)

/-- Identity homomorphism of an abelian group. -/
def idAbHom (A : AbGrp) : AbHom A A where
  toFun := fun a => a
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- Composition of abelian group homomorphisms. -/
def compAbHom {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun a => g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_neg := fun a => by rw [f.map_neg, g.map_neg]

/-- First projection from a product of abelian groups. -/
def fstAbHom (A B : AbGrp) : AbHom (prodAbGrp A B) A where
  toFun := Prod.fst
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- Second projection from a product of abelian groups. -/
def sndAbHom (A B : AbGrp) : AbHom (prodAbGrp A B) B where
  toFun := Prod.snd
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- Pairing of two abelian group homomorphisms into a product. -/
def pairAbHom {A B C : AbGrp} (f : AbHom A B) (g : AbHom A C) : AbHom A (prodAbGrp B C) where
  toFun := fun a => (f.toFun a, g.toFun a)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add := fun a b => Prod.ext (f.map_add a b) (g.map_add a b)
  map_neg := fun a => Prod.ext (f.map_neg a) (g.map_neg a)

/-- Pointwise sum of two abelian group homomorphisms. -/
def addAbHom {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun := fun a => B.add (f.toFun a) (g.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero, B.zero_add]
  map_add := fun a b => by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, ← B.add_assoc (f.toFun b), B.add_comm (f.toFun b) (g.toFun a),
        B.add_assoc (g.toFun a), ← B.add_assoc]
  map_neg := fun a => by
    rw [f.map_neg, g.map_neg]
    have hsum : B.add (B.add (B.neg (f.toFun a)) (B.neg (g.toFun a)))
        (B.add (f.toFun a) (g.toFun a)) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (B.neg (g.toFun a)),
          B.add_comm (B.neg (g.toFun a)) (f.toFun a), B.add_assoc (f.toFun a),
          B.add_left_neg, B.add_zero, B.add_left_neg]
    have h1 := congrArg (fun z => B.add z (B.neg (B.add (f.toFun a) (g.toFun a)))) hsum
    rw [B.add_assoc, B.add_comm (B.add (f.toFun a) (g.toFun a)), B.add_left_neg,
        B.add_zero, B.zero_add] at h1
    exact h1

/-- Degree-`n` abelian group of Connes's cyclic bicomplex `CC(M)`:
    `CC_0 = M_0`, `CC_1 = M_1`, `CC_{n+2} = M_{n+2} × CC_n`. -/
def ccGrp (M : MixedComplex) : Nat → AbGrp
  | 0 => M.obj 0
  | 1 => M.obj 1
  | n + 2 => prodAbGrp (M.obj (n + 2)) (ccGrp M n)

/-- Leading `M_n` component homomorphism `CC_n(M) → M_n`. -/
def ccHeadHom (M : MixedComplex) : (n : Nat) → AbHom (ccGrp M n) (M.obj n)
  | 0 => idAbHom (M.obj 0)
  | 1 => idAbHom (M.obj 1)
  | n + 2 => fstAbHom (M.obj (n + 2)) (ccGrp M n)

/-- Total differential homomorphism `D_n : CC_{n+1}(M) → CC_n(M)` of Connes's cyclic bicomplex. -/
def ccDHom (M : MixedComplex) : (n : Nat) → AbHom (ccGrp M (n + 1)) (ccGrp M n)
  | 0 => M.d 0
  | 1 =>
      addAbHom
        (compAbHom (M.d 1) (fstAbHom (M.obj 2) (M.obj 0)))
        (compAbHom (M.B 0) (sndAbHom (M.obj 2) (M.obj 0)))
  | n + 2 =>
      pairAbHom
        (addAbHom
          (compAbHom (M.d (n + 2)) (fstAbHom (M.obj (n + 3)) (ccGrp M (n + 1))))
          (compAbHom (M.B (n + 1))
            (compAbHom (ccHeadHom M (n + 1)) (sndAbHom (M.obj (n + 3)) (ccGrp M (n + 1))))))
        (compAbHom (ccDHom M n) (sndAbHom (M.obj (n + 3)) (ccGrp M (n + 1))))

/-- Cyclic `n`-cycles in `CC(M)`. -/
def HCCycle (M : MixedComplex) : Nat → Type
  | 0 => (ccGrp M 0).carrier
  | n + 1 => { x : (ccGrp M (n + 1)).carrier // (ccDHom M n).toFun x = (ccGrp M n).zero }

/-- Underlying chain of a cyclic `n`-cycle. -/
def hcVal {M : MixedComplex} : {n : Nat} → HCCycle M n → (ccGrp M n).carrier
  | 0, x => x
  | _ + 1, x => x.1

/-- Cyclic boundary equivalence relation in degree `n`. -/
def HCRel (M : MixedComplex) (n : Nat) (u v : HCCycle M n) : Prop :=
  ∃ y : (ccGrp M (n + 1)).carrier,
    (ccGrp M n).add (hcVal u) ((ccGrp M n).neg (hcVal v)) = (ccDHom M n).toFun y

/-- Cyclic homology `HC_n(M) = H_n(CC(M))` (homotopy orbits `M_{hS^1}`). -/
def HC (M : MixedComplex) (n : Nat) : Type :=
  Quot (HCRel M n)

/-- Zero cyclic `n`-cycle. -/
def hcZeroCycle (M : MixedComplex) : (n : Nat) → HCCycle M n
  | 0 => (ccGrp M 0).zero
  | n + 1 => ⟨(ccGrp M (n + 1)).zero, (ccDHom M n).map_zero⟩

/-- Zero element of `HC M n`. -/
def hcZero (M : MixedComplex) (n : Nat) : HC M n :=
  Quot.mk (HCRel M n) (hcZeroCycle M n)

/-- Chain map on Connes's cyclic bicomplex `CC(M) → CC(N)`. -/
structure CCMor (M N : MixedComplex) where
  f : (n : Nat) → AbHom (ccGrp M n) (ccGrp N n)
  comm_d : ∀ n x, (f n).toFun ((ccDHom M n).toFun x) = (ccDHom N n).toFun ((f (n + 1)).toFun x)

/-- Chain map homomorphism `CC_n(M) → CC_n(N)` induced by `φ : MixedMor M N`. -/
def mapCCHom {M N : MixedComplex} (φ : MixedMor M N) :
    (n : Nat) → AbHom (ccGrp M n) (ccGrp N n)
  | 0 => φ.f 0
  | 1 => φ.f 1
  | n + 2 => prodAbHom (φ.f (n + 2)) (mapCCHom φ n)

/-- Induced chain map `CC(M) → CC(N)` from a mixed-complex morphism `φ : MixedMor M N`. -/
def mapCCMor {M N : MixedComplex} (φ : MixedMor M N) : CCMor M N where
  f := mapCCHom φ
  comm_d := by
    have hhead : ∀ (r : Nat) (z : (ccGrp M r).carrier),
        (φ.f r).toFun ((ccHeadHom M r).toFun z) =
          (ccHeadHom N r).toFun ((mapCCHom φ r).toFun z) := by
      intro r z
      cases r with
      | zero => rfl
      | succ r' =>
        cases r' with
        | zero => rfl
        | succ _ => rfl
    have hrec : ∀ (n : Nat) (x : (ccGrp M (n + 1)).carrier),
        (mapCCHom φ n).toFun ((ccDHom M n).toFun x) =
          (ccDHom N n).toFun ((mapCCHom φ (n + 1)).toFun x) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x
        cases n with
        | zero => exact φ.comm_d 0 x
        | succ m =>
          cases m with
          | zero =>
            change (φ.f 1).toFun ((M.obj 1).add ((M.d 1).toFun x.1) ((M.B 0).toFun x.2)) =
              (N.obj 1).add ((N.d 1).toFun ((φ.f 2).toFun x.1)) ((N.B 0).toFun ((φ.f 0).toFun x.2))
            rw [(φ.f 1).map_add, φ.comm_d 1 x.1, φ.comm_B 0 x.2]
          | succ k =>
            apply Prod.ext
            · change (φ.f (k + 2)).toFun ((M.obj (k + 2)).add ((M.d (k + 2)).toFun x.1)
                  ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun x.2))) =
                (N.obj (k + 2)).add ((N.d (k + 2)).toFun ((φ.f (k + 3)).toFun x.1))
                  ((N.B (k + 1)).toFun ((ccHeadHom N (k + 1)).toFun ((mapCCHom φ (k + 1)).toFun x.2)))
              rw [(φ.f (k + 2)).map_add, φ.comm_d (k + 2) x.1, φ.comm_B (k + 1), hhead (k + 1)]
            · exact ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))) x.2
    exact hrec

/-- Pushforward of a cyclic `n`-cycle along `φ : MixedMor M N`. -/
def mapHCCycle {M N : MixedComplex} (φ : MixedMor M N) :
    (n : Nat) → HCCycle M n → HCCycle N n
  | 0, x => (φ.f 0).toFun x
  | n + 1, x => ⟨((mapCCMor φ).f (n + 1)).toFun x.1, by
      rw [← (mapCCMor φ).comm_d n, x.2, ((mapCCMor φ).f n).map_zero]⟩

/-- Induced map `HC_n(M) → HC_n(N)` on cyclic homology. -/
def mapHC {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) : HC M n → HC N n :=
  Quot.lift (fun u => Quot.mk (HCRel N n) (mapHCCycle φ n u))
    (fun u v ⟨y, hy⟩ => Quot.sound ⟨((mapCCMor φ).f (n + 1)).toFun y, by
      have hval : ∀ {k : Nat} (c : HCCycle M k),
          hcVal (mapHCCycle φ k c) = ((mapCCMor φ).f k).toFun (hcVal c) := by
        intro k c
        cases k with
        | zero => rfl
        | succ _ => rfl
      rw [hval u, hval v, ← ((mapCCMor φ).f n).map_neg, ← ((mapCCMor φ).f n).map_add, hy,
          (mapCCMor φ).comm_d n]⟩)

/-- Canonical inclusion `M_n → CC_n(M)` sending `x ↦ (x, 0)` for `n ≥ 2`. -/
def inclCC (M : MixedComplex) : (n : Nat) → (M.obj n).carrier → (ccGrp M n).carrier
  | 0, x => x
  | 1, x => x
  | n + 2, x => (x, (ccGrp M n).zero)

/-- Cycle-level inclusion `I : HHCycle M n → HCCycle M n`. -/
def mapICycle (M : MixedComplex) : (n : Nat) → HHCycle M n → HCCycle M n
  | 0, x => x
  | 1, x => x
  | n + 2, x => ⟨(x.1, (ccGrp M n).zero), by
      cases n with
      | zero =>
        change (M.obj 1).add ((M.d 1).toFun x.1) ((M.B 0).toFun (M.obj 0).zero) = (M.obj 1).zero
        rw [x.2, (M.B 0).map_zero, (M.obj 1).zero_add]
      | succ k =>
        apply Prod.ext
        · change (M.obj (k + 2)).add ((M.d (k + 2)).toFun x.1)
              ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun (ccGrp M (k + 1)).zero)) = (M.obj (k + 2)).zero
          rw [x.2, (ccHeadHom M (k + 1)).map_zero, (M.B (k + 1)).map_zero, (M.obj (k + 2)).zero_add]
        · exact (ccDHom M k).map_zero⟩

/-- Connes's `I` map `I_n : HH_n(M) → HC_n(M)`. -/
def mapI (M : MixedComplex) (n : Nat) : HH M n → HC M n :=
  Quot.lift (fun u => Quot.mk (HCRel M n) (mapICycle M n u))
    (fun u v ⟨y, hy⟩ => Quot.sound ⟨inclCC M (n + 1) y, by
      cases n with
      | zero => exact hy
      | succ m =>
        cases m with
        | zero =>
          change (M.obj 1).add u.1 ((M.obj 1).neg v.1) =
            (M.obj 1).add ((M.d 1).toFun y) ((M.B 0).toFun (M.obj 0).zero)
          rw [(M.B 0).map_zero, (M.obj 1).add_zero]
          exact hy
        | succ k =>
          have hneg0 : (ccGrp M k).neg (ccGrp M k).zero = (ccGrp M k).zero := by
            have h := (ccGrp M k).add_left_neg (ccGrp M k).zero
            rw [(ccGrp M k).add_zero] at h
            exact h
          apply Prod.ext
          · change (M.obj (k + 2)).add u.1 ((M.obj (k + 2)).neg v.1) =
              (M.obj (k + 2)).add ((M.d (k + 2)).toFun y)
                ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun (ccGrp M (k + 1)).zero))
            rw [(ccHeadHom M (k + 1)).map_zero, (M.B (k + 1)).map_zero, (M.obj (k + 2)).add_zero]
            exact hy
          · change (ccGrp M k).add (ccGrp M k).zero ((ccGrp M k).neg (ccGrp M k).zero) =
              (ccDHom M k).toFun (ccGrp M (k + 1)).zero
            rw [hneg0, (ccGrp M k).zero_add, (ccDHom M k).map_zero]⟩)

/-- Cycle-level periodicity map `S : HCCycle M (n + 2) → HCCycle M n`. -/
def mapSCycle (M : MixedComplex) : (n : Nat) → HCCycle M (n + 2) → HCCycle M n
  | 0, x => x.1.2
  | _ + 1, x => ⟨x.1.2, congrArg Prod.snd x.2⟩

/-- Connes's periodicity map `S_n : HC_{n+2}(M) → HC_n(M)`. -/
def mapS (M : MixedComplex) (n : Nat) : HC M (n + 2) → HC M n :=
  Quot.lift (fun u => Quot.mk (HCRel M n) (mapSCycle M n u))
    (fun u v ⟨y, hy⟩ => Quot.sound ⟨y.2, by
      cases n with
      | zero => exact congrArg Prod.snd hy
      | succ _ => exact congrArg Prod.snd hy⟩)

/-- Cycle-level Connes connecting map `B : HCCycle M n → HHCycle M (n + 1)`. -/
def mapBCycle (M : MixedComplex) : (n : Nat) → HCCycle M n → HHCycle M (n + 1)
  | 0, x => ⟨(M.B 0).toFun x, M.dB_zero x⟩
  | 1, x => ⟨(M.B 1).toFun x.1, by
      have h := M.dB_Bd 0 x.1
      change (M.obj 1).add ((M.d 1).toFun ((M.B 1).toFun x.1))
          ((M.B 0).toFun ((M.d 0).toFun x.1)) = (M.obj 1).zero at h
      have hx : (M.d 0).toFun x.1 = (M.obj 0).zero := x.2
      rw [hx, (M.B 0).map_zero, (M.obj 1).add_zero] at h
      exact h⟩
  | k + 2, x => ⟨(M.B (k + 2)).toFun x.1.1, by
      have h := M.dB_Bd (k + 1) x.1.1
      cases k with
      | zero =>
        let x1 : (M.obj 2).carrier := x.1.1
        let x2 : (M.obj 0).carrier := x.1.2
        have hfst' : (M.obj 1).add ((M.d 1).toFun x1) ((M.B 0).toFun x2) = (M.obj 1).zero := x.2
        have hB : (M.obj 2).add ((M.B 1).toFun ((M.d 1).toFun x1)) ((M.B 1).toFun ((M.B 0).toFun x2)) = (M.obj 2).zero := by
          have h1 := congrArg (M.B 1).toFun hfst'
          have hadd : (M.B 1).toFun ((M.obj 1).add ((M.d 1).toFun x1) ((M.B 0).toFun x2)) =
              (M.obj 2).add ((M.B 1).toFun ((M.d 1).toFun x1)) ((M.B 1).toFun ((M.B 0).toFun x2)) :=
            (M.B 1).map_add _ _
          have hz : (M.B 1).toFun (M.obj 1).zero = (M.obj 2).zero := (M.B 1).map_zero
          rw [hadd, hz] at h1
          exact h1
        have hBsq : (M.B 1).toFun ((M.B 0).toFun x2) = (M.obj 2).zero := M.B_sq 0 x2
        rw [hBsq, (M.obj 2).add_zero] at hB
        have h2 : (M.obj 2).add ((M.d 2).toFun ((M.B 2).toFun x1)) ((M.B 1).toFun ((M.d 1).toFun x1)) = (M.obj 2).zero := h
        rw [hB, (M.obj 2).add_zero] at h2
        exact h2
      | succ j =>
        have hfst : (M.obj (j + 2)).add ((M.d (j + 2)).toFun x.1.1)
            ((M.B (j + 1)).toFun ((ccHeadHom M (j + 1)).toFun x.1.2)) = (M.obj (j + 2)).zero :=
          congrArg Prod.fst x.2
        have hB := congrArg (M.B (j + 2)).toFun hfst
        rw [(M.B (j + 2)).map_add, M.B_sq (j + 1), (M.obj (j + 3)).add_zero, (M.B (j + 2)).map_zero] at hB
        rw [hB, (M.obj (j + 3)).add_zero] at h
        exact h⟩

/-- Connes's connecting homomorphism `B_n : HC_n(M) → HH_{n+1}(M)`. -/
def mapB (M : MixedComplex) (n : Nat) : HC M n → HH M (n + 1) :=
  Quot.lift (fun u => Quot.mk (HHRel M (n + 1)) (mapBCycle M n u))
    (fun u v ⟨y, hy⟩ => Quot.sound ⟨(M.obj (n + 2)).neg ((M.B (n + 1)).toFun ((ccHeadHom M (n + 1)).toFun y)), by
      have hneg_zero : ∀ (G : AbGrp) (a b : G.carrier), G.add a b = G.zero → b = G.neg a := by
        intro G a b hab
        have h1 := congrArg (G.add (G.neg a)) hab
        rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
        exact h1
      cases n with
      | zero =>
        let u' : (M.obj 0).carrier := u
        let v' : (M.obj 0).carrier := v
        let y' : (M.obj 1).carrier := y
        have hy' : (M.obj 0).add u' ((M.obj 0).neg v') = (M.d 0).toFun y' := hy
        have hneg : (M.B 0).toFun ((M.obj 0).neg v') = (M.obj 1).neg ((M.B 0).toFun v') := (M.B 0).map_neg v'
        have hadd : (M.B 0).toFun ((M.obj 0).add u' ((M.obj 0).neg v')) =
            (M.obj 1).add ((M.B 0).toFun u') ((M.B 0).toFun ((M.obj 0).neg v')) := (M.B 0).map_add _ _
        have hdneg : (M.d 1).toFun ((M.obj 2).neg ((M.B 1).toFun y')) =
            (M.obj 1).neg ((M.d 1).toFun ((M.B 1).toFun y')) := (M.d 1).map_neg _
        change (M.obj 1).add ((M.B 0).toFun u') ((M.obj 1).neg ((M.B 0).toFun v')) =
          (M.d 1).toFun ((M.obj 2).neg ((M.B 1).toFun y'))
        rw [← hneg, ← hadd, hy', hdneg]
        exact hneg_zero (M.obj 1) _ _ (M.dB_Bd 0 y')
      | succ m =>
        cases m with
        | zero =>
          let u1 : (M.obj 1).carrier := u.1
          let v1 : (M.obj 1).carrier := v.1
          let y1 : (M.obj 2).carrier := y.1
          let y2 : (M.obj 0).carrier := y.2
          have hy' : (M.obj 1).add u1 ((M.obj 1).neg v1) =
              (M.obj 1).add ((M.d 1).toFun y1) ((M.B 0).toFun y2) := hy
          have hneg : (M.B 1).toFun ((M.obj 1).neg v1) = (M.obj 2).neg ((M.B 1).toFun v1) := (M.B 1).map_neg v1
          have hadd1 : (M.B 1).toFun ((M.obj 1).add u1 ((M.obj 1).neg v1)) =
              (M.obj 2).add ((M.B 1).toFun u1) ((M.B 1).toFun ((M.obj 1).neg v1)) := (M.B 1).map_add _ _
          have hadd2 : (M.B 1).toFun ((M.obj 1).add ((M.d 1).toFun y1) ((M.B 0).toFun y2)) =
              (M.obj 2).add ((M.B 1).toFun ((M.d 1).toFun y1)) ((M.B 1).toFun ((M.B 0).toFun y2)) := (M.B 1).map_add _ _
          have hBsq : (M.B 1).toFun ((M.B 0).toFun y2) = (M.obj 2).zero := M.B_sq 0 y2
          have hdneg : (M.d 2).toFun ((M.obj 3).neg ((M.B 2).toFun y1)) =
              (M.obj 2).neg ((M.d 2).toFun ((M.B 2).toFun y1)) := (M.d 2).map_neg _
          change (M.obj 2).add ((M.B 1).toFun u1) ((M.obj 2).neg ((M.B 1).toFun v1)) =
            (M.d 2).toFun ((M.obj 3).neg ((M.B 2).toFun y1))
          rw [← hneg, ← hadd1, hy', hadd2, hBsq, (M.obj 2).add_zero, hdneg]
          exact hneg_zero (M.obj 2) _ _ (M.dB_Bd 1 y1)
        | succ k =>
          have hfst : (M.obj (k + 2)).add u.1.1 ((M.obj (k + 2)).neg v.1.1) =
              (M.obj (k + 2)).add ((M.d (k + 2)).toFun y.1)
                ((M.B (k + 1)).toFun ((ccHeadHom M (k + 1)).toFun y.2)) :=
            congrArg Prod.fst hy
          change (M.obj (k + 3)).add ((M.B (k + 2)).toFun u.1.1)
              ((M.obj (k + 3)).neg ((M.B (k + 2)).toFun v.1.1)) =
            (M.d (k + 3)).toFun ((M.obj (k + 4)).neg ((M.B (k + 3)).toFun y.1))
          rw [← (M.B (k + 2)).map_neg, ← (M.B (k + 2)).map_add, hfst, (M.B (k + 2)).map_add,
              M.B_sq (k + 1), (M.obj (k + 3)).add_zero, (M.d (k + 3)).map_neg]
          exact hneg_zero (M.obj (k + 3)) _ _ (M.dB_Bd (k + 2) y.1)⟩)

/-- Trivial one-element abelian group. -/
def unitAbGrp : AbGrp where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Zero homomorphism between any two abelian groups. -/
def zeroAbHom (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

/-- Trivial mixed complex `HR` concentrated in degree `0` with `obj 0 = R` and `d = 0, B = 0`. -/
def trivialMixed (R : AbGrp) : MixedComplex where
  obj := fun
    | 0 => R
    | _ + 1 => unitAbGrp
  d := fun _ => zeroAbHom _ _
  B := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl
  B_sq := fun _ _ => rfl
  dB_Bd := fun _ _ => rfl
  dB_zero := fun _ => rfl

/-- Algebraic TC (equalizer of a cyclotomic Frobenius endomorphism `φ : M → M` and `id`
    on cyclic homology `HC_n(M)`). -/
def AlgTC (M : MixedComplex) (φ : MixedMor M M) (n : Nat) : Type :=
  { x : HC M n // mapHC φ n x = x }

theorem main :
    -- 1. Connes SBI exact sequence for every mixed complex M
    (∀ (M : MixedComplex),
      IsBijective (mapI M 0) ∧
      (∀ y : HC M 1, ∃ x : HH M 1, mapI M 1 x = y) ∧
      (∀ x : HH M 1, mapI M 1 x = hcZero M 1 ↔ ∃ z : HC M 0, mapB M 0 z = x) ∧
      (∀ n : Nat,
        (∀ y : HC M (n + 2), mapS M n y = hcZero M n ↔ ∃ x : HH M (n + 2), mapI M (n + 2) x = y) ∧
        (∀ z : HC M n, mapB M n z = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), mapS M n y = z) ∧
        (∀ x : HH M (n + 1), mapI M (n + 1) x = hcZero M (n + 1) ↔ ∃ z : HC M n, mapB M n z = x))) ∧
    -- 2. Positive recovery: any S^1-equivariant quasi-isomorphism induces bijections on all HC_n
    (∀ (M N : MixedComplex) (φ : MixedMor M N),
      IsQuasiIso φ → ∀ n : Nat, IsBijective (mapHC φ n)) ∧
    -- 3. Failure of naive base-change E ⊗_E HR ≃ HR: HC_{2k}(HR) ≃ R while HH_{2(k+1)}(HR) = 0
    (∀ (R : AbGrp) (k : Nat),
      (∃ e : HC (trivialMixed R) (2 * k) → R.carrier, IsBijective e) ∧
      (∀ x : HH (trivialMixed R) (2 * (k + 1)), x = hhZero (trivialMixed R) (2 * (k + 1)))) ∧
    -- 4. Non-recoverability of HC from Frobenius-equalizer AlgTC
    (∃ (M1 M2 : MixedComplex) (φ1 : MixedMor M1 M1) (φ2 : MixedMor M2 M2),
      (∀ n : Nat, ∃ e : AlgTC M1 φ1 n → AlgTC M2 φ2 n, IsBijective e) ∧
      (∀ x y : HC M1 1, x = y) ∧
      (∃ x y : HC M2 1, x ≠ y)) := by
  sorry

end OMA.S_mo_436158
