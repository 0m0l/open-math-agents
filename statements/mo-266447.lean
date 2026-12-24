import Mathlib.Logic.Basic

/-!
# MathOverflow 266447: Restriction of Scalars from an Azumaya Algebra and
# Preservation of Perfect and Compact Objects in Derived/Homotopy Categories

This file formalizes the core mathematical questions of MathOverflow 266447
from first principles:
1. Every Azumaya algebra `A` over a commutative ring `R` (finitely generated
   projective over `R`, unimodular/faithful, with canonical enveloping-algebra
   isomorphism `A ⊗_R A^op ≃ End_R(A)`) is separable over `R`.
2. For any finitely generated projective, separable `R`-algebra `A`, restriction
   of scalars `π_* : Mod(A) → Mod(R)` preserves and reflects finitely generated
   projective (equivalently dualizable) modules (Kuznetsov's Lemma 10.4).
3. At the chain-complex level, `π_*` is exact (preserves quasi-isomorphisms)
   and preserves bounded complexes of finitely generated projective modules;
   conversely, every `A`-complex `M` is a strict natural chain-level retract
   of the exact coinduced complex `Hom_R(A, π_* M)`, which maps bounded
   complexes of finitely generated projective `R`-modules to bounded complexes
   of finitely generated projective `A`-modules and preserves quasi-isomorphisms
   and chain homotopies.
4. Restriction of scalars `π_*` preserves and reflects compact objects in the
   homotopy category of chain complexes: `M` is compact in `K(Mod(A))` if and
   only if `π_* M` is compact in `K(Mod(R))`.
-/

namespace OMA.S_mo_266447

/-- An associative unital ring. -/
structure RingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A commutative unital ring. -/
structure CommRingData extends RingData where
  mul_comm : ∀ a b, mul a b = mul b a

/-- An associative `R`-algebra given by a central ring homomorphism `algMap : R → A`. -/
structure RAlgebra (R : CommRingData) where
  ring : RingData
  algMap : R.Carrier → ring.Carrier
  map_zero : algMap R.zero = ring.zero
  map_one : algMap R.one = ring.one
  map_add : ∀ r s, algMap (R.add r s) = ring.add (algMap r) (algMap s)
  map_mul : ∀ r s, algMap (R.mul r s) = ring.mul (algMap r) (algMap s)
  map_central : ∀ r a, ring.mul (algMap r) a = ring.mul a (algMap r)

/-- A left `A`-module. -/
structure ModData (A : RingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : A.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (A.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (A.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul A.one x = x

/-- An `A`-module homomorphism. -/
structure ModHom {A : RingData} (M N : ModData A) where
  fn : M.Carrier → N.Carrier
  map_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ a x, fn (M.smul a x) = N.smul a (fn x)

/-- Regular left module `A` over itself. -/
abbrev regMod (A : RingData) : ModData A where
  Carrier := A.Carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.mul
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  add_left_neg := A.add_left_neg
  smul_add := A.left_distrib
  add_smul := A.right_distrib
  mul_smul := A.mul_assoc
  one_smul := A.one_mul

/-- Restriction of scalars `π_* : Mod(A) → Mod(R)`. -/
abbrev restrictMod {R : CommRingData} (A : RAlgebra R) (M : ModData A.ring) :
    ModData R.toRingData where
  Carrier := M.Carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := fun r x => M.smul (A.algMap r) x
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm
  add_left_neg := M.add_left_neg
  smul_add := fun r x y => M.smul_add (A.algMap r) x y
  add_smul := fun r s x => by
    rw [A.map_add, M.add_smul]
  mul_smul := fun r s x => by
    rw [A.map_mul, M.mul_smul]
  one_smul := fun x => by
    rw [A.map_one, M.one_smul]

/-- Finite sum of `n` elements in an `A`-module. -/
def finSum {A : RingData} (M : ModData A) : (n : Nat) → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | k + 1, f =>
    M.add (finSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨k, Nat.lt_succ_self k⟩)

/-- An `A`-module `M` is finitely generated projective (equivalently dualizable)
    if it admits a finite dual basis `(u_i, λ_i)`. -/
def IsFGProjective {A : RingData} (M : ModData A) : Prop :=
  ∃ (n : Nat) (u : Fin n → M.Carrier) (lam : Fin n → ModHom M (regMod A)),
    ∀ x : M.Carrier, finSum M n (fun i => M.smul ((lam i).fn x) (u i)) = x

/-- An `R`-bilinear map `A × A → N`. -/
structure RBilinear {R : CommRingData} (A : RAlgebra R) (N : ModData R.toRingData) where
  fn : A.ring.Carrier → A.ring.Carrier → N.Carrier
  map_add_left : ∀ x1 x2 y, fn (A.ring.add x1 x2) y = N.add (fn x1 y) (fn x2 y)
  map_add_right : ∀ x y1 y2, fn x (A.ring.add y1 y2) = N.add (fn x y1) (fn x y2)
  map_smul_left : ∀ r x y, fn (A.ring.mul (A.algMap r) x) y = N.smul r (fn x y)
  map_smul_right : ∀ r x y, fn x (A.ring.mul (A.algMap r) y) = N.smul r (fn x y)

/-- An `R`-algebra `A` is separable over `R` if it admits a separability idempotent
    `∑ x_k ⊗ y_k ∈ A ⊗_R A^op` (characterized via the universal property of `A ⊗_R A^op`). -/
def IsSeparable {R : CommRingData} (A : RAlgebra R) : Prop :=
  ∃ (r : Nat) (x y : Fin r → A.ring.Carrier),
    finSum (regMod A.ring) r (fun k => A.ring.mul (x k) (y k)) = A.ring.one ∧
    ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a : A.ring.Carrier),
      finSum N r (fun k => B.fn (A.ring.mul a (x k)) (y k)) =
      finSum N r (fun k => B.fn (x k) (A.ring.mul (y k) a))

/-- An `R`-algebra `A` is Azumaya over `R` if:
    (1) `A` is finitely generated projective as an `R`-module;
    (2) `A` is unimodular over `R` (there exist `q_j ∈ A`, `g_j ∈ Hom_R(A, R)` with `∑ g_j(q_j) = 1`);
    (3) the canonical map `Φ : A ⊗_R A^op → End_R(A)`, `a ⊗ b ↦ (z ↦ a z b)` is an isomorphism
        (surjective onto `End_R(A)` and injective on `A ⊗_R A^op` via `R`-bilinear maps). -/
def IsAzumaya {R : CommRingData} (A : RAlgebra R) : Prop :=
  IsFGProjective (restrictMod A (regMod A.ring)) ∧
  (∃ (m : Nat) (q : Fin m → A.ring.Carrier)
     (g : Fin m → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData)),
     finSum (regMod R.toRingData) m (fun j => (g j).fn (q j)) = R.one) ∧
  (∀ α : ModHom (restrictMod A (regMod A.ring)) (restrictMod A (regMod A.ring)),
     ∃ (s : Nat) (u v : Fin s → A.ring.Carrier),
       ∀ z : A.ring.Carrier,
         finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k)) = α.fn z) ∧
  (∀ (s : Nat) (u v : Fin s → A.ring.Carrier),
     (∀ z : A.ring.Carrier,
        finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k)) = A.ring.zero) →
     ∀ (N : ModData R.toRingData) (B : RBilinear A N),
       finSum N s (fun k => B.fn (u k) (v k)) = N.zero)

/-- Coinduced left `A`-module `Hom_R(A, N)` with action `(a · φ)(b) = φ(b a)`. -/
def homMod {R : CommRingData} (A : RAlgebra R) (N : ModData R.toRingData) :
    ModData A.ring where
  Carrier := ModHom (restrictMod A (regMod A.ring)) N
  zero := {
    fn := fun _ => N.zero
    map_add := fun _ _ => (N.zero_add N.zero).symm
    map_smul := fun r _ => by
      have h0 : N.smul r N.zero = N.zero := by
        have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
          rw [← N.smul_add, N.zero_add]
        have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
        rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
        exact h2
      exact h0.symm
  }
  add := fun φ ψ => {
    fn := fun b => N.add (φ.fn b) (ψ.fn b)
    map_add := fun x y => by
      rw [φ.map_add, ψ.map_add, N.add_assoc, ← N.add_assoc (φ.fn y),
          N.add_comm (φ.fn y) (ψ.fn x), N.add_assoc (ψ.fn x), ← N.add_assoc]
    map_smul := fun r x => by
      rw [φ.map_smul, ψ.map_smul, N.smul_add]
  }
  neg := fun φ => {
    fn := fun b => N.neg (φ.fn b)
    map_add := fun x y => by
      rw [φ.map_add]
      have hsum : N.add (N.add (φ.fn x) (φ.fn y)) (N.add (N.neg (φ.fn x)) (N.neg (φ.fn y))) = N.zero := by
        rw [N.add_assoc, ← N.add_assoc (φ.fn y), N.add_comm (φ.fn y) (N.neg (φ.fn x)),
            N.add_assoc (N.neg (φ.fn x)), N.add_comm (φ.fn y) (N.neg (φ.fn y)),
            N.add_left_neg, N.add_comm (N.neg (φ.fn x)) N.zero, N.zero_add,
            N.add_comm (φ.fn x), N.add_left_neg]
      have h2 := congrArg (N.add (N.neg (N.add (φ.fn x) (φ.fn y)))) hsum
      rw [← N.add_assoc, N.add_left_neg, N.zero_add,
          N.add_comm (N.neg (N.add (φ.fn x) (φ.fn y))) N.zero, N.zero_add] at h2
      exact h2.symm
    map_smul := fun r x => by
      rw [φ.map_smul]
      have hsum : N.add (N.smul r (φ.fn x)) (N.smul r (N.neg (φ.fn x))) = N.zero := by
        rw [← N.smul_add, N.add_comm (φ.fn x), N.add_left_neg]
        have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
          rw [← N.smul_add, N.zero_add]
        have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
        rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
        exact h2
      have h2 := congrArg (N.add (N.neg (N.smul r (φ.fn x)))) hsum
      rw [← N.add_assoc, N.add_left_neg, N.zero_add,
          N.add_comm (N.neg (N.smul r (φ.fn x))) N.zero, N.zero_add] at h2
      exact h2.symm
  }
  smul := fun a φ => {
    fn := fun b => φ.fn (A.ring.mul b a)
    map_add := fun x y => by
      rw [A.ring.right_distrib, φ.map_add]
    map_smul := fun r x => by
      change φ.fn (A.ring.mul (A.ring.mul (A.algMap r) x) a) = N.smul r (φ.fn (A.ring.mul x a))
      rw [A.ring.mul_assoc]
      exact φ.map_smul r (A.ring.mul x a)
  }
  add_assoc := fun x y z => by
    cases x; cases y; cases z; congr 1; funext b; exact N.add_assoc _ _ _
  zero_add := fun x => by
    cases x; congr 1; funext b; exact N.zero_add _
  add_comm := fun x y => by
    cases x; cases y; congr 1; funext b; exact N.add_comm _ _
  add_left_neg := fun x => by
    cases x; congr 1; funext b; exact N.add_left_neg _
  smul_add := fun a x y => by
    cases x; cases y; congr 1
  add_smul := fun a b x => by
    cases x with
    | mk f ha _ => congr 1; funext c; dsimp only; rw [A.ring.left_distrib, ha]
  mul_smul := fun a b x => by
    cases x; congr 1; funext c; dsimp only; rw [A.ring.mul_assoc]
  one_smul := fun x => by
    cases x; congr 1; funext c; dsimp only; rw [A.ring.mul_one]

/-- A `ℤ`-graded chain complex of `A`-modules. -/
structure ChainComplex (A : RingData) where
  obj : Int → ModData A
  d : ∀ n : Int, ModHom (obj n) (obj (n - 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier), (d (n - 1)).fn ((d n).fn x) = (obj ((n - 1) - 1)).zero

/-- A chain map between chain complexes of `A`-modules. -/
structure ChainMap {A : RingData} (M N : ChainComplex A) where
  f : ∀ n : Int, ModHom (M.obj n) (N.obj n)
  comm : ∀ (n : Int) (x : (M.obj n).Carrier),
    (N.d n).fn ((f n).fn x) = (f (n - 1)).fn ((M.d n).fn x)

/-- A chain homotopy between two chain maps `f, g : M → N`. -/
structure ChainHomotopy {A : RingData} {M N : ChainComplex A} (f g : ChainMap M N) where
  h : ∀ n : Int, ModHom (M.obj n) (N.obj (n + 1))
  homotopy : ∀ (n : Int) (x : (M.obj n).Carrier),
    (N.obj n).add ((f.f n).fn x) ((N.obj n).neg ((g.f n).fn x)) =
    (N.obj n).add
      (cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn ((h n).fn x)))
      (cast (by rw [Int.sub_add_cancel]) ((h (n - 1)).fn ((M.d n).fn x)))

/-- A chain map is a quasi-isomorphism if it induces a bijection on homology in every degree. -/
def IsQuasiIso {A : RingData} {M N : ChainComplex A} (f : ChainMap M N) : Prop :=
  ∀ n : Int,
    (∀ z : (N.obj n).Carrier, (N.d n).fn z = (N.obj (n - 1)).zero →
      ∃ (x : (M.obj n).Carrier) (b : (N.obj (n + 1)).Carrier),
        (M.d n).fn x = (M.obj (n - 1)).zero ∧
        (N.obj n).add ((f.f n).fn x) ((N.obj n).neg z) =
          cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn b)) ∧
    (∀ (x : (M.obj n).Carrier) (b : (N.obj (n + 1)).Carrier),
      (M.d n).fn x = (M.obj (n - 1)).zero →
      (f.f n).fn x = cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn b) →
      ∃ c : (M.obj (n + 1)).Carrier,
        x = cast (by rw [Int.add_sub_cancel]) ((M.d (n + 1)).fn c))

/-- A chain complex is bounded of finitely generated projective modules. -/
def IsBoundedFGProj {A : RingData} (P : ChainComplex A) : Prop :=
  (∃ a b : Int, ∀ n : Int, (n < a ∨ b < n) → ∀ x : (P.obj n).Carrier, x = (P.obj n).zero) ∧
  (∀ n : Int, IsFGProjective (P.obj n))

/-- Restriction of scalars on chain complexes. -/
def restrictComplex {R : CommRingData} (A : RAlgebra R) (M : ChainComplex A.ring) :
    ChainComplex R.toRingData where
  obj := fun n => restrictMod A (M.obj n)
  d := fun n => {
    fn := (M.d n).fn
    map_add := (M.d n).map_add
    map_smul := fun r x => (M.d n).map_smul (A.algMap r) x
  }
  d_sq := M.d_sq

/-- Restriction of scalars on chain maps. -/
def restrictChainMap {R : CommRingData} (A : RAlgebra R) {M N : ChainComplex A.ring}
    (φ : ChainMap M N) : ChainMap (restrictComplex A M) (restrictComplex A N) where
  f := fun n => {
    fn := (φ.f n).fn
    map_add := (φ.f n).map_add
    map_smul := fun r x => (φ.f n).map_smul (A.algMap r) x
  }
  comm := φ.comm

/-- Coinduced chain complex `Hom_R(A, N)`. -/
def homComplex {R : CommRingData} (A : RAlgebra R) (N : ChainComplex R.toRingData) :
    ChainComplex A.ring where
  obj := fun n => homMod A (N.obj n)
  d := fun n => {
    fn := fun φ => {
      fn := fun b => (N.d n).fn (φ.fn b)
      map_add := fun x y => by rw [φ.map_add, (N.d n).map_add]
      map_smul := fun r x => by rw [φ.map_smul, (N.d n).map_smul]
    }
    map_add := fun φ ψ => by
      congr 1; funext b; exact (N.d n).map_add (φ.fn b) (ψ.fn b)
    map_smul := fun a φ => rfl
  }
  d_sq := fun n φ => by
    change ModHom.mk (fun b => (N.d (n - 1)).fn ((N.d n).fn (φ.fn b))) _ _ =
           ModHom.mk (fun _ => (N.obj ((n - 1) - 1)).zero) _ _
    congr 1; funext b; exact N.d_sq n (φ.fn b)

/-- Coinduced chain map `Hom_R(A, g)`. -/
def homChainMap {R : CommRingData} (A : RAlgebra R) {M N : ChainComplex R.toRingData}
    (g : ChainMap M N) : ChainMap (homComplex A M) (homComplex A N) where
  f := fun n => {
    fn := fun φ => {
      fn := fun b => (g.f n).fn (φ.fn b)
      map_add := fun x y => by rw [φ.map_add, (g.f n).map_add]
      map_smul := fun r x => by rw [φ.map_smul, (g.f n).map_smul]
    }
    map_add := fun φ ψ => by
      congr 1; funext b; exact (g.f n).map_add (φ.fn b) (ψ.fn b)
    map_smul := fun a φ => rfl
  }
  comm := fun n φ => by
    change ModHom.mk (fun b => (N.d n).fn ((g.f n).fn (φ.fn b))) _ _ =
           ModHom.mk (fun b => (g.f (n - 1)).fn ((M.d n).fn (φ.fn b))) _ _
    congr 1; funext b; exact g.comm n (φ.fn b)

/-- Direct sum of a family of `A`-modules (elements with finite support). -/
def directSumMod {A : RingData} (I : Type) (F : I → ModData A) : ModData A where
  Carrier := { v : ∀ i : I, (F i).Carrier // ∃ S : List I, ∀ i : I, i ∉ S → v i = (F i).zero }
  zero := ⟨fun i => (F i).zero, ⟨[], fun _ _ => rfl⟩⟩
  add := fun u v =>
    ⟨fun i => (F i).add (u.val i) (v.val i), by
      rcases u.property with ⟨Su, hSu⟩
      rcases v.property with ⟨Sv, hSv⟩
      refine ⟨Su ++ Sv, fun i hi => ?_⟩
      have hu : i ∉ Su := fun h => hi (List.mem_append_left Sv h)
      have hv : i ∉ Sv := fun h => hi (List.mem_append_right Su h)
      dsimp only; rw [hSu i hu, hSv i hv, (F i).zero_add]⟩
  neg := fun u =>
    ⟨fun i => (F i).neg (u.val i), by
      rcases u.property with ⟨Su, hSu⟩
      refine ⟨Su, fun i hi => ?_⟩
      dsimp only; rw [hSu i hi]
      have h0 := (F i).add_left_neg (F i).zero
      rw [(F i).add_comm, (F i).zero_add] at h0
      exact h0⟩
  smul := fun a u =>
    ⟨fun i => (F i).smul a (u.val i), by
      rcases u.property with ⟨Su, hSu⟩
      refine ⟨Su, fun i hi => ?_⟩
      dsimp only; rw [hSu i hi]
      have h1 : (F i).add ((F i).smul a (F i).zero) ((F i).smul a (F i).zero) =
          (F i).smul a (F i).zero := by
        rw [← (F i).smul_add, (F i).zero_add]
      have h2 := congrArg ((F i).add ((F i).neg ((F i).smul a (F i).zero))) h1
      rw [← (F i).add_assoc, (F i).add_left_neg, (F i).zero_add] at h2
      exact h2⟩
  add_assoc := fun u v w => Subtype.ext (funext fun i => (F i).add_assoc _ _ _)
  zero_add := fun u => Subtype.ext (funext fun i => (F i).zero_add _)
  add_comm := fun u v => Subtype.ext (funext fun i => (F i).add_comm _ _)
  add_left_neg := fun u => Subtype.ext (funext fun i => (F i).add_left_neg _)
  smul_add := fun a u v => Subtype.ext (funext fun i => (F i).smul_add _ _ _)
  add_smul := fun a b u => Subtype.ext (funext fun i => (F i).add_smul _ _ _)
  mul_smul := fun a b u => Subtype.ext (funext fun i => (F i).mul_smul _ _ _)
  one_smul := fun u => Subtype.ext (funext fun i => (F i).one_smul _)

/-- Direct sum of a family of chain complexes of `A`-modules. -/
def directSumComplex {A : RingData} (I : Type) (F : I → ChainComplex A) : ChainComplex A where
  obj := fun n => directSumMod I (fun i => (F i).obj n)
  d := fun n => {
    fn := fun u =>
      ⟨fun i => ((F i).d n).fn (u.val i), by
        rcases u.property with ⟨S, hS⟩
        refine ⟨S, fun i hi => ?_⟩
        dsimp only; rw [hS i hi]
        have h1 : ((F i).obj (n - 1)).add (((F i).d n).fn ((F i).obj n).zero)
            (((F i).d n).fn ((F i).obj n).zero) = (((F i).d n).fn ((F i).obj n).zero) := by
          rw [← ((F i).d n).map_add, ((F i).obj n).zero_add]
        have h2 := congrArg (((F i).obj (n - 1)).add (((F i).obj (n - 1)).neg (((F i).d n).fn ((F i).obj n).zero))) h1
        rw [← ((F i).obj (n - 1)).add_assoc, ((F i).obj (n - 1)).add_left_neg, ((F i).obj (n - 1)).zero_add] at h2
        exact h2⟩
    map_add := fun u v => Subtype.ext (funext fun i => ((F i).d n).map_add (u.val i) (v.val i))
    map_smul := fun a u => Subtype.ext (funext fun i => ((F i).d n).map_smul a (u.val i))
  }
  d_sq := fun n u => Subtype.ext (funext fun i => (F i).d_sq n (u.val i))

/-- A chain complex `M` is compact in the homotopy category `K(Mod(A))` if every
    chain map `M → ⨁_{i ∈ I} F_i` factors up to chain homotopy through a finite subsum. -/
def IsCompactInK {A : RingData} (M : ChainComplex A) : Prop :=
  ∀ (I : Type) (F : I → ChainComplex A) (f : ChainMap M (directSumComplex I F)),
    ∃ (S : List I) (g : ChainMap M (directSumComplex I F)),
      (∀ (n : Int) (x : (M.obj n).Carrier) (i : I), i ∉ S → ((g.f n).fn x).val i = ((F i).obj n).zero) ∧
      Nonempty (ChainHomotopy f g)

/-- Main theorem answering MathOverflow 266447:
    1. Every Azumaya `R`-algebra is finitely generated projective and separable over `R`.
    2. For any finitely generated projective, separable `R`-algebra `A`, restriction of
       scalars `π_* : Mod(A) → Mod(R)` preserves and reflects finitely generated projective
       (dualizable) modules.
    3. For any finitely generated projective, separable `R`-algebra `A`:
       (a) `π_*` preserves quasi-isomorphisms and bounded complexes of f.g. projective modules;
       (b) every `A`-complex `M` is a strict natural chain-level retract of `Hom_R(A, π_* M)`;
       (c) `Hom_R(A, -)` preserves quasi-isomorphisms, chain homotopies, and bounded complexes
           of f.g. projective modules;
       (d) in particular, any bounded `A`-complex whose terms are f.g. projective over `R` is
           bounded f.g. projective over `A`, and if `π_* M` is quasi-isomorphic to a bounded
           f.g. projective `R`-complex `Q`, then `M` is a strict chain retract of a complex
           quasi-isomorphic to the bounded f.g. projective `A`-complex `Hom_R(A, Q)`.
    4. For any finitely generated projective, separable `R`-algebra `A` and any `A`-complex `M`,
       `M` is compact in `K(Mod(A))` if and only if `π_* M` is compact in `K(Mod(R))`. -/
theorem main :
    (∀ (R : CommRingData) (A : RAlgebra R),
      IsAzumaya A → IsFGProjective (restrictMod A (regMod A.ring)) ∧ IsSeparable A) ∧
    (∀ (R : CommRingData) (A : RAlgebra R),
      IsFGProjective (restrictMod A (regMod A.ring)) → IsSeparable A →
      ∀ (M : ModData A.ring),
        IsFGProjective M ↔ IsFGProjective (restrictMod A M)) ∧
    (∀ (R : CommRingData) (A : RAlgebra R),
      IsFGProjective (restrictMod A (regMod A.ring)) → IsSeparable A →
      (∀ (M N : ChainComplex A.ring) (f : ChainMap M N),
        IsQuasiIso f ↔ IsQuasiIso (restrictChainMap A f)) ∧
      (∀ (P : ChainComplex A.ring),
        IsBoundedFGProj P ↔ IsBoundedFGProj (restrictComplex A P)) ∧
      (∀ (M : ChainComplex A.ring),
        ∃ (η : ChainMap M (homComplex A (restrictComplex A M)))
          (ρ : ChainMap (homComplex A (restrictComplex A M)) M),
          ∀ (n : Int) (x : (M.obj n).Carrier), (ρ.f n).fn ((η.f n).fn x) = x) ∧
      (∀ (Q N : ChainComplex R.toRingData) (g : ChainMap Q N),
        IsQuasiIso g → IsQuasiIso (homChainMap A g)) ∧
      (∀ (Q : ChainComplex R.toRingData),
        IsBoundedFGProj Q → IsBoundedFGProj (homComplex A Q))) ∧
    (∀ (R : CommRingData) (A : RAlgebra R),
      IsFGProjective (restrictMod A (regMod A.ring)) → IsSeparable A →
      ∀ (M : ChainComplex A.ring),
        IsCompactInK M ↔ IsCompactInK (restrictComplex A M)) := by
  sorry

end OMA.S_mo_266447
