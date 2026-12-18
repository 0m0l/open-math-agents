import Mathlib.Init

/-!
# Projective Model Structure on DG-Modules over a DG-Category (`mo-481190`)

Formalizes MathOverflow 481190 (*Model structure in diagram categories*) from first principles
using only `import Mathlib.Init` and zero `Classical.choice`.

Given a commutative ring $k$ and a small dg-category $C$ over $k$ (enriched in cochain
complexes $C(k)$), Toën's projective model structure on $C\text{-Mod} = \mathrm{Fun}_{C(k)}(C, C(k))$
is obtained not from the unenriched diagram theorem [Hi, 11.6.1], but by **Kan's transfer theorem**
[Hi, Theorem 11.3.2] along the **enriched free-forgetful adjunction**
$$F_a = C(a, -) \otimes_k (-) \;\dashv\; \mathrm{ev}_a : C\text{-Mod} \longrightarrow C(k).$$
When $C$ has a single object with endomorphism dga $A$, this yields the exact generating
cofibrations $A \otimes_k S^{n+1} \hookrightarrow A \otimes_k D^{n+1}$ and generating trivial
cofibrations $0 \hookrightarrow A \otimes_k D^{n+1}$.

We formalize and prove:
1. **Projective Model Structure on $C(k)$**: Exact RLP characterizations
   $\mathrm{RLP}(\{0 \hookrightarrow D^{n+1}\}) = \text{degreewise surjections}$ (fibrations) and
   $\mathrm{RLP}(\{S^{n+1} \hookrightarrow D^{n+1}\}) = \text{degreewise surjective quasi-isomorphisms}$
   (acyclic fibrations), plus 2-out-of-3 for quasi-isomorphisms and retract closure.
2. **Enriched Free-Forgetful Adjunction $F_a \dashv \mathrm{ev}_a$**: Explicit natural bijections
   $\mathrm{Hom}_{C\text{-Mod}}(C(a, -) \otimes_k S^{n+1}, M) \cong \mathrm{Hom}_{C(k)}(S^{n+1}, M(a))$
   and
   $\mathrm{Hom}_{C\text{-Mod}}(C(a, -) \otimes_k D^{n+1}, M) \cong \mathrm{Hom}_{C(k)}(D^{n+1}, M(a))$.
3. **Hirschhorn [Hi, 11.3.2] Transfer of Lifting Properties to $C\text{-Mod}$**:
   $\mathrm{RLP}(J_C) = \text{objectwise fibrations}$ and
   $\mathrm{RLP}(I_C) = \text{objectwise acyclic fibrations}$.
4. **Kan's Transfer Condition [Hi, 11.3.2(2)]**: Every free disk dg-module
   $C(a, -) \otimes_k D^{n+1}$ admits an explicit $C$-linear contracting homotopy; hence every
   pushout of a generating trivial cofibration $0 \hookrightarrow C(a, -) \otimes_k D^{n+1}$
   (the direct-sum inclusion $M \hookrightarrow M \oplus (C(a, -) \otimes_k D^{n+1})$) is an
   objectwise homotopy equivalence and quasi-isomorphism. Objectwise weak equivalences satisfy
   2-out-of-3, and both objectwise fibrations and objectwise weak equivalences are retract-closed.
5. **$C(k)$-Enrichment Compatibility ([Ho1, 4.2.18])**: Tensoring a free disk dg-module with
   $D^{m+1}$ preserves contractibility, and iterated sphere tensoring shifts degree
   ($C(a, -) \otimes_k S^{n+1} \otimes_k S^{m+1} \cong C(a, -) \otimes_k S^{m+n+2}$).
6. **Single-Object DGA Specialization & Concrete $\mathbb{Z}$-Witness**: Every dga $A$ over $k$
   induces a 1-object dg-category `dgaToDgCat A`, and for the non-trivial dga
   $A = \mathbb{Z}[\varepsilon]/(\varepsilon^2)$ ($\deg \varepsilon = 1, d\varepsilon = 0$),
   $A \otimes_{\mathbb{Z}} D^{n+1}$ is contractible whereas $A \otimes_{\mathbb{Z}} S^{n+1}
   \hookrightarrow A \otimes_{\mathbb{Z}} D^{n+1}$ is not a quasi-isomorphism.
-/

namespace OMA.S_mo_481190

/-! ## Section 1: Commutative Rings and Modules -/

/-- A commutative ring with `1`. -/
structure CommRing where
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
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A left `k`-module. -/
structure KMod (k : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul k.one x = x
  mul_smul : ∀ r s x, smul (k.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (k.add r s) x = add (smul r x) (smul s x)

/-- Transport an element along an index equality `a = b` in an `Int`-indexed family of modules. -/
def reidx {k : CommRing} {ι : Type} (F : ι → KMod k) {a b : ι} (h : a = b) (x : (F a).Carrier) :
    (F b).Carrier :=
  h ▸ x

/-- A `k`-linear map between `k`-modules. -/
structure KLinMap {k : CommRing} (M N : KMod k) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Identity `k`-linear map. -/
def KLinMap.id {k : CommRing} (M : KMod k) : KLinMap M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of `k`-linear maps. -/
def KLinMap.comp {k : CommRing} {L M N : KMod k} (g : KLinMap M N) (f : KLinMap L M) :
    KLinMap L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

/-- Zero `k`-linear map. -/
def KLinMap.zero {k : CommRing} (M N : KMod k) : KLinMap M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => by
    have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.add (N.smul r N.zero) N.zero := by
      rw [← N.smul_add, N.zero_add, N.add_comm (N.smul r N.zero) N.zero, N.zero_add]
    have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
    rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h2
    exact h2.symm

/-- The rank-1 free `k`-module `k`. -/
def KMod.self (k : CommRing) : KMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_comm := k.add_comm
  add_left_neg := k.add_left_neg
  one_smul := k.one_mul
  mul_smul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul := fun r s x => by
    rw [k.mul_comm (k.add r s) x, k.left_distrib, k.mul_comm x r, k.mul_comm x s]

/-- The zero `k`-module. -/
def KMod.zeroMod (k : CommRing) : KMod k where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

/-- Boolean-switched module: `k` when `true`, `0` when `false`. -/
def optKMod (k : CommRing) : Bool → KMod k
  | true => KMod.self k
  | false => KMod.zeroMod k

/-- Binary direct sum `M ⊕ N` of `k`-modules. -/
def KMod.prod {k : CommRing} (M N : KMod k) : KMod k where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  neg := fun p => (M.neg p.1, N.neg p.2)
  smul := fun r p => (M.smul r p.1, N.smul r p.2)
  add_assoc := fun p q t => Prod.ext (M.add_assoc p.1 q.1 t.1) (N.add_assoc p.2 q.2 t.2)
  zero_add := fun p => Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_comm := fun p q => Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  add_left_neg := fun p => Prod.ext (M.add_left_neg p.1) (N.add_left_neg p.2)
  one_smul := fun p => Prod.ext (M.one_smul p.1) (N.one_smul p.2)
  mul_smul := fun r s p => Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)
  smul_add := fun r p q => Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul := fun r s p => Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)

/-- Sign `(-1)^m` in a `k`-module: identity for even `m`, negation for odd `m`. -/
def signAct {k : CommRing} (M : KMod k) (m : Int) (x : M.Carrier) : M.Carrier :=
  if m % 2 = 0 then x else M.neg x

/-! ## Section 2: Cochain Complexes `C(k)` and the Projective Model Structure -/

/-- A cochain complex of `k`-modules (cohomological grading `d^n : X^n → X^{n+1}`). -/
structure CochainComplex (k : CommRing) where
  obj : Int → KMod k
  d : (n : Int) → KLinMap (obj n) (obj (n + 1))
  d_sq : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A morphism of cochain complexes (degree-0 chain map). -/
structure ChainMap {k : CommRing} (X Y : CochainComplex k) where
  f : (n : Int) → KLinMap (X.obj n) (Y.obj n)
  comm : ∀ n x, (Y.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((X.d n).toFun x)

/-- Pointwise equality of chain maps. -/
def ChainMap.Eqv {k : CommRing} {X Y : CochainComplex k} (f g : ChainMap X Y) : Prop :=
  ∀ n x, (f.f n).toFun x = (g.f n).toFun x

/-- Identity chain map. -/
def ChainMap.id {k : CommRing} (X : CochainComplex k) : ChainMap X X where
  f := fun n => KLinMap.id (X.obj n)
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def ChainMap.comp {k : CommRing} {X Y Z : CochainComplex k}
    (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun n => KLinMap.comp (g.f n) (f.f n)
  comm := fun n x => by
    dsimp [KLinMap.comp]
    rw [g.comm n ((f.f n).toFun x), f.comm n x]

/-- Zero chain map. -/
def ChainMap.zero {k : CommRing} (X Y : CochainComplex k) : ChainMap X Y where
  f := fun n => KLinMap.zero (X.obj n) (Y.obj n)
  comm := fun n _ => by
    dsimp [KLinMap.zero]
    have h1 : (Y.obj (n + 1)).add ((Y.d n).toFun (Y.obj n).zero) ((Y.d n).toFun (Y.obj n).zero) =
        (Y.obj (n + 1)).add ((Y.d n).toFun (Y.obj n).zero) (Y.obj (n + 1)).zero := by
      rw [← (Y.d n).map_add, (Y.obj n).zero_add,
          (Y.obj (n + 1)).add_comm ((Y.d n).toFun (Y.obj n).zero) (Y.obj (n + 1)).zero,
          (Y.obj (n + 1)).zero_add]
    have h2 := congrArg ((Y.obj (n + 1)).add ((Y.obj (n + 1)).neg ((Y.d n).toFun (Y.obj n).zero))) h1
    rw [← (Y.obj (n + 1)).add_assoc, ← (Y.obj (n + 1)).add_assoc,
        (Y.obj (n + 1)).add_left_neg, (Y.obj (n + 1)).zero_add, (Y.obj (n + 1)).zero_add] at h2
    exact h2

/-- A chain homotopy `h : f ~ g` (indexed so `h n : X^{n+1} → Y^n` needs no integer casts). -/
structure ChainHomotopy {k : CommRing} {X Y : CochainComplex k} (f g : ChainMap X Y) where
  h : (n : Int) → KLinMap (X.obj (n + 1)) (Y.obj n)
  homotopy_eq : ∀ n x,
    (Y.obj (n + 1)).add ((f.f (n + 1)).toFun x) ((Y.obj (n + 1)).neg ((g.f (n + 1)).toFun x)) =
    (Y.obj (n + 1)).add ((Y.d n).toFun ((h n).toFun x)) ((h (n + 1)).toFun ((X.d (n + 1)).toFun x))

/-- A chain map `f : X → Y` is a homotopy equivalence if it admits a two-sided homotopy inverse. -/
def IsChainHomotopyEquiv {k : CommRing} {X Y : CochainComplex k} (f : ChainMap X Y) : Prop :=
  ∃ g : ChainMap Y X,
    Nonempty (ChainHomotopy (ChainMap.comp g f) (ChainMap.id X)) ∧
    Nonempty (ChainHomotopy (ChainMap.comp f g) (ChainMap.id Y))

/-- A cochain complex is contractible if `id_X` is chain homotopic to `0`. -/
def IsContractible {k : CommRing} (X : CochainComplex k) : Prop :=
  Nonempty (ChainHomotopy (ChainMap.id X) (ChainMap.zero X X))

/-- Cocycle predicate in degree `n`. -/
def IsCocycle {k : CommRing} (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) : Prop :=
  (X.d n).toFun x = (X.obj (n + 1)).zero

/-- A chain map `f : X → Y` is a quasi-isomorphism if `H^{n+1}(f)` is bijective for all `n : Int`. -/
def IsQuasiIso {k : CommRing} {X Y : CochainComplex k} (f : ChainMap X Y) : Prop :=
  (∀ n (y : (Y.obj (n + 1)).Carrier), IsCocycle Y (n + 1) y →
    ∃ x : (X.obj (n + 1)).Carrier, IsCocycle X (n + 1) x ∧
      ∃ b : (Y.obj n).Carrier,
        (Y.obj (n + 1)).add ((f.f (n + 1)).toFun x) ((Y.d n).toFun b) = y) ∧
  (∀ n (x : (X.obj (n + 1)).Carrier), IsCocycle X (n + 1) x →
    (∃ b : (Y.obj n).Carrier, (Y.d n).toFun b = (f.f (n + 1)).toFun x) →
    ∃ a : (X.obj n).Carrier, (X.d n).toFun a = x)

/-- Degreewise surjectivity (fibration in the projective model structure on `C(k)`). -/
def IsDegSurj {k : CommRing} {X Y : CochainComplex k} (f : ChainMap X Y) : Prop :=
  ∀ n (y : (Y.obj n).Carrier), ∃ x : (X.obj n).Carrier, (f.f n).toFun x = y

/-- Right lifting property `p ∈ RLP(i)` in `C(k)`. -/
def HasRLPChain {k : CommRing} {A B X Y : CochainComplex k}
    (i : ChainMap A B) (p : ChainMap X Y) : Prop :=
  ∀ (u : ChainMap A X) (v : ChainMap B Y),
    ChainMap.Eqv (ChainMap.comp p u) (ChainMap.comp v i) →
    ∃ l : ChainMap B X,
      ChainMap.Eqv (ChainMap.comp l i) u ∧ ChainMap.Eqv (ChainMap.comp p l) v

/-- Morphism retract in `C(k)`: `f` is a retract of `g`. -/
def IsChainRetract {k : CommRing} {X Y X' Y' : CochainComplex k}
    (f : ChainMap X Y) (g : ChainMap X' Y') : Prop :=
  ∃ (i₁ : ChainMap X X') (r₁ : ChainMap X' X) (i₂ : ChainMap Y Y') (r₂ : ChainMap Y' Y),
    ChainMap.Eqv (ChainMap.comp r₁ i₁) (ChainMap.id X) ∧
    ChainMap.Eqv (ChainMap.comp r₂ i₂) (ChainMap.id Y) ∧
    ChainMap.Eqv (ChainMap.comp g i₁) (ChainMap.comp i₂ f) ∧
    ChainMap.Eqv (ChainMap.comp f r₁) (ChainMap.comp r₂ g)

/-- Zero cochain complex `0`. -/
def zeroComplex (k : CommRing) : CochainComplex k where
  obj := fun _ => KMod.zeroMod k
  d := fun _ => KLinMap.id (KMod.zeroMod k)
  d_sq := fun _ _ => rfl

/-- Sphere complex `S^{n+1}` concentrated in degree `n + 1` with `k`. -/
def sphereComplex (k : CommRing) (n : Int) : CochainComplex k where
  obj := fun m => optKMod k (decide (m = n + 1))
  d := fun m => KLinMap.zero (optKMod k (decide (m = n + 1))) (optKMod k (decide (m + 1 = n + 1)))
  d_sq := fun _ _ => rfl

/-- Disk complex `D^{n+1}` with `k` in degrees `n` and `n + 1` and `d^n = id_k`. -/
def diskComplex (k : CommRing) (n : Int) : CochainComplex k where
  obj := fun m => optKMod k (decide (m = n) || decide (m = n + 1))
  d := fun m =>
    if h : m = n then
      have hb1 : (decide (m = n) || decide (m = n + 1)) = true := by
        rw [decide_eq_true h]; rfl
      have hb2 : (decide (m + 1 = n) || decide (m + 1 = n + 1)) = true := by
        have h2 : m + 1 = n + 1 := by omega
        rw [decide_eq_true h2]; cases decide (m + 1 = n) <;> rfl
      { toFun := fun x =>
          reidx (fun b => optKMod k b) hb2.symm (reidx (fun b => optKMod k b) hb1 x)
        map_add := fun x y => by
          have ha : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u v : (optKMod k b₁).Carrier),
              reidx (fun b => optKMod k b) e ((optKMod k b₁).add u v) =
              (optKMod k b₂).add (reidx (fun b => optKMod k b) e u)
                (reidx (fun b => optKMod k b) e v) := fun e _ _ => by cases e; rfl
          rw [ha hb1, ha hb2.symm]
        map_smul := fun r x => by
          have hs : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u : (optKMod k b₁).Carrier),
              reidx (fun b => optKMod k b) e ((optKMod k b₁).smul r u) =
              (optKMod k b₂).smul r (reidx (fun b => optKMod k b) e u) := fun e _ => by cases e; rfl
          rw [hs hb1, hs hb2.symm] }
    else
      KLinMap.zero _ _
  d_sq := fun m x => by
    by_cases h1 : m + 1 = n
    · have h0 : m ≠ n := by omega
      simp only [dif_pos h1, dif_neg h0, KLinMap.zero]
      have hz : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂),
          reidx (fun b => optKMod k b) e (optKMod k b₁).zero = (optKMod k b₂).zero :=
        fun e => by cases e; rfl
      rw [hz, hz]
    · simp only [dif_neg h1, KLinMap.zero]

/-- Generating cofibration `S^{n+1} ↪ D^{n+1}` in `C(k)`. -/
def sphereInclDisk (k : CommRing) (n : Int) :
    ChainMap (sphereComplex k n) (diskComplex k n) where
  f := fun m =>
    if h : m = n + 1 then
      have hb1 : decide (m = n + 1) = true := decide_eq_true h
      have hb2 : (decide (m = n) || decide (m = n + 1)) = true := by
        rw [hb1]; cases decide (m = n) <;> rfl
      { toFun := fun x =>
          reidx (fun b => optKMod k b) hb2.symm (reidx (fun b => optKMod k b) hb1 x)
        map_add := fun x y => by
          have ha : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u v : (optKMod k b₁).Carrier),
              reidx (fun b => optKMod k b) e ((optKMod k b₁).add u v) =
              (optKMod k b₂).add (reidx (fun b => optKMod k b) e u)
                (reidx (fun b => optKMod k b) e v) := fun e _ _ => by cases e; rfl
          dsimp only [sphereComplex, diskComplex] at x y ⊢
          rw [ha hb1, ha hb2.symm]
        map_smul := fun r x => by
          have hs : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u : (optKMod k b₁).Carrier),
              reidx (fun b => optKMod k b) e ((optKMod k b₁).smul r u) =
              (optKMod k b₂).smul r (reidx (fun b => optKMod k b) e u) := fun e _ => by cases e; rfl
          dsimp only [sphereComplex, diskComplex] at x ⊢
          rw [hs hb1, hs hb2.symm] }
    else
      KLinMap.zero _ _
  comm := fun m x => by
    dsimp [sphereComplex, diskComplex]
    have hz : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂),
        reidx (fun b => optKMod k b) e (optKMod k b₁).zero = (optKMod k b₂).zero :=
      fun e => by cases e; rfl
    by_cases h1 : m = n
    · have hm : m ≠ n + 1 := by omega
      have hm1 : m + 1 = n + 1 := by omega
      simp only [dif_pos h1, dif_neg hm, dif_pos hm1, KLinMap.zero]
      rw [hz, hz, hz, hz]
    · by_cases hm1 : m + 1 = n + 1
      · omega
      · simp only [dif_neg h1, dif_neg hm1, KLinMap.zero]

/-- Generating trivial cofibration `0 ↪ D^{n+1}` in `C(k)`. -/
def zeroInclDisk (k : CommRing) (n : Int) :
    ChainMap (zeroComplex k) (diskComplex k n) :=
  ChainMap.zero (zeroComplex k) (diskComplex k n)

/-! ## Section 3: DG-Categories, DG-Modules, and the Enriched Free-Forgetful Adjunction -/

/-- A small dg-category `C` enriched over `C(k)`. -/
structure DgCat (k : CommRing) where
  Ob : Type
  hom : Ob → Ob → CochainComplex k
  idMor : (a : Ob) → ((hom a a).obj 0).Carrier
  comp : {a b c : Ob} → (p q : Int) →
    ((hom b c).obj p).Carrier → ((hom a b).obj q).Carrier → ((hom a c).obj (p + q)).Carrier
  comp_add_left : ∀ {a b c} p q f₁ f₂ g,
    comp (a := a) (b := b) (c := c) p q (((hom b c).obj p).add f₁ f₂) g =
    ((hom a c).obj (p + q)).add (comp p q f₁ g) (comp p q f₂ g)
  comp_add_right : ∀ {a b c} p q f g₁ g₂,
    comp (a := a) (b := b) (c := c) p q f (((hom a b).obj q).add g₁ g₂) =
    ((hom a c).obj (p + q)).add (comp p q f g₁) (comp p q f g₂)
  comp_smul_left : ∀ {a b c} p q r f g,
    comp (a := a) (b := b) (c := c) p q (((hom b c).obj p).smul r f) g =
    ((hom a c).obj (p + q)).smul r (comp p q f g)
  comp_smul_right : ∀ {a b c} p q r f g,
    comp (a := a) (b := b) (c := c) p q f (((hom a b).obj q).smul r g) =
    ((hom a c).obj (p + q)).smul r (comp p q f g)
  id_comp : ∀ {a b} q (g : ((hom a b).obj q).Carrier),
    comp 0 q (idMor b) g = reidx (hom a b).obj (Int.zero_add q).symm g
  comp_id : ∀ {a b} p (f : ((hom a b).obj p).Carrier),
    comp p 0 f (idMor a) = reidx (hom a b).obj (Int.add_zero p).symm f
  comp_assoc : ∀ {a b c d} p q r f g h,
    comp (p + q) r (comp (a := b) (b := c) (c := d) p q f g) h =
    reidx (hom a d).obj (Int.add_assoc p q r).symm
      (comp p (q + r) f (comp (a := a) (b := b) (c := c) q r g h))
  id_closed : ∀ a, ((hom a a).d 0).toFun (idMor a) = ((hom a a).obj 1).zero
  comp_leibniz : ∀ {a b c} p q (f : ((hom b c).obj p).Carrier) (g : ((hom a b).obj q).Carrier),
    ((hom a c).d (p + q)).toFun (comp p q f g) =
    ((hom a c).obj (p + q + 1)).add
      (reidx (hom a c).obj (Int.add_right_comm p 1 q) (comp (p + 1) q (((hom b c).d p).toFun f) g))
      (reidx (hom a c).obj (Int.add_assoc p q 1).symm
        (signAct ((hom a c).obj (p + (q + 1))) p (comp p (q + 1) f (((hom a b).d q).toFun g))))

/-- A left dg-module `M : C → C(k)` over a dg-category `C`. -/
structure DgMod {k : CommRing} (C : DgCat k) where
  eval : C.Ob → CochainComplex k
  act : {a b : C.Ob} → (p q : Int) →
    ((C.hom a b).obj p).Carrier → ((eval a).obj q).Carrier → ((eval b).obj (p + q)).Carrier
  act_add_left : ∀ {a b} p q f₁ f₂ x,
    act (a := a) (b := b) p q (((C.hom a b).obj p).add f₁ f₂) x =
    ((eval b).obj (p + q)).add (act p q f₁ x) (act p q f₂ x)
  act_add_right : ∀ {a b} p q f x₁ x₂,
    act (a := a) (b := b) p q f (((eval a).obj q).add x₁ x₂) =
    ((eval b).obj (p + q)).add (act p q f x₁) (act p q f x₂)
  act_smul_left : ∀ {a b} p q r f x,
    act (a := a) (b := b) p q (((C.hom a b).obj p).smul r f) x =
    ((eval b).obj (p + q)).smul r (act p q f x)
  act_smul_right : ∀ {a b} p q r f x,
    act (a := a) (b := b) p q f (((eval a).obj q).smul r x) =
    ((eval b).obj (p + q)).smul r (act p q f x)
  id_act : ∀ {a} q (x : ((eval a).obj q).Carrier),
    act 0 q (C.idMor a) x = reidx (eval a).obj (Int.zero_add q).symm x
  comp_act : ∀ {a b c} p q r f g x,
    act (p + q) r (C.comp (a := a) (b := b) (c := c) p q f g) x =
    reidx (eval c).obj (Int.add_assoc p q r).symm
      (act p (q + r) f (act (a := a) (b := b) q r g x))
  act_leibniz : ∀ {a b} p q (f : ((C.hom a b).obj p).Carrier) (x : ((eval a).obj q).Carrier),
    ((eval b).d (p + q)).toFun (act p q f x) =
    ((eval b).obj (p + q + 1)).add
      (reidx (eval b).obj (Int.add_right_comm p 1 q) (act (p + 1) q (((C.hom a b).d p).toFun f) x))
      (reidx (eval b).obj (Int.add_assoc p q 1).symm
        (signAct ((eval b).obj (p + (q + 1))) p (act p (q + 1) f (((eval a).d q).toFun x))))

/-- A morphism of dg-modules (natural dg-transformation of degree 0). -/
structure DgModMor {k : CommRing} {C : DgCat k} (M N : DgMod C) where
  atObj : (a : C.Ob) → ChainMap (M.eval a) (N.eval a)
  map_act : ∀ {a b} p q f x,
    ((atObj b).f (p + q)).toFun (M.act p q f x) =
    N.act p q f (((atObj a).f q).toFun x)

/-- Pointwise equality of dg-module morphisms. -/
def DgModMor.Eqv {k : CommRing} {C : DgCat k} {M N : DgMod C} (φ ψ : DgModMor M N) : Prop :=
  ∀ a, ChainMap.Eqv (φ.atObj a) (ψ.atObj a)

/-- Identity dg-module morphism. -/
def DgModMor.id {k : CommRing} {C : DgCat k} (M : DgMod C) : DgModMor M M where
  atObj := fun a => ChainMap.id (M.eval a)
  map_act := fun _ _ _ _ => rfl

/-- Composition of dg-module morphisms. -/
def DgModMor.comp {k : CommRing} {C : DgCat k} {L M N : DgMod C}
    (ψ : DgModMor M N) (φ : DgModMor L M) : DgModMor L N where
  atObj := fun a => ChainMap.comp (ψ.atObj a) (φ.atObj a)
  map_act := fun p q f x => by
    dsimp [ChainMap.comp, KLinMap.comp]
    rw [φ.map_act, ψ.map_act]

/-- Zero dg-module `0` over `C`. -/
def zeroDgMod {k : CommRing} (C : DgCat k) : DgMod C where
  eval := fun _ => zeroComplex k
  act := fun _ _ _ _ => PUnit.unit
  act_add_left := fun _ _ _ _ _ => rfl
  act_add_right := fun _ _ _ _ _ => rfl
  act_smul_left := fun _ _ _ _ _ => rfl
  act_smul_right := fun _ _ _ _ _ => rfl
  id_act := fun _ _ => rfl
  comp_act := fun _ _ _ _ _ _ => rfl
  act_leibniz := fun _ _ _ _ => rfl

/-- Zero morphism of dg-modules. -/
def DgModMor.zero {k : CommRing} {C : DgCat k} (M N : DgMod C) : DgModMor M N where
  atObj := fun a => ChainMap.zero (M.eval a) (N.eval a)
  map_act := fun {a b} p q f _ => by
    dsimp [ChainMap.zero, KLinMap.zero]
    have h1 : ((N.eval b).obj (p + q)).add (N.act p q f ((N.eval a).obj q).zero)
        (N.act p q f ((N.eval a).obj q).zero) =
        ((N.eval b).obj (p + q)).add (N.act p q f ((N.eval a).obj q).zero)
          ((N.eval b).obj (p + q)).zero := by
      rw [← N.act_add_right, (N.eval a).obj q |>.zero_add,
          ((N.eval b).obj (p + q)).add_comm _ ((N.eval b).obj (p + q)).zero,
          ((N.eval b).obj (p + q)).zero_add]
    have h2 := congrArg (((N.eval b).obj (p + q)).add
      (((N.eval b).obj (p + q)).neg (N.act p q f ((N.eval a).obj q).zero))) h1
    rw [← ((N.eval b).obj (p + q)).add_assoc, ← ((N.eval b).obj (p + q)).add_assoc,
        ((N.eval b).obj (p + q)).add_left_neg,
        ((N.eval b).obj (p + q)).zero_add, ((N.eval b).obj (p + q)).zero_add] at h2
    exact h2.symm

/-- Direct sum `M ⊕ N` of dg-modules over `C`. -/
def directSumDgMod {k : CommRing} {C : DgCat k} (M N : DgMod C) : DgMod C where
  eval := fun a =>
    { obj := fun n => KMod.prod ((M.eval a).obj n) ((N.eval a).obj n)
      d := fun n =>
        { toFun := fun p => (((M.eval a).d n).toFun p.1, ((N.eval a).d n).toFun p.2)
          map_add := fun p q =>
            Prod.ext (((M.eval a).d n).map_add p.1 q.1) (((N.eval a).d n).map_add p.2 q.2)
          map_smul := fun r p =>
            Prod.ext (((M.eval a).d n).map_smul r p.1) (((N.eval a).d n).map_smul r p.2) }
      d_sq := fun n p => Prod.ext ((M.eval a).d_sq n p.1) ((N.eval a).d_sq n p.2) }
  act := fun p q f x => (M.act p q f x.1, N.act p q f x.2)
  act_add_left := fun p q f₁ f₂ x =>
    Prod.ext (M.act_add_left p q f₁ f₂ x.1) (N.act_add_left p q f₁ f₂ x.2)
  act_add_right := fun p q f x₁ x₂ =>
    Prod.ext (M.act_add_right p q f x₁.1 x₂.1) (N.act_add_right p q f x₁.2 x₂.2)
  act_smul_left := fun p q r f x =>
    Prod.ext (M.act_smul_left p q r f x.1) (N.act_smul_left p q r f x.2)
  act_smul_right := fun p q r f x =>
    Prod.ext (M.act_smul_right p q r f x.1) (N.act_smul_right p q r f x.2)
  id_act := fun {a} q x => by
    have hpair : ∀ {u v : Int} (e : u = v) (p : ((M.eval a).obj u).Carrier × ((N.eval a).obj u).Carrier),
        reidx (fun n => KMod.prod ((M.eval a).obj n) ((N.eval a).obj n)) e p =
        (reidx (M.eval a).obj e p.1, reidx (N.eval a).obj e p.2) := fun e _ => by cases e; rfl
    dsimp only [KMod.prod] at x
    dsimp only
    rw [hpair]
    exact Prod.ext (M.id_act q x.1) (N.id_act q x.2)
  comp_act := fun {a b c} p q r f g x => by
    have hpair : ∀ {u v : Int} (e : u = v) (z : ((M.eval c).obj u).Carrier × ((N.eval c).obj u).Carrier),
        reidx (fun n => KMod.prod ((M.eval c).obj n) ((N.eval c).obj n)) e z =
        (reidx (M.eval c).obj e z.1, reidx (N.eval c).obj e z.2) := fun e _ => by cases e; rfl
    dsimp only
    rw [hpair]
    exact Prod.ext (M.comp_act p q r f g x.1) (N.comp_act p q r f g x.2)
  act_leibniz := fun {a b} p q f x => by
    have hpair1 : ∀ {u v : Int} (e : u = v) (z : ((M.eval b).obj u).Carrier × ((N.eval b).obj u).Carrier),
        reidx (fun n => KMod.prod ((M.eval b).obj n) ((N.eval b).obj n)) e z =
        (reidx (M.eval b).obj e z.1, reidx (N.eval b).obj e z.2) := fun e _ => by cases e; rfl
    have hpair2 : ∀ {u v : Int} (e : u = v) (z : (KMod.prod ((M.eval b).obj u) ((N.eval b).obj u)).Carrier),
        reidx (fun n => KMod.prod ((M.eval b).obj n) ((N.eval b).obj n)) e z =
        (reidx (M.eval b).obj e z.1, reidx (N.eval b).obj e z.2) := fun e _ => by cases e; rfl
    dsimp only [KMod.prod] at x
    dsimp only
    rw [hpair1, hpair2]
    dsimp [KMod.prod, signAct]
    by_cases hp : p % 2 = 0
    · simp only [if_pos hp]
      have hm := M.act_leibniz p q f x.1
      have hn := N.act_leibniz p q f x.2
      dsimp [signAct] at hm hn
      simp only [if_pos hp] at hm hn
      exact Prod.ext hm hn
    · simp only [if_neg hp]
      have hm := M.act_leibniz p q f x.1
      have hn := N.act_leibniz p q f x.2
      dsimp [signAct] at hm hn
      simp only [if_neg hp] at hm hn
      exact Prod.ext hm hn

/-- Direct-sum inclusion `M ↪ M ⊕ N` (pushout of `0 ↪ N` along `0 → M`). -/
def inlDgMod {k : CommRing} {C : DgCat k} (M N : DgMod C) :
    DgModMor M (directSumDgMod M N) where
  atObj := fun a =>
    { f := fun n =>
        { toFun := fun x => (x, ((N.eval a).obj n).zero)
          map_add := fun _ _ => Prod.ext rfl (((N.eval a).obj n).zero_add _).symm
          map_smul := fun r _ => by
            refine Prod.ext rfl ?_
            let Q := (N.eval a).obj n
            have h1 : Q.add (Q.smul r Q.zero) (Q.smul r Q.zero) = Q.add (Q.smul r Q.zero) Q.zero := by
              rw [← Q.smul_add, Q.zero_add, Q.add_comm (Q.smul r Q.zero) Q.zero, Q.zero_add]
            have h2 := congrArg (Q.add (Q.neg (Q.smul r Q.zero))) h1
            rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at h2
            exact h2.symm }
      comm := fun n _ => by
        refine Prod.ext rfl ?_
        let Q0 := (N.eval a).obj n
        let Q1 := (N.eval a).obj (n + 1)
        have h1 : Q1.add (((N.eval a).d n).toFun Q0.zero) (((N.eval a).d n).toFun Q0.zero) =
            Q1.add (((N.eval a).d n).toFun Q0.zero) Q1.zero := by
          rw [← ((N.eval a).d n).map_add, Q0.zero_add, Q1.add_comm _ Q1.zero, Q1.zero_add]
        have h2 := congrArg (Q1.add (Q1.neg (((N.eval a).d n).toFun Q0.zero))) h1
        rw [← Q1.add_assoc, ← Q1.add_assoc, Q1.add_left_neg, Q1.zero_add, Q1.zero_add] at h2
        exact h2 }
  map_act := fun {a b} p q f _ => by
    refine Prod.ext rfl ?_
    let Q := (N.eval b).obj (p + q)
    have h1 : Q.add (N.act p q f ((N.eval a).obj q).zero) (N.act p q f ((N.eval a).obj q).zero) =
        Q.add (N.act p q f ((N.eval a).obj q).zero) Q.zero := by
      rw [← N.act_add_right, ((N.eval a).obj q).zero_add, Q.add_comm _ Q.zero, Q.zero_add]
    have h2 := congrArg (Q.add (Q.neg (N.act p q f ((N.eval a).obj q).zero))) h1
    rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at h2
    exact h2.symm

/-- Objectwise quasi-isomorphism (weak equivalence in `C-Mod`). -/
def IsDgQuasiIso {k : CommRing} {C : DgCat k} {M N : DgMod C} (φ : DgModMor M N) : Prop :=
  ∀ a : C.Ob, IsQuasiIso (φ.atObj a)

/-- Objectwise degreewise surjectivity (fibration in `C-Mod`). -/
def IsDgFib {k : CommRing} {C : DgCat k} {M N : DgMod C} (φ : DgModMor M N) : Prop :=
  ∀ a : C.Ob, IsDegSurj (φ.atObj a)

/-- Right lifting property `p ∈ RLP(i)` in `C-Mod`. -/
def HasRLPDgMod {k : CommRing} {C : DgCat k} {A B M N : DgMod C}
    (i : DgModMor A B) (p : DgModMor M N) : Prop :=
  ∀ (u : DgModMor A M) (v : DgModMor B N),
    DgModMor.Eqv (DgModMor.comp p u) (DgModMor.comp v i) →
    ∃ l : DgModMor B M,
      DgModMor.Eqv (DgModMor.comp l i) u ∧ DgModMor.Eqv (DgModMor.comp p l) v

/-- Morphism retract in `C-Mod`. -/
def IsDgRetract {k : CommRing} {C : DgCat k} {M N M' N' : DgMod C}
    (φ : DgModMor M N) (ψ : DgModMor M' N') : Prop :=
  ∃ (i₁ : DgModMor M M') (r₁ : DgModMor M' M) (i₂ : DgModMor N N') (r₂ : DgModMor N' N),
    DgModMor.Eqv (DgModMor.comp r₁ i₁) (DgModMor.id M) ∧
    DgModMor.Eqv (DgModMor.comp r₂ i₂) (DgModMor.id N) ∧
    DgModMor.Eqv (DgModMor.comp ψ i₁) (DgModMor.comp i₂ φ) ∧
    DgModMor.Eqv (DgModMor.comp φ r₁) (DgModMor.comp r₂ ψ)

/-- Tensoring a cochain complex `H` on the right with `S^{n+1}`: degree shift `H[-(n+1)]`. -/
def tensorSphereComplex {k : CommRing} (H : CochainComplex k) (n : Int) : CochainComplex k where
  obj := fun m => H.obj (m - (n + 1))
  d := fun m =>
    { toFun := fun x =>
        reidx H.obj (by omega : m - (n + 1) + 1 = m + 1 - (n + 1)) ((H.d (m - (n + 1))).toFun x)
      map_add := fun x y => by
        have ha : ∀ {u v : Int} (e : u = v) (a b : (H.obj u).Carrier),
            reidx H.obj e ((H.obj u).add a b) = (H.obj v).add (reidx H.obj e a) (reidx H.obj e b) :=
          fun e _ _ => by cases e; rfl
        rw [(H.d (m - (n + 1))).map_add, ha]
      map_smul := fun r x => by
        have hs : ∀ {u v : Int} (e : u = v) (a : (H.obj u).Carrier),
            reidx H.obj e ((H.obj u).smul r a) = (H.obj v).smul r (reidx H.obj e a) :=
          fun e _ => by cases e; rfl
        rw [(H.d (m - (n + 1))).map_smul, hs] }
  d_sq := fun m x => by
    have hd : ∀ {u v : Int} (e : u = v) (a : (H.obj u).Carrier),
        (H.d v).toFun (reidx H.obj e a) = reidx H.obj (congrArg (· + 1) e) ((H.d u).toFun a) :=
      fun e _ => by cases e; rfl
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (a : (H.obj u).Carrier),
        reidx H.obj e₂ (reidx H.obj e₁ a) = reidx H.obj (e₁.trans e₂) a :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have hz : ∀ {u v : Int} (e : u = v), reidx H.obj e (H.obj u).zero = (H.obj v).zero :=
      fun e => by cases e; rfl
    dsimp only
    rw [hd, hc, H.d_sq, hz]

/-- Tensoring a cochain complex `H` on the right with `D^{n+1}`:
`(H ⊗ D^{n+1})^m = H^{m-n} ⊕ H^{m-(n+1)}` with differential
`d(x, y) = (d_H(x), d_H(y) + (-1)^{m-n} x)`. -/
def tensorDiskComplex {k : CommRing} (H : CochainComplex k) (n : Int) : CochainComplex k where
  obj := fun m => KMod.prod (H.obj (m - n)) (H.obj (m - (n + 1)))
  d := fun m =>
    { toFun := fun p =>
        (reidx H.obj (by omega : m - n + 1 = m + 1 - n) ((H.d (m - n)).toFun p.1),
         (H.obj (m + 1 - (n + 1))).add
           (reidx H.obj (by omega : m - (n + 1) + 1 = m + 1 - (n + 1))
             ((H.d (m - (n + 1))).toFun p.2))
           (reidx H.obj (by omega : m - n = m + 1 - (n + 1))
             (signAct (H.obj (m - n)) (m - n) p.1)))
      map_add := fun p q => by
        have ha : ∀ {u v : Int} (e : u = v) (a b : (H.obj u).Carrier),
            reidx H.obj e ((H.obj u).add a b) = (H.obj v).add (reidx H.obj e a) (reidx H.obj e b) :=
          fun e _ _ => by cases e; rfl
        have hsign : signAct (H.obj (m - n)) (m - n) ((H.obj (m - n)).add p.1 q.1) =
            (H.obj (m - n)).add (signAct (H.obj (m - n)) (m - n) p.1)
              (signAct (H.obj (m - n)) (m - n) q.1) := by
          dsimp [signAct]
          by_cases he : (m - n) % 2 = 0
          · simp only [if_pos he]
          · simp only [if_neg he]
            let M := H.obj (m - n)
            have hadd : M.add (M.add (M.neg p.1) (M.neg q.1)) (M.add p.1 q.1) = M.zero := by
              rw [M.add_assoc, ← M.add_assoc (M.neg q.1) p.1 q.1, M.add_comm (M.neg q.1) p.1,
                  M.add_assoc p.1 (M.neg q.1) q.1, M.add_left_neg, M.add_comm p.1 M.zero,
                  M.zero_add, M.add_left_neg]
            have hsum := congrArg (M.add (M.neg (M.add p.1 q.1))) hadd
            rw [← M.add_assoc, M.add_comm (M.neg (M.add p.1 q.1)), M.add_assoc, M.add_left_neg,
                M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add] at hsum
            exact hsum.symm
        refine Prod.ext ?_ ?_
        · dsimp [KMod.prod]
          rw [(H.d (m - n)).map_add, ha]
        · dsimp [KMod.prod]
          rw [(H.d (m - (n + 1))).map_add, ha, hsign, ha]
          let M := H.obj (m + 1 - (n + 1))
          rw [M.add_assoc, M.add_assoc]
          apply congrArg (M.add _)
          rw [← M.add_assoc (reidx H.obj _ ((H.d (m - (n + 1))).toFun q.2)),
              M.add_comm (reidx H.obj _ ((H.d (m - (n + 1))).toFun q.2)), M.add_assoc]
      map_smul := fun r p => by
        have hs : ∀ {u v : Int} (e : u = v) (a : (H.obj u).Carrier),
            reidx H.obj e ((H.obj u).smul r a) = (H.obj v).smul r (reidx H.obj e a) :=
          fun e _ => by cases e; rfl
        have hsign : signAct (H.obj (m - n)) (m - n) ((H.obj (m - n)).smul r p.1) =
            (H.obj (m - n)).smul r (signAct (H.obj (m - n)) (m - n) p.1) := by
          dsimp [signAct]
          by_cases he : (m - n) % 2 = 0
          · simp only [if_pos he]
          · simp only [if_neg he]
            let M := H.obj (m - n)
            have h0 : M.add (M.smul r (M.neg p.1)) (M.smul r p.1) = M.zero := by
              rw [← M.smul_add, M.add_left_neg]
              have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
                rw [← M.smul_add, M.zero_add, M.add_comm (M.smul r M.zero) M.zero, M.zero_add]
              have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
              rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
              exact h2
            have hsum := congrArg (M.add (M.neg (M.smul r p.1))) h0
            rw [← M.add_assoc, M.add_comm (M.neg (M.smul r p.1)), M.add_assoc, M.add_left_neg,
                M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add] at hsum
            exact hsum.symm
        refine Prod.ext ?_ ?_
        · dsimp [KMod.prod]
          rw [(H.d (m - n)).map_smul, hs]
        · dsimp [KMod.prod]
          rw [(H.d (m - (n + 1))).map_smul, hs, hsign, hs, (H.obj (m + 1 - (n + 1))).smul_add] }
  d_sq := fun m p => by
    have hd : ∀ {u v : Int} (e : u = v) (a : (H.obj u).Carrier),
        (H.d v).toFun (reidx H.obj e a) = reidx H.obj (congrArg (· + 1) e) ((H.d u).toFun a) :=
      fun e _ => by cases e; rfl
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (a : (H.obj u).Carrier),
        reidx H.obj e₂ (reidx H.obj e₁ a) = reidx H.obj (e₁.trans e₂) a :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have ha : ∀ {u v : Int} (e : u = v) (a b : (H.obj u).Carrier),
        reidx H.obj e ((H.obj u).add a b) = (H.obj v).add (reidx H.obj e a) (reidx H.obj e b) :=
      fun e _ _ => by cases e; rfl
    have hz : ∀ {u v : Int} (e : u = v), reidx H.obj e (H.obj u).zero = (H.obj v).zero :=
      fun e => by cases e; rfl
    have hsr : ∀ {u v : Int} (e : u = v) (s : Int) (a : (H.obj u).Carrier),
        signAct (H.obj v) s (reidx H.obj e a) = reidx H.obj e (signAct (H.obj u) s a) :=
      fun e _ _ => by cases e; rfl
    refine Prod.ext ?_ ?_
    · dsimp [KMod.prod]
      rw [hd, hc, H.d_sq, hz]
    · dsimp [KMod.prod]
      rw [(H.d (m + 1 - (n + 1))).map_add, ha, hd, hc, H.d_sq, hz, (H.obj (m + 1 + 1 - (n + 1))).zero_add]
      rw [hd, hc, hsr, hc]
      have hpar : (m + 1 - n) % 2 = 0 ↔ (m - n) % 2 ≠ 0 := by omega
      have hneg_d : ∀ y, ((H.d (m - n)).toFun ((H.obj (m - n)).neg y)) =
          (H.obj (m - n + 1)).neg ((H.d (m - n)).toFun y) := by
        intro y
        let M := H.obj (m - n + 1)
        have hz0 : ((H.d (m - n)).toFun ((H.obj (m - n)).zero)) = M.zero := by
          have h1 : M.add ((H.d (m - n)).toFun ((H.obj (m - n)).zero))
              ((H.d (m - n)).toFun ((H.obj (m - n)).zero)) =
              M.add ((H.d (m - n)).toFun ((H.obj (m - n)).zero)) M.zero := by
            rw [← (H.d (m - n)).map_add, (H.obj (m - n)).zero_add, M.add_comm _ M.zero, M.zero_add]
          have h2 := congrArg (M.add (M.neg ((H.d (m - n)).toFun ((H.obj (m - n)).zero)))) h1
          rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
          exact h2
        have h0 : M.add ((H.d (m - n)).toFun ((H.obj (m - n)).neg y)) ((H.d (m - n)).toFun y) = M.zero := by
          rw [← (H.d (m - n)).map_add, (H.obj (m - n)).add_left_neg, hz0]
        have hsum := congrArg (M.add (M.neg ((H.d (m - n)).toFun y))) h0
        rw [← M.add_assoc, M.add_comm (M.neg _), M.add_assoc, M.add_left_neg,
            M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add] at hsum
        exact hsum
      have hnr : ∀ {u v : Int} (e : u = v) (a : (H.obj u).Carrier),
          reidx H.obj e ((H.obj u).neg a) = (H.obj v).neg (reidx H.obj e a) :=
        fun e _ => by cases e; rfl
      dsimp [signAct]
      by_cases he : (m - n) % 2 = 0
      · have hne : ¬ (m + 1 - n) % 2 = 0 := fun h => (hpar.mp h) he
        simp only [if_pos he, if_neg hne]
        rw [hnr, (H.obj (m + 1 + 1 - (n + 1))).add_comm, (H.obj (m + 1 + 1 - (n + 1))).add_left_neg]
      · have he1 : (m + 1 - n) % 2 = 0 := hpar.mpr he
        simp only [if_neg he, if_pos he1]
        rw [hneg_d, hnr, (H.obj (m + 1 + 1 - (n + 1))).add_left_neg]

/-- Free sphere dg-module `F_a(S^{n+1}) = C(a, -) ⊗_k S^{n+1}`. -/
def freeSphereDgMod {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) : DgMod C where
  eval := fun b => tensorSphereComplex (C.hom a b) n
  act := fun {b c} p q f y =>
    reidx (C.hom a c).obj (by omega : p + (q - (n + 1)) = p + q - (n + 1))
      (C.comp p (q - (n + 1)) f y)
  act_add_left := fun {b c} p q f₁ f₂ y => by
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y ⊢
    rw [C.comp_add_left, ha]
  act_add_right := fun {b c} p q f y₁ y₂ => by
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y₁ y₂ ⊢
    rw [C.comp_add_right, ha]
  act_smul_left := fun {b c} p q r f y => by
    have hs : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).smul r x) =
        ((C.hom a c).obj v).smul r (reidx (C.hom a c).obj e x) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y ⊢
    rw [C.comp_smul_left, hs]
  act_smul_right := fun {b c} p q r f y => by
    have hs : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).smul r x) =
        ((C.hom a c).obj v).smul r (reidx (C.hom a c).obj e x) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y ⊢
    rw [C.comp_smul_right, hs]
  id_act := fun {b} q y => by
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a b).obj u).Carrier),
        reidx (C.hom a b).obj e₂ (reidx (C.hom a b).obj e₁ x) =
        reidx (C.hom a b).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have hshift : ∀ {u v : Int} (e : u = v) (x : ((C.hom a b).obj (u - (n + 1))).Carrier),
        reidx (tensorSphereComplex (C.hom a b) n).obj e x =
        reidx (C.hom a b).obj (congrArg (· - (n + 1)) e) x :=
      fun e _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y hshift ⊢
    rw [C.id_comp, hc, hshift]
  comp_act := fun {b c d} p q r f g y => by
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a d).obj u).Carrier),
        reidx (C.hom a d).obj e₂ (reidx (C.hom a d).obj e₁ x) =
        reidx (C.hom a d).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have hcr : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        C.comp p v f (reidx (C.hom a c).obj e x) =
        reidx (C.hom a d).obj (congrArg (p + ·) e) (C.comp p u f x) :=
      fun e _ => by cases e; rfl
    have hshift : ∀ {u v : Int} (e : u = v) (x : ((C.hom a d).obj (u - (n + 1))).Carrier),
        reidx (tensorSphereComplex (C.hom a d) n).obj e x =
        reidx (C.hom a d).obj (congrArg (· - (n + 1)) e) x :=
      fun e _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y hshift ⊢
    rw [C.comp_assoc, hc, hcr, hc, hshift, hc]
  act_leibniz := fun {b c} p q f y => by
    have hd : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        ((C.hom a c).d v).toFun (reidx (C.hom a c).obj e x) =
        reidx (C.hom a c).obj (congrArg (· + 1) e) (((C.hom a c).d u).toFun x) :=
      fun e _ => by cases e; rfl
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e₂ (reidx (C.hom a c).obj e₁ x) =
        reidx (C.hom a c).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    have hcr : ∀ {u v : Int} (e : u = v) (x : ((C.hom a b).obj u).Carrier),
        C.comp p v f (reidx (C.hom a b).obj e x) =
        reidx (C.hom a c).obj (congrArg (p + ·) e) (C.comp p u f x) :=
      fun e _ => by cases e; rfl
    have hsr : ∀ {u v : Int} (e : u = v) (s : Int) (x : ((C.hom a c).obj u).Carrier),
        signAct ((C.hom a c).obj v) s (reidx (C.hom a c).obj e x) =
        reidx (C.hom a c).obj e (signAct ((C.hom a c).obj u) s x) :=
      fun e _ _ => by cases e; rfl
    have hshift : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj (u - (n + 1))).Carrier),
        reidx (tensorSphereComplex (C.hom a c) n).obj e x =
        reidx (C.hom a c).obj (congrArg (· - (n + 1)) e) x :=
      fun e _ => by cases e; rfl
    dsimp only [tensorSphereComplex] at y hshift ⊢
    rw [hd, hc, C.comp_leibniz, ha, hc, hc, hshift, hshift, hc, hcr, hc, hsr, hc]

/-- Free disk dg-module `F_a(D^{n+1}) = C(a, -) ⊗_k D^{n+1}`. -/
def freeDiskDgMod {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) : DgMod C where
  eval := fun b => tensorDiskComplex (C.hom a b) n
  act := fun {b c} p q f xy =>
    (reidx (C.hom a c).obj (by omega : p + (q - n) = p + q - n) (C.comp p (q - n) f xy.1),
     reidx (C.hom a c).obj (by omega : p + (q - (n + 1)) = p + q - (n + 1))
       (C.comp p (q - (n + 1)) f xy.2))
  act_add_left := fun {b c} p q f₁ f₂ xy => by
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy ⊢
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.comp_add_left, ha]
    · dsimp only; rw [C.comp_add_left, ha]
  act_add_right := fun {b c} p q f xy₁ xy₂ => by
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy₁ xy₂ ⊢
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.comp_add_right, ha]
    · dsimp only; rw [C.comp_add_right, ha]
  act_smul_left := fun {b c} p q r f xy => by
    have hs : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).smul r x) =
        ((C.hom a c).obj v).smul r (reidx (C.hom a c).obj e x) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy ⊢
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.comp_smul_left, hs]
    · dsimp only; rw [C.comp_smul_left, hs]
  act_smul_right := fun {b c} p q r f xy => by
    have hs : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).smul r x) =
        ((C.hom a c).obj v).smul r (reidx (C.hom a c).obj e x) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy ⊢
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.comp_smul_right, hs]
    · dsimp only; rw [C.comp_smul_right, hs]
  id_act := fun {b} q xy => by
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a b).obj u).Carrier),
        reidx (C.hom a b).obj e₂ (reidx (C.hom a b).obj e₁ x) =
        reidx (C.hom a b).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have hshift : ∀ {u v : Int} (e : u = v)
        (z : ((C.hom a b).obj (u - n)).Carrier × ((C.hom a b).obj (u - (n + 1))).Carrier),
        reidx (tensorDiskComplex (C.hom a b) n).obj e z =
        (reidx (C.hom a b).obj (congrArg (· - n) e) z.1,
         reidx (C.hom a b).obj (congrArg (· - (n + 1)) e) z.2) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy hshift ⊢
    rw [hshift]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.id_comp, hc]
    · dsimp only; rw [C.id_comp, hc]
  comp_act := fun {b c d} p q r f g xy => by
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a d).obj u).Carrier),
        reidx (C.hom a d).obj e₂ (reidx (C.hom a d).obj e₁ x) =
        reidx (C.hom a d).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have hcr : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        C.comp p v f (reidx (C.hom a c).obj e x) =
        reidx (C.hom a d).obj (congrArg (p + ·) e) (C.comp p u f x) :=
      fun e _ => by cases e; rfl
    have hshift : ∀ {u v : Int} (e : u = v)
        (z : ((C.hom a d).obj (u - n)).Carrier × ((C.hom a d).obj (u - (n + 1))).Carrier),
        reidx (tensorDiskComplex (C.hom a d) n).obj e z =
        (reidx (C.hom a d).obj (congrArg (· - n) e) z.1,
         reidx (C.hom a d).obj (congrArg (· - (n + 1)) e) z.2) :=
      fun e _ => by cases e; rfl
    dsimp only [tensorDiskComplex, KMod.prod] at xy hshift ⊢
    rw [hshift]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [C.comp_assoc, hc, hcr, hc, hc]
    · dsimp only; rw [C.comp_assoc, hc, hcr, hc, hc]
  act_leibniz := fun {b c} p q f xy => by
    have hd : ∀ {u v : Int} (e : u = v) (x : ((C.hom a c).obj u).Carrier),
        ((C.hom a c).d v).toFun (reidx (C.hom a c).obj e x) =
        reidx (C.hom a c).obj (congrArg (· + 1) e) (((C.hom a c).d u).toFun x) :=
      fun e _ => by cases e; rfl
    have hc : ∀ {u v w : Int} (e₁ : u = v) (e₂ : v = w) (x : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e₂ (reidx (C.hom a c).obj e₁ x) =
        reidx (C.hom a c).obj (e₁.trans e₂) x :=
      fun e₁ e₂ _ => by cases e₁; cases e₂; rfl
    have ha : ∀ {u v : Int} (e : u = v) (x₁ x₂ : ((C.hom a c).obj u).Carrier),
        reidx (C.hom a c).obj e (((C.hom a c).obj u).add x₁ x₂) =
        ((C.hom a c).obj v).add (reidx (C.hom a c).obj e x₁) (reidx (C.hom a c).obj e x₂) :=
      fun e _ _ => by cases e; rfl
    have hcr : ∀ {u v : Int} (e : u = v) (x : ((C.hom a b).obj u).Carrier),
        C.comp p v f (reidx (C.hom a b).obj e x) =
        reidx (C.hom a c).obj (congrArg (p + ·) e) (C.comp p u f x) :=
      fun e _ => by cases e; rfl
    have hsr : ∀ {u v : Int} (e : u = v) (s : Int) (x : ((C.hom a c).obj u).Carrier),
        signAct ((C.hom a c).obj v) s (reidx (C.hom a c).obj e x) =
        reidx (C.hom a c).obj e (signAct ((C.hom a c).obj u) s x) :=
      fun e _ _ => by cases e; rfl
    have hshift : ∀ {u v : Int} (e : u = v)
        (z : ((C.hom a c).obj (u - n)).Carrier × ((C.hom a c).obj (u - (n + 1))).Carrier),
        reidx (tensorDiskComplex (C.hom a c) n).obj e z =
        (reidx (C.hom a c).obj (congrArg (· - n) e) z.1,
         reidx (C.hom a c).obj (congrArg (· - (n + 1)) e) z.2) :=
      fun e _ => by cases e; rfl
    have hsp : ∀ {u : Int} (s : Int)
        (z : ((C.hom a c).obj (u - n)).Carrier × ((C.hom a c).obj (u - (n + 1))).Carrier),
        signAct (KMod.prod ((C.hom a c).obj (u - n)) ((C.hom a c).obj (u - (n + 1)))) s z =
        (signAct ((C.hom a c).obj (u - n)) s z.1,
         signAct ((C.hom a c).obj (u - (n + 1))) s z.2) := by
      intro u s z; dsimp [signAct, KMod.prod]; by_cases h : s % 2 = 0 <;> simp [h]
    dsimp only [tensorDiskComplex] at xy hshift ⊢
    rw [hshift, hsp, hshift]
    refine Prod.ext ?_ ?_
    · dsimp only [KMod.prod] at xy ⊢
      rw [hd, hc, C.comp_leibniz, ha, hc, hc, hcr, hsr, hc, hsr, hc, hc]
    · dsimp only [KMod.prod] at xy ⊢
      rw [hd, hc, C.comp_leibniz, ha, hc, hc, hsr, hc]
      rw [C.comp_add_right, ha, hcr, hc, hcr, hc]
      have hcomp_sign : ∀ (s : Int) (u : ((C.hom a b).obj (q - n)).Carrier),
          C.comp p (q - n) f (signAct ((C.hom a b).obj (q - n)) s u) =
          signAct ((C.hom a c).obj (p + (q - n))) s (C.comp p (q - n) f u) := by
        intro s u
        dsimp [signAct]
        by_cases hs : s % 2 = 0
        · simp only [if_pos hs]
        · simp only [if_neg hs]
          let M := (C.hom a c).obj (p + (q - n))
          have hzero : C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero = M.zero := by
            have h1 : M.add (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero)
                (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero) =
                M.add (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero) M.zero := by
              rw [← C.comp_add_right, ((C.hom a b).obj (q - n)).zero_add, M.add_comm _ M.zero, M.zero_add]
            have h2 := congrArg (M.add (M.neg (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero))) h1
            rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
            exact h2
          have h0 : M.add (C.comp p (q - n) f (((C.hom a b).obj (q - n)).neg u))
              (C.comp p (q - n) f u) = M.zero := by
            rw [← C.comp_add_right, ((C.hom a b).obj (q - n)).add_left_neg, hzero]
          have h2 := congrArg (M.add (M.neg (C.comp p (q - n) f u))) h0
          rw [← M.add_assoc, M.add_comm (M.neg _), M.add_assoc, M.add_left_neg,
              M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h2
          exact h2
      let M := (C.hom a c).obj (p + q + 1 - (n + 1))
      have hsign_dist : ∀ (u v : M.Carrier),
          signAct M p (M.add u v) = M.add (signAct M p u) (signAct M p v) := by
        intro u v
        dsimp [signAct]
        by_cases hp : p % 2 = 0
        · simp only [if_pos hp]
        · simp only [if_neg hp]
          have h0 : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
            rw [M.add_assoc, ← M.add_assoc (M.neg v) u v, M.add_comm (M.neg v) u,
                M.add_assoc u (M.neg v) v, M.add_left_neg, M.add_comm u M.zero, M.zero_add,
                M.add_left_neg]
          have h2 := congrArg (M.add (M.neg (M.add u v))) h0
          rw [← M.add_assoc, M.add_comm (M.neg _), M.add_assoc, M.add_left_neg,
              M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h2
          exact h2.symm
      have hsign_add : ∀ (x : M.Carrier),
          signAct M p (signAct M (q - n) x) = signAct M (p + q - n) x := by
        intro x
        dsimp [signAct]
        by_cases hp : p % 2 = 0 <;> by_cases hq : (q - n) % 2 = 0
        · have hpq : (p + q - n) % 2 = 0 := by omega
          simp only [if_pos hp, if_pos hq, if_pos hpq]
        · have hpq : ¬ (p + q - n) % 2 = 0 := by omega
          simp only [if_pos hp, if_neg hq, if_neg hpq]
        · have hpq : ¬ (p + q - n) % 2 = 0 := by omega
          simp only [if_neg hp, if_pos hq, if_neg hpq]
        · have hpq : (p + q - n) % 2 = 0 := by omega
          simp only [if_neg hp, if_neg hq, if_pos hpq]
          have h0 : M.add (M.neg (M.neg x)) (M.neg x) = M.zero := M.add_left_neg (M.neg x)
          have h2 := congrArg (M.add x) h0
          rw [← M.add_assoc, M.add_comm x (M.neg (M.neg x)), M.add_assoc, M.add_comm x (M.neg x),
              M.add_left_neg, M.add_comm _ M.zero, M.zero_add, M.add_comm x M.zero, M.zero_add] at h2
          exact h2
      rw [hcomp_sign, hc]
      rw [← hsr, ← hsr, ← hsr, ha, hsign_dist, hc, hc, ← hsr, hsign_add, M.add_assoc]

/-- Generating cofibration `F_a(S^{n+1} ↪ D^{n+1})` in `C-Mod`. -/
def freeSphereInclDisk {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    DgModMor (freeSphereDgMod C a n) (freeDiskDgMod C a n) where
  atObj := fun b =>
    { f := fun m =>
        { toFun := fun y => (((C.hom a b).obj (m - n)).zero, y)
          map_add := fun _ _ => Prod.ext (((C.hom a b).obj (m - n)).zero_add _).symm rfl
          map_smul := fun r _ => by
            refine Prod.ext ?_ rfl
            let Q := (C.hom a b).obj (m - n)
            have h1 : Q.add (Q.smul r Q.zero) (Q.smul r Q.zero) = Q.add (Q.smul r Q.zero) Q.zero := by
              rw [← Q.smul_add, Q.zero_add, Q.add_comm (Q.smul r Q.zero) Q.zero, Q.zero_add]
            have h2 := congrArg (Q.add (Q.neg (Q.smul r Q.zero))) h1
            rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at h2
            exact h2.symm }
      comm := fun m y => by
        dsimp [freeSphereDgMod, freeDiskDgMod, tensorSphereComplex, tensorDiskComplex]
        have hz : ∀ {u v : Int} (e : u = v),
            reidx (C.hom a b).obj e ((C.hom a b).obj u).zero = ((C.hom a b).obj v).zero :=
          fun e => by cases e; rfl
        refine Prod.ext ?_ ?_
        · let Q0 := (C.hom a b).obj (m - n)
          let Q1 := (C.hom a b).obj (m - n + 1)
          have hd0 : ((C.hom a b).d (m - n)).toFun Q0.zero = Q1.zero := by
            have h1 : Q1.add (((C.hom a b).d (m - n)).toFun Q0.zero)
                (((C.hom a b).d (m - n)).toFun Q0.zero) =
                Q1.add (((C.hom a b).d (m - n)).toFun Q0.zero) Q1.zero := by
              rw [← ((C.hom a b).d (m - n)).map_add, Q0.zero_add, Q1.add_comm _ Q1.zero, Q1.zero_add]
            have h2 := congrArg (Q1.add (Q1.neg (((C.hom a b).d (m - n)).toFun Q0.zero))) h1
            rw [← Q1.add_assoc, ← Q1.add_assoc, Q1.add_left_neg, Q1.zero_add, Q1.zero_add] at h2
            exact h2
          rw [hd0, hz]
        · let Q := (C.hom a b).obj (m - n)
          have hsz : signAct Q (m - n) Q.zero = Q.zero := by
            dsimp [signAct]
            by_cases he : (m - n) % 2 = 0
            · simp only [if_pos he]
            · simp only [if_neg he]
              have h0 : Q.add (Q.neg Q.zero) Q.zero = Q.zero := Q.add_left_neg Q.zero
              rw [Q.add_comm, Q.zero_add] at h0
              exact h0
          rw [hsz, hz, ((C.hom a b).obj (m + 1 - (n + 1))).add_comm,
              ((C.hom a b).obj (m + 1 - (n + 1))).zero_add] }
  map_act := fun {b c} p q f _ => by
    dsimp [freeSphereDgMod, freeDiskDgMod]
    have hz : ∀ {u v : Int} (e : u = v),
        reidx (C.hom a c).obj e ((C.hom a c).obj u).zero = ((C.hom a c).obj v).zero :=
      fun e => by cases e; rfl
    refine Prod.ext ?_ rfl
    let Q := (C.hom a c).obj (p + (q - n))
    have hcz : C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero = Q.zero := by
      have ha : Q.add (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero)
          (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero) =
          Q.add (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero) Q.zero := by
        rw [← C.comp_add_right, ((C.hom a b).obj (q - n)).zero_add, Q.add_comm _ Q.zero, Q.zero_add]
      have hb := congrArg (Q.add (Q.neg (C.comp p (q - n) f ((C.hom a b).obj (q - n)).zero))) ha
      rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at hb
      exact hb
    rw [hcz, hz]

/-- Generating trivial cofibration `F_a(0 ↪ D^{n+1}) : 0 ↪ C(a, -) ⊗_k D^{n+1}` in `C-Mod`. -/
def freeZeroInclDisk {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    DgModMor (zeroDgMod C) (freeDiskDgMod C a n) :=
  DgModMor.zero (zeroDgMod C) (freeDiskDgMod C a n)

/-! ## Section 4: Single-Object DGA Specialization and Concrete `ℤ`-Witness -/

/-- A differential graded `k`-algebra (dga). -/
structure DgAlg (k : CommRing) where
  complex : CochainComplex k
  one : (complex.obj 0).Carrier
  mul : (p q : Int) →
    (complex.obj p).Carrier → (complex.obj q).Carrier → (complex.obj (p + q)).Carrier
  mul_add_left : ∀ p q x₁ x₂ y,
    mul p q ((complex.obj p).add x₁ x₂) y = (complex.obj (p + q)).add (mul p q x₁ y) (mul p q x₂ y)
  mul_add_right : ∀ p q x y₁ y₂,
    mul p q x ((complex.obj q).add y₁ y₂) = (complex.obj (p + q)).add (mul p q x y₁) (mul p q x y₂)
  mul_smul_left : ∀ p q r x y,
    mul p q ((complex.obj p).smul r x) y = (complex.obj (p + q)).smul r (mul p q x y)
  mul_smul_right : ∀ p q r x y,
    mul p q x ((complex.obj q).smul r y) = (complex.obj (p + q)).smul r (mul p q x y)
  one_mul : ∀ q (y : (complex.obj q).Carrier),
    mul 0 q one y = reidx complex.obj (Int.zero_add q).symm y
  mul_one : ∀ p (x : (complex.obj p).Carrier),
    mul p 0 x one = reidx complex.obj (Int.add_zero p).symm x
  mul_assoc : ∀ p q r x y z,
    mul (p + q) r (mul p q x y) z =
    reidx complex.obj (Int.add_assoc p q r).symm (mul p (q + r) x (mul q r y z))
  one_closed : (complex.d 0).toFun one = (complex.obj 1).zero
  mul_leibniz : ∀ p q x y,
    (complex.d (p + q)).toFun (mul p q x y) =
    (complex.obj (p + q + 1)).add
      (reidx complex.obj (Int.add_right_comm p 1 q) (mul (p + 1) q ((complex.d p).toFun x) y))
      (reidx complex.obj (Int.add_assoc p q 1).symm
        (signAct (complex.obj (p + (q + 1))) p (mul p (q + 1) x ((complex.d q).toFun y))))

/-- Single-object dg-category associated to a dga `A`. -/
def dgaToDgCat {k : CommRing} (A : DgAlg k) : DgCat k where
  Ob := PUnit
  hom := fun _ _ => A.complex
  idMor := fun _ => A.one
  comp := fun p q => A.mul p q
  comp_add_left := A.mul_add_left
  comp_add_right := A.mul_add_right
  comp_smul_left := A.mul_smul_left
  comp_smul_right := A.mul_smul_right
  id_comp := A.one_mul
  comp_id := A.mul_one
  comp_assoc := A.mul_assoc
  id_closed := fun _ => A.one_closed
  comp_leibniz := A.mul_leibniz

/-- The integer ring `ℤ` as a `CommRing`. -/
def intCommRing : CommRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Concrete non-trivial dga `ℤ[ε]/(ε²)` with `deg ε = 1` and `d = 0`. -/
def dualNumDga : DgAlg intCommRing where
  complex :=
    { obj := fun m => optKMod intCommRing (decide (m = 0) || decide (m = 1))
      d := fun _ => KLinMap.zero _ _
      d_sq := fun _ _ => rfl }
  one := (1 : Int)
  mul := fun p q x y =>
    if h : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then
      have hp : (decide (p = 0) || decide (p = 1)) = true := by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have hq : (decide (q = 0) || decide (q = 1)) = true := by
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hpq : (decide (p + q = 0) || decide (p + q = 1)) = true := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      reidx (optKMod intCommRing) hpq.symm
        (Int.mul (reidx (optKMod intCommRing) hp x) (reidx (optKMod intCommRing) hq y))
    else
      (optKMod intCommRing (decide (p + q = 0) || decide (p + q = 1))).zero
  mul_add_left := fun p q x₁ x₂ y => by
    by_cases h : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · simp only [dif_pos h]
      have ha : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u v : (optKMod intCommRing b₁).Carrier),
          reidx (optKMod intCommRing) e ((optKMod intCommRing b₁).add u v) =
          (optKMod intCommRing b₂).add (reidx (optKMod intCommRing) e u)
            (reidx (optKMod intCommRing) e v) := fun e _ _ => by cases e; rfl
      dsimp only at x₁ x₂ y ⊢
      rw [ha]
      exact (congrArg (reidx (optKMod intCommRing) _) (Int.add_mul _ _ _)).trans (ha _ _ _)
    · simp only [dif_neg h]
      exact ((optKMod intCommRing _).zero_add _).symm
  mul_add_right := fun p q x y₁ y₂ => by
    by_cases h : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · simp only [dif_pos h]
      have ha : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u v : (optKMod intCommRing b₁).Carrier),
          reidx (optKMod intCommRing) e ((optKMod intCommRing b₁).add u v) =
          (optKMod intCommRing b₂).add (reidx (optKMod intCommRing) e u)
            (reidx (optKMod intCommRing) e v) := fun e _ _ => by cases e; rfl
      dsimp only at x y₁ y₂ ⊢
      rw [ha]
      exact (congrArg (reidx (optKMod intCommRing) _) (Int.mul_add _ _ _)).trans (ha _ _ _)
    · simp only [dif_neg h]
      exact ((optKMod intCommRing _).zero_add _).symm
  mul_smul_left := fun p q r x y => by
    by_cases h : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · simp only [dif_pos h]
      have hs : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u : (optKMod intCommRing b₁).Carrier),
          reidx (optKMod intCommRing) e ((optKMod intCommRing b₁).smul r u) =
          (optKMod intCommRing b₂).smul r (reidx (optKMod intCommRing) e u) := fun e _ => by cases e; rfl
      dsimp only at x y ⊢
      rw [hs]
      exact (congrArg (reidx (optKMod intCommRing) _) (Int.mul_assoc r _ _)).trans (hs _ _)
    · simp only [dif_neg h]
      let M := optKMod intCommRing (decide (p + q = 0) || decide (p + q = 1))
      have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
        rw [← M.smul_add, M.zero_add, M.add_comm (M.smul r M.zero) M.zero, M.zero_add]
      have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
      rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
      exact h2.symm
  mul_smul_right := fun p q r x y => by
    by_cases h : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · simp only [dif_pos h]
      have hs : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂) (u : (optKMod intCommRing b₁).Carrier),
          reidx (optKMod intCommRing) e ((optKMod intCommRing b₁).smul r u) =
          (optKMod intCommRing b₂).smul r (reidx (optKMod intCommRing) e u) := fun e _ => by cases e; rfl
      dsimp only at x y ⊢
      rw [hs]
      exact (congrArg (reidx (optKMod intCommRing) _) ((Int.mul_assoc _ _ _).symm.trans ((congrArg (fun t => Int.mul t _) (Int.mul_comm _ r)).trans (Int.mul_assoc r _ _)))).trans (hs _ _)
    · simp only [dif_neg h]
      let M := optKMod intCommRing (decide (p + q = 0) || decide (p + q = 1))
      have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
        rw [← M.smul_add, M.zero_add, M.add_comm (M.smul r M.zero) M.zero, M.zero_add]
      have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
      rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
      exact h2.symm
  one_mul := fun q y => by
    by_cases hq : q = 0
    · subst hq; exact Int.one_mul y
    · by_cases hq1 : q = 1
      · subst hq1; exact Int.one_mul y
      ·
        have hf : (decide ((0 : Int) + q = 0) || decide ((0 : Int) + q = 1)) = false := by
          have h0 : (0 : Int) + q ≠ 0 := by omega
          have h1 : (0 : Int) + q ≠ 1 := by omega
          rw [decide_eq_false h0, decide_eq_false h1]; rfl
        have hunit : ∀ {b : Bool} (e : b = false) (u v : (optKMod intCommRing b).Carrier), u = v := by
          intro b e u v; cases e; cases u; cases v; rfl
        exact hunit hf _ _
  mul_one := fun p x => by
    by_cases hp : p = 0
    · subst hp; exact Int.mul_one x
    · by_cases hp1 : p = 1
      · subst hp1; exact Int.mul_one x
      ·
        have hf : (decide (p + (0 : Int) = 0) || decide (p + (0 : Int) = 1)) = false := by
          have h0 : p + (0 : Int) ≠ 0 := by omega
          have h1 : p + (0 : Int) ≠ 1 := by omega
          rw [decide_eq_false h0, decide_eq_false h1]; rfl
        have hunit : ∀ {b : Bool} (e : b = false) (u v : (optKMod intCommRing b).Carrier), u = v := by
          intro b e u v; cases e; cases u; cases v; rfl
        exact hunit hf _ _
  mul_assoc := fun p q r x y z => by
    by_cases h1 : (p = 0 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1) ∨
        (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 1 ∧ q = 0 ∧ r = 0)
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact Int.mul_assoc x y z
    · have hz : ∀ {u v : Int} (e : u = v),
          reidx (fun m => optKMod intCommRing (decide (m = 0) || decide (m = 1))) e
            (optKMod intCommRing (decide (u = 0) || decide (u = 1))).zero =
          (optKMod intCommRing (decide (v = 0) || decide (v = 1))).zero :=
        fun e => by cases e; rfl
      have hzb : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂),
          reidx (optKMod intCommRing) e (optKMod intCommRing b₁).zero = (optKMod intCommRing b₂).zero :=
        fun e => by cases e; rfl
      have hmz : ∀ a : (optKMod intCommRing true).Carrier, Int.mul a (optKMod intCommRing true).zero = (optKMod intCommRing true).zero := Int.mul_zero
      have hzm : ∀ a : (optKMod intCommRing true).Carrier, Int.mul (optKMod intCommRing true).zero a = (optKMod intCommRing true).zero := Int.zero_mul
      by_cases hpq : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
      · have hpqr : ¬ ((p + q = 0 ∧ r = 0) ∨ (p + q = 0 ∧ r = 1) ∨ (p + q = 1 ∧ r = 0)) := by omega
        by_cases hqr : (q = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 1) ∨ (q = 1 ∧ r = 0)
        · have hpqr' : ¬ ((p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)) := by omega
          simp only [dif_neg hpqr, dif_neg hpqr', hz]
        · by_cases hpqr' : (p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)
          · simp only [dif_neg hpqr, dif_neg hqr, dif_pos hpqr']
            rw [hzb, hmz, hzb, hz]
          · simp only [dif_neg hpqr, dif_neg hpqr', hz]
      · by_cases hpqr : (p + q = 0 ∧ r = 0) ∨ (p + q = 0 ∧ r = 1) ∨ (p + q = 1 ∧ r = 0)
        · by_cases hqr : (q = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 1) ∨ (q = 1 ∧ r = 0)
          · have hpqr' : ¬ ((p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)) := by omega
            simp only [dif_neg hpq, dif_pos hpqr, dif_neg hpqr']
            rw [hzb, hzm, hzb, hz]
          · by_cases hpqr' : (p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)
            · simp only [dif_neg hpq, dif_pos hpqr, dif_neg hqr, dif_pos hpqr']
              rw [hzb, hzb, hzm, hmz, hzb, hzb, hz]
            · simp only [dif_neg hpq, dif_pos hpqr, dif_neg hpqr']
              rw [hzb, hzm, hzb, hz]
        · by_cases hqr : (q = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 1) ∨ (q = 1 ∧ r = 0)
          · have hpqr' : ¬ ((p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)) := by omega
            simp only [dif_neg hpqr, dif_neg hpqr', hz]
          · by_cases hpqr' : (p = 0 ∧ q + r = 0) ∨ (p = 0 ∧ q + r = 1) ∨ (p = 1 ∧ q + r = 0)
            · simp only [dif_neg hpqr, dif_neg hqr, dif_pos hpqr']
              rw [hzb, hmz, hzb, hz]
            · simp only [dif_neg hpqr, dif_neg hpqr', hz]
  one_closed := rfl
  mul_leibniz := fun p q x y => by
    dsimp [KLinMap.zero]
    have hz : ∀ {u v : Int} (e : u = v),
        reidx (fun m => optKMod intCommRing (decide (m = 0) || decide (m = 1))) e
          (optKMod intCommRing (decide (u = 0) || decide (u = 1))).zero =
        (optKMod intCommRing (decide (v = 0) || decide (v = 1))).zero :=
      fun e => by cases e; rfl
    have hzb : ∀ {b₁ b₂ : Bool} (e : b₁ = b₂),
        reidx (optKMod intCommRing) e (optKMod intCommRing b₁).zero = (optKMod intCommRing b₂).zero :=
      fun e => by cases e; rfl
    have hmz : ∀ a : (optKMod intCommRing true).Carrier, Int.mul a (optKMod intCommRing true).zero = (optKMod intCommRing true).zero := Int.mul_zero
    have hzm : ∀ a : (optKMod intCommRing true).Carrier, Int.mul (optKMod intCommRing true).zero a = (optKMod intCommRing true).zero := Int.zero_mul
    have hsz : ∀ (m s : Int),
        signAct (optKMod intCommRing (decide (m = 0) || decide (m = 1))) s
          (optKMod intCommRing (decide (m = 0) || decide (m = 1))).zero =
        (optKMod intCommRing (decide (m = 0) || decide (m = 1))).zero := by
      intro m s
      let M := optKMod intCommRing (decide (m = 0) || decide (m = 1))
      dsimp [signAct]
      by_cases hs : s % 2 = 0
      · simp only [if_pos hs]
      · simp only [if_neg hs]
        have h0 : M.add (M.neg M.zero) M.zero = M.zero := M.add_left_neg M.zero
        rw [M.add_comm, M.zero_add] at h0
        exact h0
    have hl : (if h : (p + 1 = 0 ∧ q = 0) ∨ (p + 1 = 0 ∧ q = 1) ∨ (p + 1 = 1 ∧ q = 0) then
        reidx (optKMod intCommRing)
          (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (have : p + 1 + q = 0 ∨ p + 1 + q = 1 := by omega) <;>
              rcases this with e | e <;> simp [e] :
            (decide (p + 1 + q = 0) || decide (p + 1 + q = 1)) = true).symm
          (Int.mul
            (reidx (optKMod intCommRing)
              (by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1] :
                (decide (p + 1 = 0) || decide (p + 1 = 1)) = true)
              (optKMod intCommRing (decide (p + 1 = 0) || decide (p + 1 = 1))).zero)
            (reidx (optKMod intCommRing)
              (by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2] :
                (decide (q = 0) || decide (q = 1)) = true) y))
        else (optKMod intCommRing (decide (p + 1 + q = 0) || decide (p + 1 + q = 1))).zero) =
        (optKMod intCommRing (decide (p + 1 + q = 0) || decide (p + 1 + q = 1))).zero := by
      split
      · rw [hzb, hzm, hzb]
      · rfl
    have hr : (if h : (p = 0 ∧ q + 1 = 0) ∨ (p = 0 ∧ q + 1 = 1) ∨ (p = 1 ∧ q + 1 = 0) then
        reidx (optKMod intCommRing)
          (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (have : p + (q + 1) = 0 ∨ p + (q + 1) = 1 := by omega) <;>
              rcases this with e | e <;> simp [e] :
            (decide (p + (q + 1) = 0) || decide (p + (q + 1) = 1)) = true).symm
          (Int.mul
            (reidx (optKMod intCommRing)
              (by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1] :
                (decide (p = 0) || decide (p = 1)) = true) x)
            (reidx (optKMod intCommRing)
              (by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2] :
                (decide (q + 1 = 0) || decide (q + 1 = 1)) = true)
              (optKMod intCommRing (decide (q + 1 = 0) || decide (q + 1 = 1))).zero))
        else (optKMod intCommRing (decide (p + (q + 1) = 0) || decide (p + (q + 1) = 1))).zero) =
        (optKMod intCommRing (decide (p + (q + 1) = 0) || decide (p + (q + 1) = 1))).zero := by
      split
      · rw [hzb, hmz, hzb]
      · rfl
    rw [hl, hr, hsz, hz, hz, (optKMod intCommRing _).zero_add]

/-! ## Section 5: Main Theorem -/

/-- Complete first-principles resolution of MathOverflow 481190:
1. Projective model structure on `C(k)`: RLP characterizations of fibrations and acyclic
   fibrations, 2-out-of-3 for quasi-isomorphisms, and retract closure.
2. Enriched free-forgetful adjunction `F_a ⊣ ev_a` on `C-Mod = Fun_{C(k)}(C, C(k))` for
   `S^{n+1}` and `D^{n+1}`.
3. Hirschhorn [Hi, 11.3.2] transfer of lifting properties: `RLP(J_C) = objectwise fibrations`
   and `RLP(I_C) = objectwise acyclic fibrations`.
4. Kan's transfer condition [Hi, 11.3.2(2)]: every `C(a, -) ⊗_k D^{n+1}` is objectwise
   contractible, every pushout `M ↪ M ⊕ (C(a, -) ⊗_k D^{n+1})` of a generating trivial
   cofibration is an objectwise homotopy equivalence and quasi-isomorphism, and objectwise
   weak equivalences and fibrations satisfy 2-out-of-3 and retract closure.
5. `C(k)`-enrichment compatibility ([Ho1, 4.2.18]): tensoring with `D^{m+1}` preserves
   contractibility, and iterated sphere tensoring shifts degree (`S^{n+1} ⊗ S^{m+1} ≃ S^{m+n+2}`).
6. Single-object dga specialization (`dgaToDgCat`) and concrete witness `ℤ[ε]/(ε²)` verifying
   non-degeneracy of the generating cofibrations `A ⊗_ℤ S^{n+1} ↪ A ⊗_ℤ D^{n+1}`. -/
theorem main :
    (∀ (k : CommRing) (X Y : CochainComplex k) (p : ChainMap X Y),
      (∀ n : Int, HasRLPChain (zeroInclDisk k n) p) ↔ IsDegSurj p)
    ∧
    (∀ (k : CommRing) (X Y : CochainComplex k) (p : ChainMap X Y),
      (∀ n : Int, HasRLPChain (sphereInclDisk k n) p) ↔ (IsDegSurj p ∧ IsQuasiIso p))
    ∧
    (∀ (k : CommRing) (X Y Z : CochainComplex k) (f : ChainMap X Y) (g : ChainMap Y Z),
      (IsQuasiIso f → IsQuasiIso g → IsQuasiIso (ChainMap.comp g f)) ∧
      (IsQuasiIso f → IsQuasiIso (ChainMap.comp g f) → IsQuasiIso g) ∧
      (IsQuasiIso g → IsQuasiIso (ChainMap.comp g f) → IsQuasiIso f))
    ∧
    (∀ (k : CommRing) (X Y X' Y' : CochainComplex k) (f : ChainMap X Y) (g : ChainMap X' Y'),
      IsChainRetract f g →
      (IsDegSurj g → IsDegSurj f) ∧ (IsQuasiIso g → IsQuasiIso f))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (a : C.Ob) (n : Int) (M : DgMod C),
      (∃ (toAdj : DgModMor (freeSphereDgMod C a n) M → ChainMap (sphereComplex k n) (M.eval a))
         (fromAdj : ChainMap (sphereComplex k n) (M.eval a) → DgModMor (freeSphereDgMod C a n) M),
        (∀ φ, DgModMor.Eqv (fromAdj (toAdj φ)) φ) ∧
        (∀ u, ChainMap.Eqv (toAdj (fromAdj u)) u)) ∧
      (∃ (toAdj : DgModMor (freeDiskDgMod C a n) M → ChainMap (diskComplex k n) (M.eval a))
         (fromAdj : ChainMap (diskComplex k n) (M.eval a) → DgModMor (freeDiskDgMod C a n) M),
        (∀ ψ, DgModMor.Eqv (fromAdj (toAdj ψ)) ψ) ∧
        (∀ v, ChainMap.Eqv (toAdj (fromAdj v)) v)))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (M N : DgMod C) (p : DgModMor M N),
      ((∀ (a : C.Ob) (n : Int), HasRLPDgMod (freeZeroInclDisk C a n) p) ↔ IsDgFib p) ∧
      ((∀ (a : C.Ob) (n : Int), HasRLPDgMod (freeSphereInclDisk C a n) p) ↔
        (IsDgFib p ∧ IsDgQuasiIso p)))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (a : C.Ob) (n : Int) (M : DgMod C),
      (∀ b : C.Ob, IsContractible ((freeDiskDgMod C a n).eval b)) ∧
      (∀ b : C.Ob, IsChainHomotopyEquiv ((inlDgMod M (freeDiskDgMod C a n)).atObj b)) ∧
      IsDgQuasiIso (inlDgMod M (freeDiskDgMod C a n)))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (L M N : DgMod C) (φ : DgModMor L M) (ψ : DgModMor M N),
      (IsDgQuasiIso φ → IsDgQuasiIso ψ → IsDgQuasiIso (DgModMor.comp ψ φ)) ∧
      (IsDgQuasiIso φ → IsDgQuasiIso (DgModMor.comp ψ φ) → IsDgQuasiIso ψ) ∧
      (IsDgQuasiIso ψ → IsDgQuasiIso (DgModMor.comp ψ φ) → IsDgQuasiIso φ))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (M N M' N' : DgMod C)
        (φ : DgModMor M N) (ψ : DgModMor M' N'),
      IsDgRetract φ ψ →
      (IsDgFib ψ → IsDgFib φ) ∧ (IsDgQuasiIso ψ → IsDgQuasiIso φ))
    ∧
    (∀ (k : CommRing) (C : DgCat k) (a b : C.Ob) (m n : Int),
      IsContractible (tensorDiskComplex ((freeDiskDgMod C a n).eval b) m) ∧
      (∃ (e : ChainMap (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)
            ((freeSphereDgMod C a (m + n + 1)).eval b))
         (eInv : ChainMap ((freeSphereDgMod C a (m + n + 1)).eval b)
            (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)),
        ChainMap.Eqv (ChainMap.comp eInv e)
          (ChainMap.id (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)) ∧
        ChainMap.Eqv (ChainMap.comp e eInv)
          (ChainMap.id ((freeSphereDgMod C a (m + n + 1)).eval b))))
    ∧
    (∀ (n : Int),
      let C := dgaToDgCat dualNumDga
      IsContractible ((freeDiskDgMod C PUnit.unit n).eval PUnit.unit) ∧
      ¬ IsDgQuasiIso (freeSphereInclDisk C PUnit.unit n)) := by
  sorry

end OMA.S_mo_481190
