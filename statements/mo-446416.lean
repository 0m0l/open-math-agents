import Mathlib.Init

namespace OMA.S_mo_446416

/-!
# Symmetries of Local Systems on the Punctured Sphere (mo-446416)

Let `X = S² \ D` with `|D| = n ≥ 1`. A `K`-linear local system on `X` is a
`K`-vector space `V` equipped with `n` invertible monodromy operators
`A₀, …, A_{n-1} ∈ GL(V)` satisfying `A₀ ∘ A₁ ∘ ⋯ ∘ A_{n-1} = id_V`.

The braid group `B_n` acts on `LocSys K n` via Hurwitz twists `σ_i`, and the
pure braid group `PB_n` is the kernel of the canonical projection `B_n → S_n`.
We formalize from first principles:
1. The Hurwitz braid group action (invertibility, far commutativity, Artin
   braid relation, and pure braid generators `σ_i²`).
2. Rank-one local system tensoring `V ↦ V ⊗ L`, its exact `PB_n`-equivariance,
   and an explicit witness separating `PB_n` from non-pure twists `σ_i`.
3. Field automorphism twists `τ ∈ Aut(K)`, their full `B_n`-equivariance, and
   an explicit non-trivial witness over `ℚ(√2)`.
4. Dettweiler–Reiter algebraic convolution `C_λ` and Katz middle convolution
   subspaces `K(V), L(V)`, together with their explicit `B_{n-1}`-equivariant
   intertwining isomorphism `Φ_i`.
-/

/-- A commutative field from first principles. -/
structure FieldK where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- An automorphism of a field `K`. -/
structure FieldAut (K : FieldK) where
  toFun : K.Carrier → K.Carrier
  invFun : K.Carrier → K.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_zero : toFun K.zero = K.zero
  map_one : toFun K.one = K.one
  map_add : ∀ x y, toFun (K.add x y) = K.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (K.mul x y) = K.mul (toFun x) (toFun y)

/-- Inverse of a field automorphism. -/
def FieldAut.symm {K : FieldK} (τ : FieldAut K) : FieldAut K where
  toFun := τ.invFun
  invFun := τ.toFun
  left_inv := τ.right_inv
  right_inv := τ.left_inv
  map_zero := by
    have h := congrArg τ.invFun τ.map_zero
    rw [τ.left_inv] at h
    exact h.symm
  map_one := by
    have h := congrArg τ.invFun τ.map_one
    rw [τ.left_inv] at h
    exact h.symm
  map_add := fun x y => by
    have h := τ.map_add (τ.invFun x) (τ.invFun y)
    rw [τ.right_inv, τ.right_inv] at h
    have h' := congrArg τ.invFun h
    rw [τ.left_inv] at h'
    exact h'.symm
  map_mul := fun x y => by
    have h := τ.map_mul (τ.invFun x) (τ.invFun y)
    rw [τ.right_inv, τ.right_inv] at h
    have h' := congrArg τ.invFun h
    rw [τ.left_inv] at h'
    exact h'.symm

/-- A vector space over `K`. -/
structure KVec (K : FieldK) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)

/-- An invertible `K`-linear map between `K`-vector spaces. -/
structure KLinEquiv {K : FieldK} (V W : KVec K) where
  toFun : V.Carrier → W.Carrier
  invFun : W.Carrier → V.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (V.smul c x) = W.smul c (toFun x)

/-- Identity linear automorphism. -/
def KLinEquiv.id {K : FieldK} (V : KVec K) : KLinEquiv V V where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Inverse of a linear isomorphism. -/
def KLinEquiv.symm {K : FieldK} {V W : KVec K} (e : KLinEquiv V W) : KLinEquiv W V where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add := fun x y => by
    have h := e.map_add (e.invFun x) (e.invFun y)
    rw [e.right_inv, e.right_inv] at h
    have h' := congrArg e.invFun h
    rw [e.left_inv] at h'
    exact h'.symm
  map_smul := fun c x => by
    have h := e.map_smul c (e.invFun x)
    rw [e.right_inv] at h
    have h' := congrArg e.invFun h
    rw [e.left_inv] at h'
    exact h'.symm

/-- Composition `e₁ ∘ e₂` of linear isomorphisms. -/
def KLinEquiv.comp {K : FieldK} {U V W : KVec K}
    (e₁ : KLinEquiv V W) (e₂ : KLinEquiv U V) : KLinEquiv U W where
  toFun := fun x => e₁.toFun (e₂.toFun x)
  invFun := fun z => e₂.invFun (e₁.invFun z)
  left_inv := fun x => by rw [e₁.left_inv, e₂.left_inv]
  right_inv := fun z => by rw [e₂.right_inv, e₁.right_inv]
  map_add := fun x y => by rw [e₂.map_add, e₁.map_add]
  map_smul := fun c x => by rw [e₂.map_smul, e₁.map_smul]

/-- Ordered composition of a list of linear automorphisms (`A₀ ∘ A₁ ∘ ⋯ ∘ A_{n-1}`). -/
def compList {K : FieldK} {V : KVec K} : List (KLinEquiv V V) → KLinEquiv V V
  | [] => KLinEquiv.id V
  | e :: es => e.comp (compList es)

/-- A `K`-linear local system on the `n`-punctured sphere `S² \ {p₀, …, p_{n-1}}`. -/
structure LocSys (K : FieldK) (n : Nat) where
  V : KVec K
  mono : Fin n → KLinEquiv V V
  prod_eq_id : ∀ x, (compList ((List.finRange n).map mono)).toFun x = x

/-- An isomorphism of local systems on the `n`-punctured sphere. -/
structure LocSysIso {K : FieldK} {n : Nat} (L₁ L₂ : LocSys K n) where
  equiv : KLinEquiv L₁.V L₂.V
  comm : ∀ (k : Fin n) (x : L₁.V.Carrier),
    equiv.toFun ((L₁.mono k).toFun x) = (L₂.mono k).toFun (equiv.toFun x)

/-- Product of a list of field elements. -/
def fieldProd (K : FieldK) : List K.Carrier → K.Carrier
  | [] => K.one
  | a :: as => K.mul a (fieldProd K as)

/-- A rank-one local system on `S² \ {p₀, …, p_{n-1}}`: nonzero scalars with product `1`. -/
structure RankOneLocSys (K : FieldK) (n : Nat) where
  sc : Fin n → K.Carrier
  sc_ne_zero : ∀ k, sc k ≠ K.zero
  prod_eq_one : fieldProd K ((List.finRange n).map sc) = K.one

/-- Braid word on `n` strands. -/
inductive BraidWord (n : Nat) where
  | nil : BraidWord n
  | pos : (i : Nat) → i + 1 < n → BraidWord n → BraidWord n
  | neg : (i : Nat) → i + 1 < n → BraidWord n → BraidWord n

/-- Underlying permutation in `S_n` of a braid word. -/
def braidPerm {n : Nat} : BraidWord n → Fin n → Fin n
  | .nil, k => k
  | .pos i hi w, k =>
    let k' := braidPerm w k
    if k'.val = i then ⟨i + 1, hi⟩
    else if k'.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩
    else k'
  | .neg i hi w, k =>
    let k' := braidPerm w k
    if k'.val = i then ⟨i + 1, hi⟩
    else if k'.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩
    else k'

/-- A braid word is pure if its underlying permutation is the identity. -/
def IsPureBraid {n : Nat} (w : BraidWord n) : Prop :=
  ∀ k : Fin n, braidPerm w k = k

/-- Standard pure braid generator `σ_i²`. -/
def pureGen {n : Nat} (i : Nat) (hi : i + 1 < n) : BraidWord n :=
  BraidWord.pos i hi (BraidWord.pos i hi BraidWord.nil)

/-- Adjacent Hurwitz monodromy update: `(A_i, A_{i+1}) ↦ (A_i A_{i+1} A_i⁻¹, A_i)`. -/
def hurwitzMono {K : FieldK} {n : Nat} (L : LocSys K n) (i : Nat) (hi : i + 1 < n) :
    Fin n → KLinEquiv L.V L.V := fun k =>
  if k.val = i then
    ((L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).comp (L.mono ⟨i + 1, hi⟩)).comp
      (L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).symm
  else if k.val = i + 1 then
    L.mono ⟨i, Nat.lt_of_succ_lt hi⟩
  else
    L.mono k

/-- Inverse adjacent Hurwitz monodromy update: `(A_i, A_{i+1}) ↦ (A_{i+1}, A_{i+1}⁻¹ A_i A_{i+1})`. -/
def hurwitzMonoInv {K : FieldK} {n : Nat} (L : LocSys K n) (i : Nat) (hi : i + 1 < n) :
    Fin n → KLinEquiv L.V L.V := fun k =>
  if k.val = i then
    L.mono ⟨i + 1, hi⟩
  else if k.val = i + 1 then
    ((L.mono ⟨i + 1, hi⟩).symm.comp (L.mono ⟨i, Nat.lt_of_succ_lt hi⟩)).comp
      (L.mono ⟨i + 1, hi⟩)
  else
    L.mono k

/-- A local system `L'` is the result of applying the positive Hurwitz twist `σ_i` to `L`. -/
def IsHurwitzTwist {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L L' : LocSys K n) : Prop :=
  ∃ e : KLinEquiv L.V L'.V,
    ∀ (k : Fin n) (x : L.V.Carrier),
      e.toFun ((hurwitzMono L i hi k).toFun x) = (L'.mono k).toFun (e.toFun x)

/-- A local system `L'` is the result of applying the inverse Hurwitz twist `σ_i⁻¹` to `L`. -/
def IsHurwitzTwistInv {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L L' : LocSys K n) : Prop :=
  ∃ e : KLinEquiv L.V L'.V,
    ∀ (k : Fin n) (x : L.V.Carrier),
      e.toFun ((hurwitzMonoInv L i hi k).toFun x) = (L'.mono k).toFun (e.toFun x)

/-- Relational braid action `L ↦ w*(L)` defined inductively on braid words. -/
inductive BraidActionRel {K : FieldK} {n : Nat} :
    BraidWord n → LocSys K n → LocSys K n → Prop where
  | nil {L L'} : LocSysIso L L' → BraidActionRel .nil L L'
  | pos {i hi w L M L'} :
      BraidActionRel w L M → IsHurwitzTwist i hi M L' →
      BraidActionRel (.pos i hi w) L L'
  | neg {i hi w L M L'} :
      BraidActionRel w L M → IsHurwitzTwistInv i hi M L' →
      BraidActionRel (.neg i hi w) L L'

/-- Scaling an automorphism by a nonzero field scalar. -/
def KLinEquiv.scale {K : FieldK} {V : KVec K} (c : K.Carrier) (hc : c ≠ K.zero)
    (e : KLinEquiv V V) : KLinEquiv V V where
  toFun := fun x => V.smul c (e.toFun x)
  invFun := fun y => e.invFun (V.smul (K.inv c) y)
  left_inv := fun x => by
    rw [← V.mul_smul, K.mul_comm, K.mul_inv_cancel c hc, V.one_smul, e.left_inv]
  right_inv := fun y => by
    rw [e.right_inv, ← V.mul_smul, K.mul_inv_cancel c hc, V.one_smul]
  map_add := fun x y => by rw [e.map_add, V.smul_add]
  map_smul := fun a x => by
    rw [e.map_smul, ← V.mul_smul, K.mul_comm c a, V.mul_smul]

/-- Tensoring a local system `V` with a rank-one local system `L` scales `mono k` by `L.sc k`. -/
def IsTensorRankOne {K : FieldK} {n : Nat} (L : RankOneLocSys K n)
    (V W : LocSys K n) : Prop :=
  ∃ e : KLinEquiv V.V W.V,
    ∀ (k : Fin n) (x : V.V.Carrier),
      e.toFun ((KLinEquiv.scale (L.sc k) (L.sc_ne_zero k) (V.mono k)).toFun x) =
        (W.mono k).toFun (e.toFun x)

/-- Twisting a `K`-vector space by a field automorphism `τ ∈ Aut(K)`: `c ·_τ v := τ⁻¹(c) · v`. -/
def twistVec {K : FieldK} (τ : FieldAut K) (V : KVec K) : KVec K where
  Carrier := V.Carrier
  zero := V.zero
  add := V.add
  neg := V.neg
  smul := fun c x => V.smul (τ.invFun c) x
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_left_neg := V.add_left_neg
  one_smul := fun x => by
    have h1 : τ.invFun K.one = K.one := τ.symm.map_one
    rw [h1, V.one_smul]
  mul_smul := fun a b x => by
    have hm : τ.invFun (K.mul a b) = K.mul (τ.invFun a) (τ.invFun b) := τ.symm.map_mul a b
    rw [hm, V.mul_smul]
  smul_add := fun a x y => V.smul_add (τ.invFun a) x y
  add_smul := fun a b x => by
    have ha : τ.invFun (K.add a b) = K.add (τ.invFun a) (τ.invFun b) := τ.symm.map_add a b
    rw [ha, V.add_smul]

/-- Twisting a local system by a field automorphism `τ ∈ Aut(K)`. -/
def twistLocSys {K : FieldK} {n : Nat} (τ : FieldAut K) (L : LocSys K n) : LocSys K n where
  V := twistVec τ L.V
  mono := fun k =>
    { toFun := (L.mono k).toFun
      invFun := (L.mono k).invFun
      left_inv := (L.mono k).left_inv
      right_inv := (L.mono k).right_inv
      map_add := (L.mono k).map_add
      map_smul := fun c x => (L.mono k).map_smul (τ.invFun c) x }
  prod_eq_id := fun x => by
    have hcomp : ∀ (l : List (Fin n)) (y : L.V.Carrier),
        (compList (l.map fun k =>
          ({ toFun := (L.mono k).toFun
             invFun := (L.mono k).invFun
             left_inv := (L.mono k).left_inv
             right_inv := (L.mono k).right_inv
             map_add := (L.mono k).map_add
             map_smul := fun c z => (L.mono k).map_smul (τ.invFun c) z } :
             KLinEquiv (twistVec τ L.V) (twistVec τ L.V)))).toFun y =
        (compList (l.map L.mono)).toFun y := by
      intro l
      induction l with
      | nil => intro y; rfl
      | cons a as ih => intro y; exact congrArg (L.mono a).toFun (ih y)
    rw [hcomp (List.finRange n) x]
    exact L.prod_eq_id x

/-- Direct sum `V^⊕m` as a `K`-vector space. -/
def vecPow {K : FieldK} (m : Nat) (V : KVec K) : KVec K where
  Carrier := Fin m → V.Carrier
  zero := fun _ => V.zero
  add := fun u v k => V.add (u k) (v k)
  neg := fun u k => V.neg (u k)
  smul := fun c u k => V.smul c (u k)
  add_assoc := fun u v w => funext fun k => V.add_assoc (u k) (v k) (w k)
  add_comm := fun u v => funext fun k => V.add_comm (u k) (v k)
  zero_add := fun u => funext fun k => V.zero_add (u k)
  add_left_neg := fun u => funext fun k => V.add_left_neg (u k)
  one_smul := fun u => funext fun k => V.one_smul (u k)
  mul_smul := fun a b u => funext fun k => V.mul_smul a b (u k)
  smul_add := fun a u v => funext fun k => V.smul_add a (u k) (v k)
  add_smul := fun a b u => funext fun k => V.add_smul a b (u k)

/-- Sum of a list of vectors in `V`. -/
def vecSum {K : FieldK} (V : KVec K) : List V.Carrier → V.Carrier
  | [] => V.zero
  | x :: xs => V.add x (vecSum V xs)

/-- Dettweiler–Reiter convolution action of the `k`-th affine generator `G_k` on `V^⊕m`. -/
def convStepFun {K : FieldK} {m : Nat} (lam : K.Carrier) (L : LocSys K (m + 1))
    (k : Fin m) (v : Fin m → L.V.Carrier) : Fin m → L.V.Carrier := fun j =>
  if j = k then
    vecSum L.V ((List.finRange m).map fun r =>
      let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
      let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
      if r.val < k.val then L.V.smul lam diff
      else if r = k then L.V.smul lam (Ar.toFun (v r))
      else diff)
  else
    v j

/-- A local system `C` on `S² \ D` (`|D| = m + 1`) is the Dettweiler–Reiter convolution `C_λ(L)`. -/
def IsConvLocSys {K : FieldK} {m : Nat} (lam : K.Carrier) (L C : LocSys K (m + 1)) : Prop :=
  ∃ e : KLinEquiv (vecPow m L.V) C.V,
    ∀ (k : Fin m) (v : Fin m → L.V.Carrier),
      e.toFun (convStepFun lam L k v) =
        (C.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun (e.toFun v)

/-- Katz's first invariant subspace `K(L) = ⨁_{r < m} ker(A_r - I) ⊆ V^⊕m`. -/
def convSubK {K : FieldK} {m : Nat} (L : LocSys K (m + 1)) :
    (Fin m → L.V.Carrier) → Prop := fun v =>
  ∀ r : Fin m, (L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r) = v r

/-- Katz's second invariant subspace `L(L) = ⋂_{k < m} ker(G_k - I) ⊆ V^⊕m`. -/
def convSubL {K : FieldK} {m : Nat} (lam : K.Carrier) (L : LocSys K (m + 1)) :
    (Fin m → L.V.Carrier) → Prop := fun v =>
  ∀ k : Fin m, convStepFun lam L k v = v

/-- Main theorem for mo-446416:
1. The Hurwitz braid group `B_n` acts on `LocSys K n` satisfying invertibility,
   far commutativity, the Artin braid relation, and `σ_i² ∈ PB_n`.
2. Rank-one tensoring `V ↦ V ⊗ L` exists as an autoequivalence for every `L`,
   commutes with every pure braid `w ∈ PB_n`, and admits an explicit witness on
   the 3-punctured sphere separating `PB_3` from non-pure twists `σ_0`.
3. Field automorphism twists `τ ∈ Aut(K)` are autoequivalences commuting with
   the entire braid group `B_n` (hence `PB_n`), with an explicit non-trivial
   witness over `ℚ(√2)`.
4. Dettweiler–Reiter algebraic convolution `C_λ` exists for every `λ ≠ 0`,
   leaves both Katz subspaces `K(L)` and `L(L)` invariant (descending to Katz
   middle convolution `MC_λ`), and commutes up to natural isomorphism with all
   affine braid twists `σ_i` (`i + 1 < m`) while preserving `K` and `L`. -/
theorem main :
    -- (1) Braid group action laws and pure braid generators
    (∀ (K : FieldK) (n : Nat) (i : Nat) (hi : i + 1 < n),
      IsPureBraid (pureGen i hi) ∧
      (∀ L : LocSys K n, ∃ L', IsHurwitzTwist i hi L L' ∧ IsHurwitzTwistInv i hi L' L) ∧
      (∀ L : LocSys K n, ∃ L', IsHurwitzTwistInv i hi L L' ∧ IsHurwitzTwist i hi L' L)) ∧
    (∀ (K : FieldK) (n i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n),
      i + 1 < j →
      ∀ (L L₁ L₂ L₁₂ L₂₁ : LocSys K n),
        IsHurwitzTwist i hi L L₁ → IsHurwitzTwist j hj L₁ L₁₂ →
        IsHurwitzTwist j hj L L₂ → IsHurwitzTwist i hi L₂ L₂₁ →
        Nonempty (LocSysIso L₁₂ L₂₁)) ∧
    (∀ (K : FieldK) (n i : Nat) (hi : i + 1 < n) (hi1 : i + 2 < n),
      ∀ (L A₁ A₂ A₃ B₁ B₂ B₃ : LocSys K n),
        IsHurwitzTwist i hi L A₁ → IsHurwitzTwist (i + 1) hi1 A₁ A₂ → IsHurwitzTwist i hi A₂ A₃ →
        IsHurwitzTwist (i + 1) hi1 L B₁ → IsHurwitzTwist i hi B₁ B₂ → IsHurwitzTwist (i + 1) hi1 B₂ B₃ →
        Nonempty (LocSysIso A₃ B₃)) ∧
    -- (2) Rank-one local system tensoring: existence, PB_n-equivariance, and non-pure separation
    (∀ (K : FieldK) (n : Nat) (L : RankOneLocSys K n) (V : LocSys K n),
      ∃ W : LocSys K n, IsTensorRankOne L V W) ∧
    (∀ (K : FieldK) (n : Nat) (L : RankOneLocSys K n) (w : BraidWord n),
      IsPureBraid w →
      ∀ (V Vw Vt Vtw Vwt : LocSys K n),
        BraidActionRel w V Vw →
        IsTensorRankOne L Vw Vwt →
        IsTensorRankOne L V Vt →
        BraidActionRel w Vt Vtw →
        Nonempty (LocSysIso Vwt Vtw)) ∧
    (∃ (K : FieldK) (L : RankOneLocSys K 3) (V Vt Vtw Vwt : LocSys K 3),
      IsTensorRankOne L V Vt ∧
      IsHurwitzTwist 0 (by omega) Vt Vtw ∧
      (∃ Vw, IsHurwitzTwist 0 (by omega) V Vw ∧ IsTensorRankOne L Vw Vwt) ∧
      ¬ Nonempty (LocSysIso Vwt Vtw)) ∧
    -- (3) Field automorphism twists: B_n-equivariance and non-trivial witness
    (∀ (K : FieldK) (n : Nat) (τ : FieldAut K) (w : BraidWord n) (V Vw : LocSys K n),
      BraidActionRel w V Vw →
      BraidActionRel w (twistLocSys τ V) (twistLocSys τ Vw)) ∧
    (∃ (K : FieldK) (τ : FieldAut K) (V : LocSys K 3),
      ¬ Nonempty (LocSysIso (twistLocSys τ V) V)) ∧
    -- (4) Dettweiler-Reiter convolution C_λ: existence, Katz subspace invariance, and B_{n-1}-equivariance
    (∀ (K : FieldK) (m : Nat) (lam : K.Carrier),
      lam ≠ K.zero →
      ∀ (L : LocSys K (m + 1)),
        (∃ C : LocSys K (m + 1), IsConvLocSys lam L C) ∧
        (∀ (k : Fin m) (v : Fin m → L.V.Carrier), convSubK L v → convSubK L (convStepFun lam L k v)) ∧
        (∀ (k : Fin m) (v : Fin m → L.V.Carrier), convSubL lam L v → convSubL lam L (convStepFun lam L k v))) ∧
    (∀ (K : FieldK) (m i : Nat) (hi : i + 1 < m) (lam : K.Carrier),
      lam ≠ K.zero →
      ∀ (L L' C C_tw C' : LocSys K (m + 1)),
        IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) L L' →
        IsConvLocSys lam L C →
        IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) C C_tw →
        IsConvLocSys lam L' C' →
        Nonempty (LocSysIso C_tw C') ∧
        ∃ Φ : KLinEquiv (vecPow m L.V) (vecPow m L'.V),
          (∀ v, convSubK L v ↔ convSubK L' (Φ.toFun v)) ∧
          (∀ v, convSubL lam L v ↔ convSubL lam L' (Φ.toFun v))) := by
  sorry

end OMA.S_mo_446416
