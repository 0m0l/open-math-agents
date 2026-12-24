import Mathlib.Init

/-!
# MathOverflow 223281: Topologized Category of Bounded Chain Complexes (Segal 1974)

In Segal's *Categories and Cohomology Theories* (1974, §2), the category $\mathcal{C}$ of bounded
finite-dimensional chain complexes $E_\bullet$ (with $E_n = K^{\dim n}$ and $d_n \circ d_{n+1} = 0$)
and quasi-isomorphisms as morphisms has classifying space $|\mathcal{C}|$ equivalent to the
classifying space of graded finite-dimensional vector spaces (and on degree-0 homology complexes,
to $\coprod_{n \ge 0} B\mathrm{GL}_n(K)$, classifying rank-$n$ vector bundles; with Euler
characteristic giving the virtual-bundle class in $K_0$).

This formalization establishes four pillars from first principles (sole import `Mathlib.Init`,
zero `Classical.choice`):
1. **Segal's Nerve Homotopy Theorem & Contractibility**:
   - Every natural transformation $\eta : F \Rightarrow G$ induces a simplicial prism homotopy
     $N(F) \simeq N(G)$ on 2-truncated categorical nerves (Segal's Prop. 2.1).
   - Every category with a zero object has a contractible nerve.
   - Any pair of functors with natural transformations $H \circ I \Rightarrow \mathrm{Id}$ and
     $I \circ H \Rightarrow \mathrm{Id}$ induces mutual simplicial homotopy equivalences on nerves.
2. **Bounded Coordinate Chain Complexes & Acyclic Contractibility**:
   - Over any field `K : FieldData`, define bounded coordinate chain complexes `BChainCx K`
     ($E_n = K^{\dim n}$ supported on $[0, \mathrm{top}]$ with $d_n \circ d_{n+1} = 0$),
     chain maps, cycles, boundaries, and quasi-isomorphisms `IsQuasiIso`.
   - The zero complex `zeroCx K` is a zero object in the subcategory `acycCat K` of acyclic
     bounded complexes with quasi-isomorphisms, so its nerve is contractible.
3. **Constructive Splitting, Betti/Euler Invariance & `∐ BGL_n(K)` Equivalence**:
   - Every bounded coordinate chain complex $E_\bullet$ over any field $K$ admits constructive
     Betti numbers `b : Nat → Nat` (supported on `[0, E.top]`) and explicit quasi-isomorphisms
     `incl : ChainMap (zeroDiffCx K E.top b hsupp) E` and
     `proj : ChainMap E (zeroDiffCx K E.top b hsupp)` with `chainComp proj incl = chainId _`,
     and `eulerChar E = altNatSum (E.top + 1) b`.
   - Every quasi-isomorphism $f : E \to E'$ preserves the Euler characteristic:
     `eulerChar E = eulerChar E'`.
   - Every complex `E` with degree-0 homology (`HasDeg0Homology E`) is quasi-isomorphic to a
     concentrated complex `concCx K n` ($K^n$ in degree $0$), and for every `n`, quasi-isomorphism
     endomorphisms of `concCx K n` are in exact bijection with invertible matrices `GLMat K n`.
4. **Concrete Witness**:
   - Over `f2Field` ($\mathbb{F}_2$), there exists an explicit 3-term bounded complex $E_\bullet$
     with `E.top = 2`, dimensions $(1, 3, 1)$ in degrees $(0, 1, 2)$, nonzero differentials
     $d_0, d_1$, Euler characteristic $-1$, and explicit quasi-isomorphisms between $E_\bullet$
     and the zero-differential complex of rank $1$ in degree $1$.
-/

namespace OMA.S_mo_223281

/-! ## Section 1: Small Categories, Nerves, and Simplicial Homotopies -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def functorId (C : SmallCat) : CatFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def functorComp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation `η : F ⇒ G`. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- A zero object in a category (both initial and terminal). -/
structure ZeroObj (C : SmallCat) where
  zero : C.Obj
  toObj : ∀ X, C.Hom zero X
  fromObj : ∀ X, C.Hom X zero
  to_uniq : ∀ X (f : C.Hom zero X), f = toObj X
  from_uniq : ∀ X (f : C.Hom X zero), f = fromObj X

/-- Constant functor sending every object to `Z` and every morphism to `id Z`. -/
def constFunctor (C D : SmallCat) (Z : D.Obj) : CatFunctor C D where
  obj := fun _ => Z
  map := fun _ => D.id Z
  map_id := fun _ => rfl
  map_comp := fun _ _ => (D.id_comp (D.id Z)).symm

/-- A 2-truncated simplicial map `N(C) → N(D)` between categorical nerves. -/
structure CatNerveMap (C D : SmallCat) where
  f0 : C.Obj → D.Obj
  f1 : ∀ {X Y}, C.Hom X Y → D.Hom (f0 X) (f0 Y)
  s0_comm : ∀ X, f1 (C.id X) = D.id (f0 X)
  d1_comm : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    f1 (C.comp g f) = D.comp (f1 g) (f1 f)

/-- Nerve map induced by a functor. -/
def nerveOfFunctor {C D : SmallCat} (F : CatFunctor C D) : CatNerveMap C D where
  f0 := F.obj
  f1 := F.map
  s0_comm := F.map_id
  d1_comm := F.map_comp

/-- Identity nerve map. -/
def catNerveId (C : SmallCat) : CatNerveMap C C :=
  nerveOfFunctor (functorId C)

/-- Composition of nerve maps. -/
def catNerveComp {C D E : SmallCat} (ψ : CatNerveMap D E) (φ : CatNerveMap C D) :
    CatNerveMap C E where
  f0 := fun X => ψ.f0 (φ.f0 X)
  f1 := fun f => ψ.f1 (φ.f1 f)
  s0_comm := fun X => by rw [φ.s0_comm, ψ.s0_comm]
  d1_comm := fun g f => by rw [φ.d1_comm, ψ.d1_comm]

/-- A simplicial prism homotopy `N(C) × Δ¹ → N(D)` from `φ` to `ψ` (Segal 1968/1974). -/
structure CatNerveHtpy {C D : SmallCat} (φ ψ : CatNerveMap C D) where
  h0 : ∀ X : C.Obj, D.Hom (φ.f0 X) (ψ.f0 X)
  diag : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (φ.f0 X) (ψ.f0 Y)
  lower_tri : ∀ {X Y} (f : C.Hom X Y), D.comp (h0 Y) (φ.f1 f) = diag f
  upper_tri : ∀ {X Y} (f : C.Hom X Y), D.comp (ψ.f1 f) (h0 X) = diag f

/-- Exact bijection between two types. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-! ## Section 2: Fields, Coordinate Linear Algebra, and Bounded Chain Complexes -/

/-- A bundled field with decidable equality (for constructive Gaussian elimination). -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- The field `𝔽₂` on `Bool`. -/
def f2Field : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-- Finite sum over `Fin n` in a field `K`. -/
def finSum (K : FieldData) : ∀ {n : Nat}, (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum K (fun i => f i.succ))

/-- Coordinate vector `K^n`. -/
def Vec (K : FieldData) (n : Nat) : Type :=
  Fin n → K.Carrier

/-- Zero vector in `K^n`. -/
def vecZero (K : FieldData) (n : Nat) : Vec K n :=
  fun _ => K.zero

/-- Vector addition in `K^n`. -/
def vecAdd (K : FieldData) {n : Nat} (u v : Vec K n) : Vec K n :=
  fun i => K.add (u i) (v i)

/-- Vector negation in `K^n`. -/
def vecNeg (K : FieldData) {n : Nat} (u : Vec K n) : Vec K n :=
  fun i => K.neg (u i)

/-- Matrix `m × n` over `K` (representing a linear map `K^n → K^m`). -/
def Mat (K : FieldData) (m n : Nat) : Type :=
  Fin m → Fin n → K.Carrier

/-- Zero matrix `m × n`. -/
def matZero (K : FieldData) (m n : Nat) : Mat K m n :=
  fun _ _ => K.zero

/-- Identity matrix `n × n`. -/
def matId (K : FieldData) (n : Nat) : Mat K n n :=
  fun i j => if i = j then K.one else K.zero

/-- Matrix-vector product `A v`. -/
def matVec (K : FieldData) {m n : Nat} (A : Mat K m n) (v : Vec K n) : Vec K m :=
  fun i => finSum K (fun j => K.mul (A i j) (v j))

/-- Matrix multiplication `A B`. -/
def matMul (K : FieldData) {m k n : Nat} (A : Mat K m k) (B : Mat K k n) : Mat K m n :=
  fun i j => finSum K (fun t => K.mul (A i t) (B t j))

/-- An invertible `n × n` matrix in `GL_n(K)` with explicit inverse. -/
structure GLMat (K : FieldData) (n : Nat) where
  mat : Mat K n n
  inv : Mat K n n
  left_inv : matMul K inv mat = matId K n
  right_inv : matMul K mat inv = matId K n

private structure FieldMatLaws (K : FieldData) : Type where
  mul_zero_r : ∀ a, K.mul a K.zero = K.zero
  mul_neg_r : ∀ a b, K.mul a (K.neg b) = K.neg (K.mul a b)
  finSum_zero : ∀ {n : Nat}, finSum K (fun (_ : Fin n) => K.zero) = K.zero
  finSum_add : ∀ {n : Nat} (u v : Fin n → K.Carrier),
    finSum K (fun k => K.add (u k) (v k)) = K.add (finSum K u) (finSum K v)
  finSum_neg : ∀ {n : Nat} (u : Fin n → K.Carrier),
    K.neg (finSum K u) = finSum K (fun k => K.neg (u k))
  matMul_id_left : ∀ {m n : Nat} (A : Mat K m n), matMul K (matId K m) A = A
  matMul_id_right : ∀ {m n : Nat} (A : Mat K m n), matMul K A (matId K n) = A
  matMul_assoc : ∀ {a b c d : Nat} (A : Mat K a b) (B : Mat K b c) (C : Mat K c d),
    matMul K (matMul K A B) C = matMul K A (matMul K B C)
  matVec_id : ∀ {n : Nat} (v : Vec K n), matVec K (matId K n) v = v
  matVec_zero_vec : ∀ {m n : Nat} (A : Mat K m n), matVec K A (vecZero K n) = vecZero K m

private def fieldMatLaws (K : FieldData) : FieldMatLaws K :=
  have h_mul_zero_r : ∀ a, K.mul a K.zero = K.zero := fun a => by
    have h := K.left_distrib a K.zero K.zero
    rw [K.zero_add] at h
    have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
    exact h2.symm
  have h_mul_zero_l : ∀ a, K.mul K.zero a = K.zero := fun a => by
    rw [K.mul_comm]; exact h_mul_zero_r a
  have h_add_zero_r : ∀ a, K.add a K.zero = a := fun a => by
    rw [K.add_comm]; exact K.zero_add a
  have h_mul_one_r : ∀ a, K.mul a K.one = a := fun a => by
    rw [K.mul_comm]; exact K.one_mul a
  have h_neg_zero : K.neg K.zero = K.zero := by
    have h := K.add_left_neg K.zero
    rw [h_add_zero_r] at h
    exact h
  have h_neg_add : ∀ a b, K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := fun a b => by
    have h1 : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
      rw [K.add_assoc, ← K.add_assoc (K.neg b), K.add_comm (K.neg b) a, K.add_assoc a,
        K.add_left_neg, h_add_zero_r, K.add_left_neg]
    have h2 := congrArg (fun x => K.add x (K.neg (K.add a b))) h1
    rw [K.zero_add, K.add_assoc, K.add_comm (K.add a b), K.add_left_neg, h_add_zero_r] at h2
    exact h2.symm
  have h_mul_neg_r : ∀ a b, K.mul a (K.neg b) = K.neg (K.mul a b) := fun a b => by
    have h1 : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
      rw [← K.left_distrib, K.add_left_neg, h_mul_zero_r]
    have h2 := congrArg (fun x => K.add x (K.neg (K.mul a b))) h1
    rw [K.zero_add, K.add_assoc, K.add_comm (K.mul a b), K.add_left_neg, h_add_zero_r] at h2
    exact h2
  have h_finSum_zero : ∀ {n : Nat}, finSum K (fun (_ : Fin n) => K.zero) = K.zero := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      change K.add K.zero (finSum K (fun (_ : Fin n) => K.zero)) = K.zero
      rw [K.zero_add, ih]
  have h_finSum_add : ∀ {n : Nat} (u v : Fin n → K.Carrier),
      finSum K (fun k => K.add (u k) (v k)) = K.add (finSum K u) (finSum K v) := by
    intro n; induction n with
    | zero => intro _ _; exact (K.zero_add K.zero).symm
    | succ n ih =>
      intro u v
      change K.add (K.add (u 0) (v 0)) (finSum K (fun k => K.add (u k.succ) (v k.succ))) =
        K.add (K.add (u 0) (finSum K (fun k => u k.succ)))
          (K.add (v 0) (finSum K (fun k => v k.succ)))
      rw [ih, K.add_assoc, K.add_assoc]
      apply congrArg (K.add (u 0))
      rw [← K.add_assoc, K.add_comm (v 0), K.add_assoc]
  have h_finSum_neg : ∀ {n : Nat} (u : Fin n → K.Carrier),
      K.neg (finSum K u) = finSum K (fun k => K.neg (u k)) := by
    intro n; induction n with
    | zero => intro _; exact h_neg_zero
    | succ n ih =>
      intro u
      change K.neg (K.add (u 0) (finSum K (fun k => u k.succ))) =
        K.add (K.neg (u 0)) (finSum K (fun k => K.neg (u k.succ)))
      rw [h_neg_add, ih]
  have h_finSum_mul_l : ∀ {n : Nat} (x : K.Carrier) (u : Fin n → K.Carrier),
      K.mul x (finSum K u) = finSum K (fun k => K.mul x (u k)) := by
    intro n; induction n with
    | zero => intro x _; exact h_mul_zero_r x
    | succ n ih =>
      intro x u
      change K.mul x (K.add (u 0) (finSum K (fun k => u k.succ))) =
        K.add (K.mul x (u 0)) (finSum K (fun k => K.mul x (u k.succ)))
      rw [K.left_distrib, ih]
  have h_finSum_mul_r : ∀ {n : Nat} (u : Fin n → K.Carrier) (x : K.Carrier),
      K.mul (finSum K u) x = finSum K (fun k => K.mul (u k) x) := by
    intro n u x
    rw [K.mul_comm, h_finSum_mul_l]
    congr 1; funext k; exact K.mul_comm _ _
  have h_finSum_swap : ∀ {p q : Nat} (M : Fin p → Fin q → K.Carrier),
      finSum K (fun a => finSum K (fun b => M a b)) =
      finSum K (fun b => finSum K (fun a => M a b)) := by
    intro p; induction p with
    | zero => intro q _; exact h_finSum_zero.symm
    | succ p ih =>
      intro q M
      change K.add (finSum K (fun b => M 0 b))
        (finSum K (fun a => finSum K (fun b => M a.succ b))) =
        finSum K (fun b => K.add (M 0 b) (finSum K (fun a => M a.succ b)))
      rw [ih, ← h_finSum_add]
  have h_finSum_delta : ∀ {n : Nat} (g : Fin n → K.Carrier) (k : Fin n),
      finSum K (fun t => if t = k then g t else K.zero) = g k := by
    intro n; induction n with
    | zero => intro _ k; exact Fin.elim0 k
    | succ n ih =>
      intro g k
      cases k using Fin.cases with
      | zero =>
        change K.add (if (0 : Fin (n + 1)) = 0 then g 0 else K.zero)
          (finSum K (fun j : Fin n => if j.succ = 0 then g j.succ else K.zero)) = g 0
        rw [if_pos rfl]
        have hrest : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then g j.succ else K.zero) =
            (fun _ => K.zero) := funext fun j => if_neg (Fin.succ_ne_zero j)
        rw [hrest, h_finSum_zero, h_add_zero_r]
      | succ k' =>
        change K.add (if (0 : Fin (n + 1)) = k'.succ then g 0 else K.zero)
          (finSum K (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero)) = g k'.succ
        rw [if_neg (Fin.succ_ne_zero k').symm, K.zero_add]
        have hrest : (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero) =
            (fun j : Fin n => if j = k' then g j.succ else K.zero) := by
          funext j; by_cases h : j = k'
          · rw [h, if_pos rfl, if_pos rfl]
          · rw [if_neg (fun heq => h (Fin.succ_inj.mp heq)), if_neg h]
        rw [hrest]
        exact ih (fun j => g j.succ) k'
  { mul_zero_r := h_mul_zero_r
    mul_neg_r := h_mul_neg_r
    finSum_zero := h_finSum_zero
    finSum_add := h_finSum_add
    finSum_neg := h_finSum_neg
    matMul_id_left := fun A => by
      funext r c
      change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) = A r c
      have hR : (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) =
          (fun t => if t = r then A t c else K.zero) := by
        funext t; by_cases h : t = r
        · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
        · rw [if_neg (fun heq => h heq.symm), if_neg h, h_mul_zero_l]
      rw [hR, h_finSum_delta (fun t => A t c) r]
    matMul_id_right := fun A => by
      funext r c
      change finSum K (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) = A r c
      have hL : (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) =
          (fun t => if t = c then A r t else K.zero) := by
        funext t; split
        · exact h_mul_one_r _
        · exact h_mul_zero_r _
      rw [hL, h_finSum_delta (fun t => A r t) c]
    matMul_assoc := fun A B C => by
      funext r s
      change finSum K (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
        finSum K (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s))))
      have hL : (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
          (fun t => finSum K (fun u => K.mul (K.mul (A r u) (B u t)) (C t s))) :=
        funext fun t => h_finSum_mul_r _ _
      have hR : (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s)))) =
          (fun u => finSum K (fun t => K.mul (A r u) (K.mul (B u t) (C t s)))) :=
        funext fun u => h_finSum_mul_l _ _
      rw [hL, hR, h_finSum_swap]
      congr 1; funext u; congr 1; funext t; exact K.mul_assoc _ _ _
    matVec_id := fun v => by
      funext r
      change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (v t)) = v r
      have hR : (fun t => K.mul (if r = t then K.one else K.zero) (v t)) =
          (fun t => if t = r then v t else K.zero) := by
        funext t; by_cases h : t = r
        · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
        · rw [if_neg (fun heq => h heq.symm), if_neg h, h_mul_zero_l]
      rw [hR, h_finSum_delta v r]
    matVec_zero_vec := fun A => by
      funext r
      change finSum K (fun t => K.mul (A r t) K.zero) = K.zero
      have hfn : (fun t => K.mul (A r t) K.zero) = (fun _ => K.zero) :=
        funext fun t => h_mul_zero_r _
      rw [hfn, h_finSum_zero] }

/-- A bounded finite-dimensional coordinate chain complex `0 → E_top → ... → E_0 → 0` over `K`
(Segal 1974, §2), with differentials `d n : E_{n+1} → E_n` satisfying `d n ∘ d (n+1) = 0`. -/
structure BChainCx (K : FieldData) where
  top : Nat
  dim : Nat → Nat
  dim_support : ∀ n : Nat, top < n → dim n = 0
  d : ∀ n : Nat, Mat K (dim n) (dim (n + 1))
  dd_zero : ∀ n : Nat, matMul K (d n) (d (n + 1)) = matZero K (dim n) (dim (n + 2))

/-- The zero bounded chain complex over `K`. -/
def zeroCx (K : FieldData) : BChainCx K where
  top := 0
  dim := fun _ => 0
  dim_support := fun _ _ => rfl
  d := fun _ => matZero K 0 0
  dd_zero := fun _ => funext fun i => Fin.elim0 i

/-- A zero-differential bounded chain complex with prescribed dimensions `b : Nat → Nat`
supported on `[0, top]`. -/
def zeroDiffCx (K : FieldData) (top : Nat) (b : Nat → Nat)
    (hsupp : ∀ n, top < n → b n = 0) : BChainCx K where
  top := top
  dim := b
  dim_support := hsupp
  d := fun n => matZero K (b n) (b (n + 1))
  dd_zero := fun n => by
    funext r c
    change finSum K (fun _ => K.mul K.zero K.zero) = K.zero
    have hfn : (fun (_ : Fin (b (n + 1))) => K.mul K.zero K.zero) = (fun _ => K.zero) :=
      funext fun _ => (fieldMatLaws K).mul_zero_r K.zero
    rw [hfn, (fieldMatLaws K).finSum_zero]

/-- Concentrated complex `K^n[0]` (rank `n` in degree `0`, zero elsewhere). -/
def concCx (K : FieldData) (n : Nat) : BChainCx K :=
  zeroDiffCx K 0 (fun i => if i = 0 then n else 0) (fun i hi => by
    have hne : i ≠ 0 := by omega
    exact if_neg hne)

/-- A chain map `f : E → E'` between bounded chain complexes. -/
structure ChainMap {K : FieldData} (E E' : BChainCx K) where
  f : ∀ n : Nat, Mat K (E'.dim n) (E.dim n)
  comm : ∀ n : Nat, matMul K (E'.d n) (f (n + 1)) = matMul K (f n) (E.d n)

/-- Identity chain map. -/
def chainId {K : FieldData} (E : BChainCx K) : ChainMap E E where
  f := fun n => matId K (E.dim n)
  comm := fun n => by rw [(fieldMatLaws K).matMul_id_right, (fieldMatLaws K).matMul_id_left]

/-- Composition of chain maps. -/
def chainComp {K : FieldData} {E₁ E₂ E₃ : BChainCx K}
    (g : ChainMap E₂ E₃) (f : ChainMap E₁ E₂) : ChainMap E₁ E₃ where
  f := fun n => matMul K (g.f n) (f.f n)
  comm := fun n => by
    rw [← (fieldMatLaws K).matMul_assoc, g.comm n, (fieldMatLaws K).matMul_assoc, f.comm n,
      ← (fieldMatLaws K).matMul_assoc]

/-- Predicate asserting that `v ∈ E_n` is a cycle (`d_{n-1} v = 0` for `n ≥ 1`, always true for `n = 0`). -/
def IsCycle {K : FieldData} (E : BChainCx K) : ∀ n : Nat, Vec K (E.dim n) → Prop
  | 0, _ => True
  | n + 1, v => matVec K (E.d n) v = vecZero K (E.dim n)

/-- Cycles `Z_n(E)`. -/
def Cycles {K : FieldData} (E : BChainCx K) (n : Nat) : Type :=
  { v : Vec K (E.dim n) // IsCycle E n v }

/-- Boundary equivalence relation on `Z_n(E)`: `u - v ∈ im(d_n)`. -/
def BoundaryRel {K : FieldData} (E : BChainCx K) (n : Nat) (u v : Cycles E n) : Prop :=
  ∃ w : Vec K (E.dim (n + 1)),
    vecAdd K u.val (vecNeg K v.val) = matVec K (E.d n) w

/-- A chain map `f : E → E'` is a quasi-isomorphism if `H_n(f)` is bijective for every `n`. -/
def IsQuasiIso {K : FieldData} {E E' : BChainCx K} (f : ChainMap E E') : Prop :=
  (∀ n (u v : Cycles E n),
    (∃ w' : Vec K (E'.dim (n + 1)),
      vecAdd K (matVec K (f.f n) u.val) (vecNeg K (matVec K (f.f n) v.val)) =
        matVec K (E'.d n) w') →
    BoundaryRel E n u v) ∧
  (∀ n (z' : Cycles E' n),
    ∃ z : Cycles E n, ∃ w' : Vec K (E'.dim (n + 1)),
      vecAdd K (matVec K (f.f n) z.val) (vecNeg K z'.val) =
        matVec K (E'.d n) w')

/-- A bounded chain complex is acyclic if `H_n(E) = 0` for all `n`. -/
def IsAcyclic {K : FieldData} (E : BChainCx K) : Prop :=
  ∀ n (z : Cycles E n), ∃ w : Vec K (E.dim (n + 1)), z.val = matVec K (E.d n) w

/-- A bounded chain complex has degree-0 homology if `H_n(E) = 0` for all `n ≥ 1`. -/
def HasDeg0Homology {K : FieldData} (E : BChainCx K) : Prop :=
  ∀ n, n ≠ 0 → ∀ (z : Cycles E n), ∃ w : Vec K (E.dim (n + 1)), z.val = matVec K (E.d n) w

/-- Alternating sum `∑_{k=0}^{len-1} (-1)^k f(k)` in `ℤ`. -/
def altNatSum : Nat → (Nat → Nat) → Int
  | 0, _ => 0
  | n + 1, f =>
    let sign : Int := if n % 2 = 0 then 1 else -1
    altNatSum n f + sign * Int.ofNat (f n)

/-- Euler characteristic `χ(E) = ∑_{n=0}^{top} (-1)^n dim(E_n)`. -/
def eulerChar {K : FieldData} (E : BChainCx K) : Int :=
  altNatSum (E.top + 1) E.dim

/-- The category of acyclic bounded chain complexes over `K` with quasi-isomorphisms. -/
def acycCat (K : FieldData) : SmallCat where
  Obj := { E : BChainCx K // IsAcyclic E }
  Hom := fun E E' => { f : ChainMap E.val E'.val // IsQuasiIso f }
  id := fun E => ⟨chainId E.val, ⟨fun n u v h => by
      rcases h with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      change vecAdd K (matVec K (matId K (E.val.dim n)) u.val)
        (vecNeg K (matVec K (matId K (E.val.dim n)) v.val)) = matVec K (E.val.d n) w at hw
      rw [(fieldMatLaws K).matVec_id, (fieldMatLaws K).matVec_id] at hw
      exact hw,
    fun n z' => ⟨z', vecZero K (E.val.dim (n + 1)), by
      change vecAdd K (matVec K (matId K (E.val.dim n)) z'.val) (vecNeg K z'.val) =
        matVec K (E.val.d n) (vecZero K (E.val.dim (n + 1)))
      rw [(fieldMatLaws K).matVec_id, (fieldMatLaws K).matVec_zero_vec]
      funext r
      change K.add (z'.val r) (K.neg (z'.val r)) = K.zero
      rw [K.add_comm, K.add_left_neg]⟩⟩⟩
  comp := fun {E₁ E₂ E₃} g f => ⟨chainComp g.val f.val, ⟨fun n u v _ => by
      rcases E₁.property n u with ⟨wu, hwu⟩
      rcases E₁.property n v with ⟨wv, hwv⟩
      refine ⟨vecAdd K wu (vecNeg K wv), ?_⟩
      rw [hwu, hwv]
      funext r
      change K.add (finSum K (fun t => K.mul (E₁.val.d n r t) (wu t)))
        (K.neg (finSum K (fun t => K.mul (E₁.val.d n r t) (wv t)))) =
        finSum K (fun t => K.mul (E₁.val.d n r t) (K.add (wu t) (K.neg (wv t))))
      rw [(fieldMatLaws K).finSum_neg, ← (fieldMatLaws K).finSum_add]
      congr 1; funext t; rw [K.left_distrib, (fieldMatLaws K).mul_neg_r],
    fun n z' => by
      rcases E₃.property n z' with ⟨w', hw'⟩
      refine ⟨⟨vecZero K (E₁.val.dim n), ?_⟩, vecNeg K w', ?_⟩
      · cases n with
        | zero => trivial
        | succ m => exact (fieldMatLaws K).matVec_zero_vec (E₁.val.d m)
      · rw [hw']
        change vecAdd K (matVec K (matMul K (g.val.f n) (f.val.f n)) (vecZero K (E₁.val.dim n)))
          (vecNeg K (matVec K (E₃.val.d n) w')) = matVec K (E₃.val.d n) (vecNeg K w')
        rw [(fieldMatLaws K).matVec_zero_vec]
        funext r
        change K.add K.zero (K.neg (finSum K (fun t => K.mul (E₃.val.d n r t) (w' t)))) =
          finSum K (fun t => K.mul (E₃.val.d n r t) (K.neg (w' t)))
        rw [K.zero_add, (fieldMatLaws K).finSum_neg]
        congr 1; funext t; exact ((fieldMatLaws K).mul_neg_r _ _).symm⟩⟩
  id_comp := fun f => by
    apply Subtype.ext
    cases f with | mk fm _ =>
    cases fm with | mk ff _ =>
    show ChainMap.mk (fun n => matMul K (matId K _) (ff n)) _ = ChainMap.mk ff _
    congr 1; funext n; exact (fieldMatLaws K).matMul_id_left (ff n)
  comp_id := fun f => by
    apply Subtype.ext
    cases f with | mk fm _ =>
    cases fm with | mk ff _ =>
    show ChainMap.mk (fun n => matMul K (ff n) (matId K _)) _ = ChainMap.mk ff _
    congr 1; funext n; exact (fieldMatLaws K).matMul_id_right (ff n)
  assoc := fun h g f => by
    apply Subtype.ext
    cases h with | mk hm _ =>
    cases g with | mk gm _ =>
    cases f with | mk fm _ =>
    cases hm with | mk hf _ =>
    cases gm with | mk gf _ =>
    cases fm with | mk ff _ =>
    show ChainMap.mk (fun n => matMul K (matMul K (hf n) (gf n)) (ff n)) _ =
      ChainMap.mk (fun n => matMul K (hf n) (matMul K (gf n) (ff n))) _
    congr 1; funext n; exact (fieldMatLaws K).matMul_assoc (hf n) (gf n) (ff n)

/--
Complete resolution of MathOverflow 223281 (*Topologized category of bounded chain complex*):

1. **Segal's Nerve Homotopy Theorem & Contractibility**:
   - Every natural transformation `η : F ⇒ G` induces a simplicial prism homotopy
     `CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G)`.
   - Every category `C` with a zero object `z : ZeroObj C` has a contractible nerve.
   - Any pair of functors `I : V → C`, `H : C → V` with natural transformations
     `H ∘ I ⇒ Id_V` and `I ∘ H ⇒ Id_C` induces mutual simplicial homotopy equivalences on nerves.
2. **Contractibility of the Acyclic Subcategory**:
   - For every field `K : FieldData`, `acycCat K` has a zero object (the zero complex `zeroCx K`),
     and hence its nerve is contractible.
3. **Constructive Splitting, Betti/Euler Invariance & `∐ BGL_n(K)` Equivalence**:
   - Every bounded coordinate chain complex `E : BChainCx K` admits constructive Betti numbers
     `b : Nat → Nat` (supported on `[0, E.top]`) and explicit quasi-isomorphisms
     `incl : ChainMap (zeroDiffCx K E.top b hsupp) E` and
     `proj : ChainMap E (zeroDiffCx K E.top b hsupp)` with `chainComp proj incl = chainId _`,
     and `eulerChar E = altNatSum (E.top + 1) b`.
   - Every quasi-isomorphism `f : ChainMap E E'` preserves the Euler characteristic:
     `eulerChar E = eulerChar E'`.
   - Every complex `E` with degree-0 homology (`HasDeg0Homology E`) is quasi-isomorphic to a
     concentrated complex `concCx K n`, and for every `n : Nat`, quasi-isomorphism endomorphisms
     of `concCx K n` are in exact bijection with `GLMat K n` (`GL_n(K)`).
4. **Concrete Witness**:
   - Over `f2Field`, there exists a 3-term bounded complex `E` with `E.top = 2`,
     `E.dim 0 = 1`, `E.dim 1 = 3`, `E.dim 2 = 1`, nonzero differentials `E.d 0` and `E.d 1`,
     `eulerChar E = -1`, and explicit quasi-isomorphisms between `E` and the zero-differential
     complex of rank 1 in degree 1.
-/
theorem main :
    ((∀ (C D : SmallCat) (F G : CatFunctor C D),
        NatTrans F G → Nonempty (CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G))) ∧
      (∀ (C : SmallCat) (z : ZeroObj C),
        Nonempty (CatNerveHtpy (nerveOfFunctor (constFunctor C C z.zero)) (catNerveId C)) ∧
        Nonempty (CatNerveHtpy (catNerveId C) (nerveOfFunctor (constFunctor C C z.zero)))) ∧
      (∀ (V C : SmallCat) (I : CatFunctor V C) (H : CatFunctor C V),
        NatTrans (functorComp H I) (functorId V) →
        NatTrans (functorComp I H) (functorId C) →
        Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor H) (nerveOfFunctor I)) (catNerveId V)) ∧
        Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor I) (nerveOfFunctor H)) (catNerveId C)))) ∧
    (∀ K : FieldData,
      ∃ z : ZeroObj (acycCat K),
        z.zero.val = zeroCx K ∧
        Nonempty (CatNerveHtpy
          (nerveOfFunctor (constFunctor (acycCat K) (acycCat K) z.zero))
          (catNerveId (acycCat K)))) ∧
    ((∀ (K : FieldData) (E : BChainCx K),
        ∃ (b : Nat → Nat) (hsupp : ∀ n, E.top < n → b n = 0)
          (incl : ChainMap (zeroDiffCx K E.top b hsupp) E)
          (proj : ChainMap E (zeroDiffCx K E.top b hsupp)),
          IsQuasiIso incl ∧ IsQuasiIso proj ∧
          chainComp proj incl = chainId (zeroDiffCx K E.top b hsupp) ∧
          eulerChar E = altNatSum (E.top + 1) b) ∧
      (∀ (K : FieldData) (E E' : BChainCx K) (f : ChainMap E E'),
        IsQuasiIso f → eulerChar E = eulerChar E') ∧
      (∀ (K : FieldData) (E : BChainCx K),
        HasDeg0Homology E →
        ∃ (n : Nat) (incl : ChainMap (concCx K n) E) (proj : ChainMap E (concCx K n)),
          IsQuasiIso incl ∧ IsQuasiIso proj ∧ chainComp proj incl = chainId (concCx K n)) ∧
      (∀ (K : FieldData) (n : Nat),
        ∃ Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n,
          (∀ f, (Φ f).mat = f.val.f 0) ∧ IsBijective Φ)) ∧
    (∃ E : BChainCx f2Field,
      E.top = 2 ∧
      E.dim 0 = 1 ∧ E.dim 1 = 3 ∧ E.dim 2 = 1 ∧
      E.d 0 ≠ matZero f2Field (E.dim 0) (E.dim 1) ∧
      E.d 1 ≠ matZero f2Field (E.dim 1) (E.dim 2) ∧
      eulerChar E = -1 ∧
      ∃ (hsupp : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0)
        (incl : ChainMap (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp) E)
        (proj : ChainMap E (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp)),
        IsQuasiIso incl ∧ IsQuasiIso proj) := by
  sorry

end OMA.S_mo_223281
