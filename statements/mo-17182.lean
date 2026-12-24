import Mathlib.Init

/-!
# MathOverflow 17182: Is an irreducible holomorphic symplectic manifold a simple Lie algebra?

The shifted tangent bundle `L = T_X[-1]` of a compact holomorphic symplectic (hyper-Kähler)
manifold `X` carries the structure of a quadratic Lie algebra in the derived category `D^b(X)`:
the shifted Atiyah class `S^2 T_X → T_X[1]` supplies the Lie bracket `Λ^2 L → L` (with the
Bianchi identity becoming the graded Jacobi identity), and the holomorphic symplectic 2-form
`σ : Λ^2 T_X → O_X` becomes a non-degenerate invariant symmetric bilinear form on `L`.

Bruce Westbury (MO 17182) asked whether `L = T_X[-1]` for an irreducible holomorphic symplectic
manifold `X` satisfies Vogel's criteria for a simple Lie algebra in a symmetric monoidal category:
1. Scalar endomorphisms: `Ext*_X(O_X, O_X) → Ext*_X(T_X, T_X)` is an isomorphism.
2. One-dimensional bracket space: `RHom_X(Λ^2(T_X[-1]), T_X[-1]) = Ext^1_X(S^2 T_X, T_X)` is
   one-dimensional.

The answer is **NO** (Beauville, Damien Calaque):
- For any symplectic vector space `(V, σ)` over a field `K` with `char(K) ≠ 2`, the symplectic
  isomorphism `σ^♭ : V ≃ V*` induces a canonical direct-sum splitting
  `End_K(V) ≃ Λ^2(V*) ⊕ S^2(V*)`, under which `id_V` corresponds to `(σ, 0)`.
- For `char(K) ≠ 2, 3`, `σ^♭` likewise embeds the totally symmetric cubic forms `S^3(V*)` as a
  canonical direct summand of `Hom_K(S^2 V, V)`, and a symmetric bracket `α : S^2 V → V` is
  `σ`-invariant if and only if `(u, v, w) ↦ σ(α(u, v), w)` lies in `S^3(V*)`.
- In contrast, the ordinary 3-dimensional simple quadratic Lie algebra `sl_2(K)` satisfies both
  of Vogel's simplicity criteria (`dim End_{sl_2}(sl_2) = 1` and `dim Hom_{sl_2}(Λ^2 sl_2, sl_2) = 1`).
- For the irreducible holomorphic symplectic 4-fold `X = Hilb^2(K3)`, the Beauville-Göttsche
  Hodge decomposition `H*(Hilb^2(K3)) = S^2(H*(K3)) ⊕ H*(K3)[-1, -1]` yields
  `h^{0,0} = h^{0,2} = h^{0,4} = 1`, `h^{2,0} = 1`, and `h^{2,2} = 232`.
- Consequently, `Ω^2_X ↪ End(T_X)` forces `dim Ext^2_X(T_X, T_X) ≥ h^{2,2}(X) = 232 > 1 =
  dim Ext^2_X(O_X, O_X)`, refuting Vogel's first criterion; and whenever `dim H^1(X, S^3 T_X) ≥ 2`
  (e.g. `232` for a K3 surface), `S^3(Ω^1_X) ↪ Hom(S^2 T_X, T_X)` forces
  `dim Ext^1_X(S^2 T_X, T_X) ≥ 2 > 1`, refuting Vogel's second criterion.
-/

namespace OMA.S_mo_17182

/-- A commutative field with decidable equality and `2 ≠ 0`, `3 ≠ 0`. -/
structure FieldCharNe23 where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  decEq : DecidableEq carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  two_ne_zero : add one one ≠ zero
  three_ne_zero : add (add one one) one ≠ zero

/-- Standard `n`-dimensional coordinate vector space `K^n`. -/
abbrev Vec (K : FieldCharNe23) (n : Nat) : Type :=
  Fin n → K.carrier

/-- Vector addition in `K^n`. -/
def vecAdd (K : FieldCharNe23) {n : Nat} (u v : Vec K n) : Vec K n :=
  fun i => K.add (u i) (v i)

/-- Scalar multiplication in `K^n`. -/
def vecSmul (K : FieldCharNe23) {n : Nat} (c : K.carrier) (u : Vec K n) : Vec K n :=
  fun i => K.mul c (u i)

/-- `K`-linear map `K^m → K^n`. -/
structure LinMap (K : FieldCharNe23) (m n : Nat) where
  toFun : Vec K m → Vec K n
  map_add : ∀ u v, toFun (vecAdd K u v) = vecAdd K (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (vecSmul K c u) = vecSmul K c (toFun u)

/-- `K`-linear isomorphism `K^m ≃ K^n`. -/
structure LinEquiv (K : FieldCharNe23) (m n : Nat) where
  toMap : LinMap K m n
  invMap : LinMap K n m
  left_inv : ∀ u, invMap.toFun (toMap.toFun u) = u
  right_inv : ∀ v, toMap.toFun (invMap.toFun v) = v

/-- A split `K`-linear injection `K^m ↪ K^n` (identifying `K^m` as a direct summand of `K^n`). -/
structure LinSplitInj (K : FieldCharNe23) (m n : Nat) where
  incl : LinMap K m n
  retr : LinMap K n m
  retr_incl : ∀ u, retr.toFun (incl.toFun u) = u

/-- Bilinear form on `K^n`. -/
structure BilinForm (K : FieldCharNe23) (n : Nat) where
  eval : Vec K n → Vec K n → K.carrier
  add_left : ∀ u₁ u₂ v, eval (vecAdd K u₁ u₂) v = K.add (eval u₁ v) (eval u₂ v)
  smul_left : ∀ c u v, eval (vecSmul K c u) v = K.mul c (eval u v)
  add_right : ∀ u v₁ v₂, eval u (vecAdd K v₁ v₂) = K.add (eval u v₁) (eval u v₂)
  smul_right : ∀ c u v, eval u (vecSmul K c v) = K.mul c (eval u v)

/-- Symplectic vector space `(K^n, σ)`: alternating and non-degenerate bilinear form.
Non-degeneracy is witnessed by the explicit dualization inverse `sharp` satisfying
`σ(u, sharp α) = α(u)` for every linear functional `α : K^n → K`. -/
structure SymplecticSpace (K : FieldCharNe23) (n : Nat) where
  form : BilinForm K n
  alt : ∀ u, form.eval u u = K.zero
  sharp : (Vec K n → K.carrier) → Vec K n
  form_sharp : ∀ (α : Vec K n → K.carrier),
    (∀ u v, α (vecAdd K u v) = K.add (α u) (α v)) →
    (∀ c u, α (vecSmul K c u) = K.mul c (α u)) →
    ∀ u, form.eval u (sharp α) = α u
  sharp_unique : ∀ v w, (∀ u, form.eval u v = form.eval u w) → v = w

/-- Alternating (skew-symmetric) bilinear forms `Λ^2((K^n)*)`. -/
structure Alt2Form (K : FieldCharNe23) (n : Nat) where
  toBilin : BilinForm K n
  isAlt : ∀ u v, toBilin.eval u v = K.neg (toBilin.eval v u)

/-- Symmetric bilinear forms `S^2((K^n)*)`. -/
structure Sym2Form (K : FieldCharNe23) (n : Nat) where
  toBilin : BilinForm K n
  isSym : ∀ u v, toBilin.eval u v = toBilin.eval v u

/-- Symmetric bilinear maps `S^2(K^n) → K^n` (modeling the Atiyah class `S^2 T_X → T_X[1]`). -/
structure Sym2ToVec (K : FieldCharNe23) (n : Nat) where
  eval : Vec K n → Vec K n → Vec K n
  add_left : ∀ u₁ u₂ v, eval (vecAdd K u₁ u₂) v = vecAdd K (eval u₁ v) (eval u₂ v)
  smul_left : ∀ c u v, eval (vecSmul K c u) v = vecSmul K c (eval u v)
  sym : ∀ u v, eval u v = eval v u

/-- Totally symmetric trilinear forms `S^3((K^n)*)`. -/
structure Sym3Form (K : FieldCharNe23) (n : Nat) where
  eval : Vec K n → Vec K n → Vec K n → K.carrier
  add_first : ∀ u₁ u₂ v w, eval (vecAdd K u₁ u₂) v w = K.add (eval u₁ v w) (eval u₂ v w)
  smul_first : ∀ c u v w, eval (vecSmul K c u) v w = K.mul c (eval u v w)
  sym12 : ∀ u v w, eval u v w = eval v u w
  sym23 : ∀ u v w, eval u v w = eval u w v

/-- The identity linear map on `K^n`. -/
def linId (K : FieldCharNe23) (n : Nat) : LinMap K n n where
  toFun := fun u => u
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- The zero symmetric bilinear form on `K^n`. -/
def zeroSym2Form (K : FieldCharNe23) (n : Nat) : Sym2Form K n where
  toBilin := {
    eval := fun _ _ => K.zero
    add_left := fun _ _ _ => (K.zero_add K.zero).symm
    smul_left := fun c _ _ => by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
      exact h2.symm
    add_right := fun _ _ _ => (K.zero_add K.zero).symm
    smul_right := fun c _ _ => by
      have h : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
      exact h2.symm
  }
  isSym := fun _ _ => rfl

/-- Symplectic endomorphism splitting `End_K(V) ≃ Λ^2(V*) ⊕ S^2(V*)`,
witnessing that `Ω^2_X = Λ^2(T_X*)` is a canonical direct summand of `End(T_X)` and that
`id_V` corresponds to `(σ, 0)`. -/
def HasSymplecticEndSplitting (K : FieldCharNe23) (n : Nat) (S : SymplecticSpace K n) : Prop :=
  ∃ (toAlt : LinMap K n n → Alt2Form K n)
    (toSym : LinMap K n n → Sym2Form K n)
    (fromPair : Alt2Form K n → Sym2Form K n → LinMap K n n),
    (∀ f, fromPair (toAlt f) (toSym f) = f) ∧
    (∀ A B, toAlt (fromPair A B) = A) ∧
    (∀ A B, toSym (fromPair A B) = B) ∧
    (∀ u v, (toAlt (linId K n)).toBilin.eval u v = S.form.eval u v) ∧
    (toSym (linId K n) = zeroSym2Form K n)

/-- Canonical direct-summand embedding `S^3(V*) ↪ Hom_K(S^2 V, V)` induced by `σ`,
together with the `σ`-invariance criterion for symmetric brackets `α : S^2 V → V`. -/
def HasCubicSymmetrySplitting (K : FieldCharNe23) (n : Nat) (S : SymplecticSpace K n) : Prop :=
  ∃ (incl : Sym3Form K n → Sym2ToVec K n)
    (proj : Sym2ToVec K n → Sym3Form K n),
    (∀ C, proj (incl C) = C) ∧
    (∀ α : Sym2ToVec K n,
      (∀ u v w, S.form.eval (α.eval u v) w = S.form.eval (α.eval u w) v) ↔
      (∀ u v w, (proj α).eval u v w = S.form.eval (α.eval u v) w))

/-- A quadratic Lie algebra `(K^n, [-,-], ⟨-,-⟩)` over `K`. -/
structure QuadraticLieAlg (K : FieldCharNe23) (n : Nat) where
  br : Vec K n → Vec K n → Vec K n
  br_add_left : ∀ u₁ u₂ v, br (vecAdd K u₁ u₂) v = vecAdd K (br u₁ v) (br u₂ v)
  br_smul_left : ∀ c u v, br (vecSmul K c u) v = vecSmul K c (br u v)
  br_add_right : ∀ u v₁ v₂, br u (vecAdd K v₁ v₂) = vecAdd K (br u v₁) (br u v₂)
  br_smul_right : ∀ c u v, br u (vecSmul K c v) = vecSmul K c (br u v)
  br_alt : ∀ u, br u u = fun _ => K.zero
  jacobi : ∀ u v w,
    vecAdd K (vecAdd K (br (br u v) w) (br (br v w) u)) (br (br w u) v) = fun _ => K.zero
  form : BilinForm K n
  form_sym : ∀ u v, form.eval u v = form.eval v u
  form_nondeg : ∀ u, (∀ v, form.eval u v = K.zero) → u = fun _ => K.zero
  form_inv : ∀ u v w, form.eval (br u v) w = form.eval u (br v w)

/-- An `L`-equivariant endomorphism `f : L → L` of a quadratic Lie algebra `L`. -/
def IsLieEnd {K : FieldCharNe23} {n : Nat} (L : QuadraticLieAlg K n) (f : LinMap K n n) : Prop :=
  ∀ x y, f.toFun (L.br x y) = L.br x (f.toFun y)

/-- Vogel's first simplicity criterion for a quadratic Lie algebra `L`:
every `L`-equivariant endomorphism is a scalar multiple of the identity. -/
def VogelSimple1 {K : FieldCharNe23} {n : Nat} (L : QuadraticLieAlg K n) : Prop :=
  ∀ f : LinMap K n n, IsLieEnd L f → ∃ c : K.carrier, ∀ x, f.toFun x = vecSmul K c x

/-- An `L`-equivariant alternating bilinear map `φ : Λ^2 L → L`. -/
structure LieAlt2Map {K : FieldCharNe23} {n : Nat} (L : QuadraticLieAlg K n) where
  eval : Vec K n → Vec K n → Vec K n
  add_left : ∀ u₁ u₂ v, eval (vecAdd K u₁ u₂) v = vecAdd K (eval u₁ v) (eval u₂ v)
  smul_left : ∀ c u v, eval (vecSmul K c u) v = vecSmul K c (eval u v)
  add_right : ∀ u v₁ v₂, eval u (vecAdd K v₁ v₂) = vecAdd K (eval u v₁) (eval u v₂)
  smul_right : ∀ c u v, eval u (vecSmul K c v) = vecSmul K c (eval u v)
  alt : ∀ u, eval u u = fun _ => K.zero
  equivariant : ∀ x y z,
    L.br x (eval y z) = vecAdd K (eval (L.br x y) z) (eval y (L.br x z))

/-- Vogel's second simplicity criterion for a quadratic Lie algebra `L`:
every `L`-equivariant map `Λ^2 L → L` is a scalar multiple of the Lie bracket. -/
def VogelSimple2 {K : FieldCharNe23} {n : Nat} (L : QuadraticLieAlg K n) : Prop :=
  ∀ φ : LieAlt2Map L, ∃ c : K.carrier, ∀ x y, φ.eval x y = vecSmul K c (L.br x y)

/-- Explicit 3-dimensional simple quadratic Lie algebra `sl_2(K)` with basis `(h, e, f)`,
bracket `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`, and normalized trace form
`⟨(a₁, b₁, c₁), (a₂, b₂, c₂)⟩ = 2 a₁ a₂ + b₁ c₂ + c₁ b₂`. -/
def sl2Bracket (K : FieldCharNe23) (u v : Vec K 3) : Vec K 3 :=
  let a1 := u ⟨0, by decide⟩; let b1 := u ⟨1, by decide⟩; let c1 := u ⟨2, by decide⟩
  let a2 := v ⟨0, by decide⟩; let b2 := v ⟨1, by decide⟩; let c2 := v ⟨2, by decide⟩
  let two := K.add K.one K.one
  fun i => match i.val with
    | 0 => K.add (K.mul b1 c2) (K.neg (K.mul c1 b2))
    | 1 => K.mul two (K.add (K.mul a1 b2) (K.neg (K.mul b1 a2)))
    | _ => K.mul two (K.add (K.mul c1 a2) (K.neg (K.mul a1 c2)))

/-- Normalized trace form on `sl_2(K)`. -/
def sl2FormEval (K : FieldCharNe23) (u v : Vec K 3) : K.carrier :=
  let a1 := u ⟨0, by decide⟩; let b1 := u ⟨1, by decide⟩; let c1 := u ⟨2, by decide⟩
  let a2 := v ⟨0, by decide⟩; let b2 := v ⟨1, by decide⟩; let c2 := v ⟨2, by decide⟩
  let two := K.add K.one K.one
  K.add (K.mul two (K.mul a1 a2)) (K.add (K.mul b1 c2) (K.mul c1 b2))

/-- A bigraded Hodge diamond `h^{p, q}` of finite dimensions. -/
structure HodgeBasis where
  dim : Nat → Nat → Nat

/-- The Hodge diamond of a K3 surface: `h^{0,0} = h^{2,0} = h^{0,2} = h^{2,2} = 1`,
`h^{1,1} = 20`, and all other `h^{p,q} = 0`. -/
def K3Hodge : HodgeBasis where
  dim p q :=
    match p, q with
    | 0, 0 => 1
    | 2, 0 => 1
    | 1, 1 => 20
    | 0, 2 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- Symmetric square `S^2(H)` of a bigraded Hodge vector space concentrated in even total degrees:
at bidegree `(p, q)`, sums `H^{p₁, q₁} ⊗ H^{p₂, q₂}` over strictly ordered bidegree pairs
`(p₁, q₁) < (p₂, q₂)` with `p₁ + p₂ = p, q₁ + q₂ = q`, plus `Sym^2(H^{p/2, q/2})` when
`p` and `q` are both even. -/
def sym2Hodge (H : HodgeBasis) : HodgeBasis where
  dim p q :=
    natSum (p + 1) fun p1 =>
      natSum (q + 1) fun q1 =>
        let p2 := p - p1
        let q2 := q - q1
        if p1 < p2 ∨ (p1 = p2 ∧ q1 < q2) then
          H.dim p1 q1 * H.dim p2 q2
        else if p1 = p2 ∧ q1 = q2 then
          let d := H.dim p1 q1
          d * (d + 1) / 2
        else
          0

/-- Beauville-Göttsche Hodge cohomology of the Hilbert scheme of two points on a surface `S`:
`H*(Hilb^2(S)) = S^2(H*(S)) ⊕ H*(S)[-1, -1]`. -/
def hilb2Hodge (S : HodgeBasis) : HodgeBasis where
  dim p q :=
    (sym2Hodge S).dim p q +
      if 1 ≤ p ∧ 1 ≤ q then S.dim (p - 1) (q - 1) else 0

/-- Derived tangent bundle cohomology package of a compact holomorphic symplectic manifold `X`:
- `extOO q = h^{0, q}(X) = dim Ext^q_X(O_X, O_X)`,
- `extTT q = dim Ext^q_X(T_X, T_X)`, with `H^{2, q}(X) ↪ Ext^q_X(T_X, T_X)` coming from the
  symplectic splitting `End(T_X) ≃ Ω^2_X ⊕ S^2 Ω^1_X`,
- `extS2TT = dim Ext^1_X(S^2 T_X, T_X) = dim RHom_X(Λ^2(T_X[-1]), T_X[-1])`, with
  `H^1(X, S^3 T_X) ↪ Ext^1_X(S^2 T_X, T_X)` coming from `S^3(Ω^1_X) ↪ Hom(S^2 T_X, T_X)`. -/
structure DerivedSymplecticTangentData (K : FieldCharNe23) where
  hodge : HodgeBasis
  extTT : Nat → Nat
  omega2Summand : ∀ q, LinSplitInj K (hodge.dim 2 q) (extTT q)
  h1S3T : Nat
  extS2TT : Nat
  sym3Summand : LinSplitInj K h1S3T extS2TT

/-- Vogel's first criterion in the derived category `D^b(X)`:
`Ext^q_X(O_X, O_X) ≃ Ext^q_X(T_X, T_X)` in every cohomological degree `q`. -/
def VogelDerivedSimple1 {K : FieldCharNe23} (D : DerivedSymplecticTangentData K) : Prop :=
  ∀ q, Nonempty (LinEquiv K (D.hodge.dim 0 q) (D.extTT q))

/-- Vogel's second criterion in the derived category `D^b(X)`:
`Ext^1_X(S^2 T_X, T_X) = RHom_X(Λ^2(T_X[-1]), T_X[-1])` is one-dimensional. -/
def VogelDerivedSimple2 {K : FieldCharNe23} (D : DerivedSymplecticTangentData K) : Prop :=
  Nonempty (LinEquiv K 1 D.extS2TT)

/-- Complete resolution of MathOverflow 17182:
1. The base field class `FieldCharNe23` is inhabited.
2. Every symplectic vector space admits the canonical splitting `End_K(V) ≃ Λ^2(V*) ⊕ S^2(V*)`
   sending `id_V` to `(σ, 0)`, and the cubic-symmetry splitting `S^3(V*) ↪ Hom_K(S^2 V, V)`.
3. Positive benchmark: the ordinary simple Lie algebra `sl_2(K)` is a quadratic Lie algebra
   satisfying both `VogelSimple1` and `VogelSimple2`.
4. Beauville-Göttsche computation for the irreducible holomorphic symplectic 4-fold `Hilb^2(K3)`:
   `h^{0,0} = h^{0,2} = h^{0,4} = 1`, `h^{0,1} = h^{0,3} = 0`, `h^{2,0} = 1`, and `h^{2,2} = 232`.
5. Negative answer to Vogel Criterion 1: for every `D : DerivedSymplecticTangentData K` with
   `D.hodge = hilb2Hodge K3Hodge` (and in fact whenever `h^{0,2} < h^{2,2}`),
   `232 ≤ D.extTT 2` (respectively `h^{2,2} ≤ D.extTT 2`) and `¬ VogelDerivedSimple1 D`.
6. Negative answer to Vogel Criterion 2: whenever `2 ≤ D.h1S3T` (e.g. `232` for a K3 surface),
   `¬ VogelDerivedSimple2 D`. -/
theorem main :
    Nonempty FieldCharNe23 ∧
    (∀ (K : FieldCharNe23) (n : Nat) (S : SymplecticSpace K n),
      HasSymplecticEndSplitting K n S ∧ HasCubicSymmetrySplitting K n S) ∧
    (∀ (K : FieldCharNe23),
      ∃ L : QuadraticLieAlg K 3,
        L.br = sl2Bracket K ∧
        L.form.eval = sl2FormEval K ∧
        VogelSimple1 L ∧
        VogelSimple2 L) ∧
    ((hilb2Hodge K3Hodge).dim 0 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 1 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 2 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 3 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 4 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 2 = 232) ∧
    (∀ (K : FieldCharNe23) (D : DerivedSymplecticTangentData K),
      D.hodge.dim 0 2 < D.hodge.dim 2 2 → ¬ VogelDerivedSimple1 D) ∧
    (∀ (K : FieldCharNe23) (D : DerivedSymplecticTangentData K),
      D.hodge = hilb2Hodge K3Hodge → 232 ≤ D.extTT 2 ∧ ¬ VogelDerivedSimple1 D) ∧
    (∀ (K : FieldCharNe23) (D : DerivedSymplecticTangentData K),
      2 ≤ D.h1S3T → ¬ VogelDerivedSimple2 D) := by
  sorry

end OMA.S_mo_17182
