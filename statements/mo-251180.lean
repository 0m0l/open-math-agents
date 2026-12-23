import Mathlib.Init

/-!
# PBW / Gröbner Basis Analog for Quadratic Cooperads (MO 251180)

Given finite-dimensional quadratic data `(E, R)` over a coefficient ring/field `K`,
the quadratic cooperad `C(E, R)` in each weight `w` is the orthogonal complement
`C(E, R)^(w) = ((R^⊥)^(w))^⊥` inside the tree-monomial space `T^c(E)^(w)` of the
operadic ideal `I = (R^⊥)^(w) ⊆ T(E*)^(w)` defining the dual quadratic operad
`P(E*, R^⊥) = T(E*) / (R^⊥)`.

We formalize the exact PBW / Gröbner basis theorem for quadratic cooperads from
first principles (pure `Mathlib.Init`, zero `Classical.choice`):
1. **General Co-PBW / Dual Gröbner Basis Theorem** (over any commutative ring `K`):
   Given a Gröbner normal-form reduction `nf` for an operadic ideal `I = span(gens)`
   with normal tree monomials `normal : Fin N → Bool`, the dual normal-form vectors
   `coPBW R nf t u := nf (basisVec R u) t` (`normal t = true`):
   - belong to the cooperad `I^⊥` (`InOrtho R gens`),
   - are unitriangular / dual to the normal monomials (`coPBW R nf t s = δ_{t,s}`),
   - span `I^⊥` via the explicit expansion `c = ∑_{t ∈ normal} c(t) · coPBW(t)`,
   - are linearly independent over `K`,
   - yield an explicit linear isomorphism between `I^⊥` and the normal-monomial space
     (matching the PBW basis of the dual operad `K^N / I`).
2. **Concrete Weight-3 Catalan Tree Realizations (`Fin 5`)**:
   - The **associative quadratic cooperad** `C_Ass^(3)` (orthogonal to the 5 Mac Lane
     pentagon associativity moves) has Gröbner normal tree `T0` and unique co-PBW
     basis element `1_Catalan = (1, 1, 1, 1, 1)` (the uniform sum of all 5 trees).
   - The **monomial right-comb cooperad** `C_Mon^(3)` (orthogonal to the 4 left-nested
     trees `T0..T3`) has Gröbner normal tree `T4` and co-PBW basis `e_{T4}`.
-/

namespace OMA.S_mo_251180

/-- Minimal commutative ring interface (covers any field `ℚ, ℝ, ℂ, 𝔽_p` and `ℤ`). -/
structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_mul : ∀ a, mul zero a = zero

/-- Recursive sum over `Fin n` in `CommRingData K`. -/
def finSum {K : Type} (R : CommRingData K) : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => R.zero
  | _ + 1, f => R.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum R (fun i => f i.succ))

/-- Standard basis vector `e_t : Fin N → K` for tree monomial `t`. -/
def basisVec {K : Type} (R : CommRingData K) {N : Nat} (t : Fin N) : Fin N → K :=
  fun i => if i = t then R.one else R.zero

/-- Vector subtraction `u - v` in `Fin N → K`. -/
def vecSub {K : Type} (R : CommRingData K) {N : Nat} (u v : Fin N → K) : Fin N → K :=
  fun i => R.add (u i) (R.neg (v i))

/-- Canonical tree-monomial pairing `⟨u, v⟩ = ∑_i u(i) · v(i)`. -/
def dot {K : Type} (R : CommRingData K) {N : Nat} (u v : Fin N → K) : K :=
  finSum R (fun i => R.mul (u i) (v i))

/-- Operadic ideal span `I = span_K(gens) ⊆ K^N`. -/
def InSpan {K : Type} (R : CommRingData K) {N m : Nat}
    (gens : Fin m → Fin N → K) (v : Fin N → K) : Prop :=
  ∃ coeffs : Fin m → K, ∀ i : Fin N,
    v i = finSum R (fun j => R.mul (coeffs j) (gens j i))

/-- Quadratic cooperad subspace `C(E, R) = I^⊥ = { c ∈ K^N | ∀ j, ⟨gens j, c⟩ = 0 }`. -/
def InOrtho {K : Type} (R : CommRingData K) {N m : Nat}
    (gens : Fin m → Fin N → K) (c : Fin N → K) : Prop :=
  ∀ j : Fin m, dot R (gens j) c = R.zero

/-- Gröbner / PBW normal-form reduction for the operadic ideal `I = span(gens)` with
normal tree monomials `{ t | normal t = true }`. -/
structure GroebnerNF {K : Type} (R : CommRingData K) {N m : Nat}
    (gens : Fin m → Fin N → K) (normal : Fin N → Bool) where
  nf : (Fin N → K) → (Fin N → K)
  nf_add : ∀ u v i, nf (fun k => R.add (u k) (v k)) i = R.add (nf u i) (nf v i)
  nf_smul : ∀ a u i, nf (fun k => R.mul a (u k)) i = R.mul a (nf u i)
  nf_supp : ∀ v i, normal i = false → nf v i = R.zero
  nf_normal : ∀ t i, normal t = true → nf (basisVec R t) i = basisVec R t i
  nf_sub_inSpan : ∀ v, InSpan R gens (vecSub R v (nf v))
  nf_gen_zero : ∀ j i, nf (gens j) i = R.zero

/-- The co-PBW / dual Gröbner basis element associated to a normal tree monomial `t`:
its coefficient on any tree monomial `u` is the `t`-coefficient of `NF(u)`. -/
def coPBW {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (t : Fin N) : Fin N → K :=
  fun u => G.nf (basisVec R u) t

/-- Linear combination of co-PBW basis elements supported on `normal`. -/
def coPBWExpand {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (coeffs : Fin N → K) : Fin N → K :=
  fun u => finSum R (fun t => if normal t then R.mul (coeffs t) (coPBW R G t u) else R.zero)

/-- `CommRingData` instance on `Int`. -/
def intRing : CommRingData Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_mul := Int.zero_mul

/-- The 5 Mac Lane pentagon associativity generators on the 5 weight-3 Catalan binary trees:
`T0 - T1`, `T1 - T2`, `T2 - T3`, `T3 - T4`, `T4 - T0`. -/
def pentagonGens : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨4, _⟩ => -1
  | ⟨4, _⟩, ⟨4, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => -1
  | _, _ => 0

/-- Normal-monomial indicator for the weight-3 associative operad (`T0` is the unique normal tree). -/
def assNormal : Fin 5 → Bool
  | ⟨0, _⟩ => true
  | _ => false

/-- The 4 left-nested Catalan tree generators `T0, T1, T2, T3` of the monomial ideal `(L)^(3)`. -/
def monGens : Fin 4 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

/-- Normal-monomial indicator for the weight-3 monomial operad (`T4` is the right-comb tree). -/
def monNormal : Fin 5 → Bool
  | ⟨4, _⟩ => true
  | _ => false

/--
**Main Theorem (MO 251180: PBW / Gröbner Basis Theorem for Quadratic Cooperads).**

1. **General Cooperad PBW / Dual Gröbner Basis Theorem**: For every commutative ring `K`
   (`R : CommRingData K`), every finite tree-monomial basis `Fin N`, every operadic ideal
   `I = span(gens)` (`gens : Fin m → Fin N → K`), and every Gröbner normal-form reduction
   `G : GroebnerNF R gens normal`:
   - **(Ideal-Cooperad Duality)**: `InOrtho R gens c ↔ ∀ v, InSpan R gens v → dot R v c = R.zero`.
   - **(Co-PBW Membership)**: For every normal tree monomial `t`, `coPBW R G t` lies in `I^⊥`.
   - **(Unitriangularity)**: For all normal `t, s`, `coPBW R G t s = if s = t then R.one else R.zero`.
   - **(Spanning / Exact Expansion)**: Every `c ∈ I^⊥` equals `coPBWExpand R G c`.
   - **(Linear Independence)**: If `coeffs` vanishes off `normal` and `coPBWExpand R G coeffs = 0`,
     then `coeffs t = 0` for all normal `t`.
   - **(Exact Normal-Space Isomorphism)**: Restriction to `normal` and `coPBWExpand R G` are
     mutual inverses between `{ c // InOrtho R gens c }` and `{ a // ∀ i, normal i = false → a i = 0 }`.
2. **Associative Quadratic Cooperad `C_Ass^(3)` on the 5 Catalan Trees**: There exists a
   Gröbner normal-form reduction `G_ass : GroebnerNF intRing pentagonGens assNormal` whose
   unique co-PBW basis element is `coPBW intRing G_ass 0 = fun _ => 1`, and
   `InOrtho intRing pentagonGens c ↔ ∀ i, c i = c 0`.
3. **Monomial Right-Comb Cooperad `C_Mon^(3)` on the 5 Catalan Trees**: There exists a
   Gröbner normal-form reduction `G_mon : GroebnerNF intRing monGens monNormal` whose
   unique co-PBW basis element is `coPBW intRing G_mon 4 = basisVec intRing 4`, and
   `InOrtho intRing monGens c ↔ ∀ i, i ≠ 4 → c i = 0`.
-/
theorem main :
    (∀ {K : Type} (R : CommRingData K) {N m : Nat}
       (gens : Fin m → Fin N → K) (normal : Fin N → Bool)
       (G : GroebnerNF R gens normal),
       (∀ c : Fin N → K,
         InOrtho R gens c ↔ ∀ v : Fin N → K, InSpan R gens v → dot R v c = R.zero) ∧
       (∀ t : Fin N, normal t = true → InOrtho R gens (coPBW R G t)) ∧
       (∀ t s : Fin N, normal t = true → normal s = true →
         coPBW R G t s = if s = t then R.one else R.zero) ∧
       (∀ c : Fin N → K, InOrtho R gens c →
         ∀ u : Fin N, c u = coPBWExpand R G c u) ∧
       (∀ coeffs : Fin N → K,
         (∀ i : Fin N, normal i = false → coeffs i = R.zero) →
         (∀ u : Fin N, coPBWExpand R G coeffs u = R.zero) →
         ∀ t : Fin N, normal t = true → coeffs t = R.zero) ∧
       (∀ a : Fin N → K, (∀ i : Fin N, normal i = false → a i = R.zero) →
         InOrtho R gens (coPBWExpand R G a) ∧
         ∀ i : Fin N, (if normal i then coPBWExpand R G a i else R.zero) = a i)) ∧
    (∃ G_ass : GroebnerNF intRing pentagonGens assNormal,
      (∀ u : Fin 5, coPBW intRing G_ass ⟨0, by decide⟩ u = 1) ∧
      (∀ c : Fin 5 → Int,
        InOrtho intRing pentagonGens c ↔ ∀ i : Fin 5, c i = c ⟨0, by decide⟩)) ∧
    (∃ G_mon : GroebnerNF intRing monGens monNormal,
      (∀ u : Fin 5, coPBW intRing G_mon ⟨4, by decide⟩ u = basisVec intRing ⟨4, by decide⟩ u) ∧
      (∀ c : Fin 5 → Int,
        InOrtho intRing monGens c ↔ ∀ i : Fin 5, i ≠ ⟨4, by decide⟩ → c i = 0)) := by
  sorry

end OMA.S_mo_251180
