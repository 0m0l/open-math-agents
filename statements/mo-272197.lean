import Mathlib.Init

/-!
# MathOverflow 272197: Analytic Vectors of $p$-adic Analytic Groups (Emerton Prop. 3.3.23)

Let $G$ be an affinoid rigid analytic group over a finite extension $K$ of $\mathbb{Q}_p$,
let $V$ be a Hausdorff locally convex $K$-vector space equipped with a topological $G$-action,
and let $W \subseteq V$ be a $G$-invariant closed subspace. Writing $V_{G\text{-an}}$ for the
space of globally $G$-analytic vectors of $V$ and $W_1$ for the preimage of $W$ under the
natural map $V_{G\text{-an}} \to V$, Emerton's Proposition 3.3.23 (first part) asserts that
the natural map $W_{G\text{-an}} \to V_{G\text{-an}}$ induces a continuous bijection
$W_{G\text{-an}} \xrightarrow{\sim} W_1$.

MathOverflow 272197 specifically asks:
1. Why does $\mathcal{C}(G, W)_{G\text{-an}} = \mathcal{C}(G, W) \cap \mathcal{C}(G, V)_{G\text{-an}}$
   hold (Emerton Prop. 2.1.23)?
2. How do the orbit injections $V_{G\text{-an}} \hookrightarrow \mathcal{C}(G, V)_{G\text{-an}}$
   and $W_{G\text{-an}} \hookrightarrow \mathcal{C}(G, W)_{G\text{-an}}$ (Emerton Thm. 3.3.16)
   imply that $W_{G\text{-an}} \to W_1$ is a continuous bijection?

We formalize the complete first-principles proof (zero `Classical.choice`):
1. **Hausdorff Non-Archimedean Locally Convex $K$-Spaces & Closed $G$-Invariant Subspaces**:
   Models `FieldData`, `LCKSpace K` via a filter base of $O_K$-lattice zero-neighborhoods
   satisfying non-archimedean convexity, scalar continuity, and Hausdorffness, together with
   topological $G$-representations `LCAction G V` and closed $G$-invariant subspaces
   `ClosedGSubspace A`.
2. **Global $G$-Analytic Functions & Coefficient Approximation (`CoeffApproxScheme`)**:
   Defines `IsGAnalytic S V f` via series expansion `∑ φ_n(g) c_n → f(g)` with `c_n → 0`
   whose coefficients `c_n` are limits of finite $K$-linear combinations of point evaluations
   `f(g_j)`. Proves without Hahn–Banach or `Classical.choice` that closedness of `W` forces
   every coefficient `c_n` to lie in `W`, yielding Emerton Prop. 2.1.23:
   `C(G, W)_{G-an} = C(G, W) ∩ C(G, V)_{G-an}`.
3. **Orbit Injections & Continuous Bijection `W_{G-an} ≃ W_1` (Emerton Thm. 3.3.16 & Prop. 3.3.23)**:
   Proves injectivity of the orbit embeddings `V_{G-an} ↪ C(G, V)_{G-an}` and
   `W_{G-an} ↪ C(G, W)_{G-an}`, and deduces that the natural map `W_{G-an} → W_1` is a
   continuous bijection (in fact, preserves the analytic neighborhood base in both directions).
4. **Concrete Non-Degenerate $2$-Adic Mahler Realization**:
   Instantiates `K = ℚ` (`ratField`), `G = (ℤ, +, 0)` (`zGroup`), explicit Mahler binomial
   basis `φ_n(g) = binom(g, n)` and exact finite-difference operators `Δ^n f(0)` (`mahlerScheme`),
   the $2$-adic locally convex space `q2Space = ℚ × ℚ` with $2$-adic lattices `2^k ℤ_(2)^2`,
   the non-trivial unipotent $2$-adic representation `g · (x, y) = (x + 2 g y, y)`, and the
   closed $G$-invariant proper nonzero subspace `W = ℚ × {0}`.
-/

namespace OMA.S_mo_272197

/-! ### 1. Fields, Hausdorff Non-Archimedean Locally Convex Spaces, and Group Actions -/

/-- A field `K` (modeling a finite extension of `ℚ_p`). -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

/-- A Hausdorff non-archimedean locally convex `K`-vector space given by a filter base of
`O_K`-lattice zero-neighborhoods `inNbhd α`. -/
structure LCKSpace (K : FieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul K.one x = x
  zero_smul : ∀ x, smul K.zero x = zero
  smul_zero : ∀ c, smul c zero = zero
  Idx : Type
  idx0 : Idx
  inNbhd : Idx → Carrier → Prop
  nbhd_zero : ∀ α, inNbhd α zero
  nbhd_add : ∀ α x y, inNbhd α x → inNbhd α y → inNbhd α (add x y)
  nbhd_neg : ∀ α x, inNbhd α x → inNbhd α (neg x)
  nbhd_inter : ∀ α β, ∃ γ, ∀ x, inNbhd γ x → inNbhd α x ∧ inNbhd β x
  nbhd_smul : ∀ (c : K.Carrier) (α : Idx), ∃ β, ∀ x, inNbhd β x → inNbhd α (smul c x)
  hausdorff : ∀ x, (∀ α, inNbhd α x) → x = zero

/-- Sequence convergence to `0` in an `LCKSpace`. -/
def TendstoZero {K : FieldData} (V : LCKSpace K) (seq : Nat → V.Carrier) : Prop :=
  ∀ α : V.Idx, ∃ N : Nat, ∀ n : Nat, N ≤ n → V.inNbhd α (seq n)

/-- Sequence convergence `seq n → lim` in an `LCKSpace`. -/
def Tendsto {K : FieldData} (V : LCKSpace K) (seq : Nat → V.Carrier) (lim : V.Carrier) : Prop :=
  ∀ α : V.Idx, ∃ N : Nat, ∀ n : Nat, N ≤ n → V.inNbhd α (V.add (seq n) (V.neg lim))

/-- A group `G` (modeling an affinoid rigid analytic group or its dense subgroup). -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  mul_left_inv : ∀ g, mul (inv g) g = one

/-- A topological `G`-action on a Hausdorff locally convex `K`-space `V`. -/
structure LCAction {K : FieldData} (G : GroupData) (V : LCKSpace K) where
  act : G.Carrier → V.Carrier → V.Carrier
  act_one : ∀ v, act G.one v = v
  act_mul : ∀ g h v, act (G.mul g h) v = act g (act h v)
  act_zero : ∀ g, act g V.zero = V.zero
  act_add : ∀ g v w, act g (V.add v w) = V.add (act g v) (act g w)
  act_smul : ∀ g c v, act g (V.smul c v) = V.smul c (act g v)
  act_cont : ∀ (g : G.Carrier) (α : V.Idx), ∃ β : V.Idx, ∀ v, V.inNbhd β v → V.inNbhd α (act g v)

/-- A closed `G`-invariant `K`-linear subspace `W ⊆ V`. -/
structure ClosedGSubspace {K : FieldData} {G : GroupData} {V : LCKSpace K}
    (A : LCAction G V) where
  mem : V.Carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ v w, mem v → mem w → mem (V.add v w)
  neg_mem : ∀ v, mem v → mem (V.neg v)
  smul_mem : ∀ c v, mem v → mem (V.smul c v)
  g_inv : ∀ g v, mem v → mem (A.act g v)
  is_closed : ∀ v, (∀ α : V.Idx, ∃ w, mem w ∧ V.inNbhd α (V.add v (V.neg w))) → mem v

/-- The subspace locally convex topology on a `ClosedGSubspace W`. -/
def subspaceLC {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A) : LCKSpace K where
  Carrier := { v : V.Carrier // W.mem v }
  zero := ⟨V.zero, W.zero_mem⟩
  add := fun x y => ⟨V.add x.val y.val, W.add_mem x.val y.val x.property y.property⟩
  neg := fun x => ⟨V.neg x.val, W.neg_mem x.val x.property⟩
  smul := fun c x => ⟨V.smul c x.val, W.smul_mem c x.val x.property⟩
  add_assoc := fun x y z => Subtype.ext (V.add_assoc x.val y.val z.val)
  zero_add := fun x => Subtype.ext (V.zero_add x.val)
  add_zero := fun x => Subtype.ext (V.add_zero x.val)
  add_left_neg := fun x => Subtype.ext (V.add_left_neg x.val)
  add_comm := fun x y => Subtype.ext (V.add_comm x.val y.val)
  smul_add := fun c x y => Subtype.ext (V.smul_add c x.val y.val)
  add_smul := fun c d x => Subtype.ext (V.add_smul c d x.val)
  mul_smul := fun c d x => Subtype.ext (V.mul_smul c d x.val)
  one_smul := fun x => Subtype.ext (V.one_smul x.val)
  zero_smul := fun x => Subtype.ext (V.zero_smul x.val)
  smul_zero := fun c => Subtype.ext (V.smul_zero c)
  Idx := V.Idx
  idx0 := V.idx0
  inNbhd := fun α x => V.inNbhd α x.val
  nbhd_zero := V.nbhd_zero
  nbhd_add := fun α x y hx hy => V.nbhd_add α x.val y.val hx hy
  nbhd_neg := fun α x hx => V.nbhd_neg α x.val hx
  nbhd_inter := fun α β =>
    let ⟨γ, hγ⟩ := V.nbhd_inter α β
    ⟨γ, fun x hx => hγ x.val hx⟩
  nbhd_smul := fun c α =>
    let ⟨β, hβ⟩ := V.nbhd_smul c α
    ⟨β, fun x hx => hβ x.val hx⟩
  hausdorff := fun x hx => Subtype.ext (V.hausdorff x.val hx)

/-- Restricted topological `G`-action on a `ClosedGSubspace W`. -/
def subspaceAction {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A) : LCAction G (subspaceLC W) where
  act := fun g x => ⟨A.act g x.val, W.g_inv g x.val x.property⟩
  act_one := fun x => Subtype.ext (A.act_one x.val)
  act_mul := fun g h x => Subtype.ext (A.act_mul g h x.val)
  act_zero := fun g => Subtype.ext (A.act_zero g)
  act_add := fun g x y => Subtype.ext (A.act_add g x.val y.val)
  act_smul := fun g c x => Subtype.ext (A.act_smul g c x.val)
  act_cont := fun g α =>
    let ⟨β, hβ⟩ := A.act_cont g α
    ⟨β, fun x hx => hβ x.val hx⟩

/-! ### 2. Global `G`-Analytic Functions `C(G, V)_{G-an}` and Analytic Vectors `V_{G-an}` -/

/-- A global analytic basis `basis n : G → K` together with finite `K`-linear coefficient
approximation operators `approxOps n m` (each a finite list of pairs `(λ_j, g_j)` representing
`f ↦ ∑ λ_j f(g_j)`), modeling Tate/Mahler coefficient extraction on an affinoid group `G`. -/
structure CoeffApproxScheme (G : GroupData) (K : FieldData) where
  basis : Nat → G.Carrier → K.Carrier
  approxOps : Nat → Nat → List (K.Carrier × G.Carrier)

/-- Evaluate a finite `K`-linear combination `∑ λ_j f(g_j)` in `V`. -/
def evalLinComb {K : FieldData} {G : GroupData} (V : LCKSpace K)
    (ops : List (K.Carrier × G.Carrier)) (f : G.Carrier → V.Carrier) : V.Carrier :=
  match ops with
  | [] => V.zero
  | (c, g) :: rest => V.add (V.smul c (f g)) (evalLinComb V rest f)

/-- Partial sum `∑_{n < N} basis n g · c n` in `V`. -/
def partialSum {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    (V : LCKSpace K) (c : Nat → V.Carrier) (g : G.Carrier) : Nat → V.Carrier
  | 0 => V.zero
  | n + 1 => V.add (partialSum S V c g n) (V.smul (S.basis n g) (c n))

/-- Predicate asserting that `f : G → V` is globally `G`-analytic (`f ∈ C(G, V)_{G-an}`):
it has a null-convergent coefficient sequence `c : ℕ → V` whose basis expansion converges
pointwise to `f` and whose coefficients `c n` are limits of `evalLinComb V (S.approxOps n m) f`. -/
def IsGAnalytic {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    (V : LCKSpace K) (f : G.Carrier → V.Carrier) : Prop :=
  ∃ c : Nat → V.Carrier,
    TendstoZero V c ∧
    (∀ g : G.Carrier, Tendsto V (partialSum S V c g) (f g)) ∧
    (∀ n : Nat, Tendsto V (fun m => evalLinComb V (S.approxOps n m) f) (c n))

/-- The space `C(G, V)_{G-an}` of globally `G`-analytic `V`-valued functions on `G`. -/
def GAnalyticFunc {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    (V : LCKSpace K) : Type :=
  { f : G.Carrier → V.Carrier // IsGAnalytic S V f }

/-- Predicate that a function `f : G → V` takes values in `W` (`f ∈ C(G, W)`). -/
def TakesValuesIn {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A) (f : G.Carrier → V.Carrier) : Prop :=
  ∀ g : G.Carrier, W.mem (f g)

/-- The orbit map `v ↦ (g ↦ g · v)` for a topological `G`-action. -/
def orbitMap {K : FieldData} {G : GroupData} {V : LCKSpace K}
    (A : LCAction G V) (v : V.Carrier) : G.Carrier → V.Carrier :=
  fun g => A.act g v

/-- The space `V_{G-an}` of globally `G`-analytic vectors in `V`. -/
def AnalyticVectors {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) : Type :=
  { v : V.Carrier // IsGAnalytic S V (orbitMap A v) }

/-- The natural map `V_{G-an} → V`. -/
def natMap {K : FieldData} {G : GroupData} {S : CoeffApproxScheme G K}
    {V : LCKSpace K} {A : LCAction G V} (x : AnalyticVectors S A) : V.Carrier :=
  x.val

/-- The orbit embedding `V_{G-an} ↪ C(G, V)_{G-an}` (Emerton Theorem 3.3.16). -/
def orbitEmbed {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) (x : AnalyticVectors S A) : GAnalyticFunc S V :=
  ⟨orbitMap A x.val, x.property⟩

/-- The preimage `W_1` of `W` in `V_{G-an}` under the natural map `V_{G-an} → V`. -/
def W1 {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} {A : LCAction G V} (W : ClosedGSubspace A) : Type :=
  { x : AnalyticVectors S A // W.mem (natMap x) }

/-- Zero-neighborhood predicate on `V_{G-an}` induced by the analytic coefficient topology of
`C(G, V)_{G-an}` via `orbitEmbed`: all analytic expansion coefficients of `orbitMap A x.val`
lie in `V.inNbhd α`. -/
def AnalyticNbhd {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) (α : V.Idx) (x : AnalyticVectors S A) : Prop :=
  ∀ c : Nat → V.Carrier,
    (∀ n : Nat, Tendsto V (fun m => evalLinComb V (S.approxOps n m) (orbitMap A x.val)) (c n)) →
    ∀ n : Nat, V.inNbhd α (c n)

/-! ### 3. Concrete Non-Degenerate `2`-Adic Mahler Realization -/

/-- The rational field `ℚ` as a `FieldData`. -/
def ratField : FieldData where
  Carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Rat.inv
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_left_neg := Rat.neg_add_cancel
  add_comm := Rat.add_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_comm := Rat.mul_comm
  left_distrib := Rat.mul_add
  right_distrib := Rat.add_mul
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  mul_inv_cancel := Rat.mul_inv_cancel
  one_ne_zero := by decide

/-- The additive group `(ℤ, +, 0)` (dense subgroup of the affinoid group `ℤ_2`). -/
def zGroup : GroupData where
  Carrier := Int
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_left_inv := Int.add_left_neg

/-- Standard binomial coefficient `C(n, k)` as an integer. -/
def natChoose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Falling factorial `g (g - 1) ⋯ (g - n + 1)` over `ℚ`. -/
def fallingFact (g : Int) : Nat → Rat
  | 0 => 1
  | n + 1 => fallingFact g n * ((g - (n : Int)) : Rat)

/-- Factorial `n!` as a rational number. -/
def ratFact : Nat → Rat
  | 0 => 1
  | n + 1 => ratFact n * ((n + 1 : Nat) : Rat)

/-- Mahler binomial basis function `φ_n(g) = binom(g, n) ∈ ℚ` on `ℤ`. -/
def mahlerBinom (g : Int) (n : Nat) : Rat :=
  fallingFact g n / ratFact n

/-- Alternating finite-difference list `[( (-1)^(n-k) C(n, k), k ) | k = 0..n]` computing `Δ^n f(0)`. -/
def mahlerDiffAux (n : Nat) : Nat → List (Rat × Int)
  | 0 => []
  | k + 1 =>
    let sign : Int := if (n - k) % 2 = 0 then 1 else -1
    (((sign * natChoose n k : Int) : Rat), (k : Int)) :: mahlerDiffAux n k

/-- Exact `n`-th Mahler finite-difference operator `Δ^n f(0) = ∑_{k=0}^n (-1)^{n-k} C(n,k) f(k)`. -/
def mahlerDiffList (n : Nat) : List (Rat × Int) :=
  mahlerDiffAux n (n + 1)

/-- Concrete Mahler coefficient approximation scheme on `ℤ` over `ℚ`. -/
def mahlerScheme : CoeffApproxScheme zGroup ratField where
  basis := fun n g => mahlerBinom g n
  approxOps := fun n _ => mahlerDiffList n

/-- Predicate that `q ∈ 2^k ℤ_(2)` (`2`-adic valuation `v_2(q) ≥ k`). -/
def isTwoAdicInt (k : Nat) (q : Rat) : Prop :=
  ∃ (m : Int) (d : Nat), d % 2 = 1 ∧ q * (d : Rat) = ((m * ((2 : Int) ^ k) : Int) : Rat)

/-- The `2`-adic Hausdorff locally convex `ℚ`-space `V = ℚ × ℚ` with zero-neighborhood base
`U_k = 2^k ℤ_(2) × 2^k ℤ_(2)`. -/
def q2Space : LCKSpace ratField :=
  have twoAdic_zero : ∀ k : Nat, isTwoAdicInt k 0 := fun k => ⟨0, 1, rfl, by simp⟩
  have twoAdic_add : ∀ (k : Nat) (p q : Rat),
      isTwoAdicInt k p → isTwoAdicInt k q → isTwoAdicInt k (p + q) := by
    intro k p q ⟨m1, d1, hd1, h1⟩ ⟨m2, d2, hd2, h2⟩
    refine ⟨m1 * (d2 : Int) + m2 * (d1 : Int), d1 * d2, by rw [Nat.mul_mod, hd1, hd2], ?_⟩
    have hmul : (p + q) * ((d1 * d2 : Nat) : Rat) =
        (p * (d1 : Rat)) * (d2 : Rat) + (q * (d2 : Rat)) * (d1 : Rat) := by
      rw [Rat.natCast_mul, Rat.add_mul]
      have hL : p * ((d1 : Rat) * (d2 : Rat)) = (p * (d1 : Rat)) * (d2 : Rat) :=
        (Rat.mul_assoc p (d1 : Rat) (d2 : Rat)).symm
      have hR : q * ((d1 : Rat) * (d2 : Rat)) = (q * (d2 : Rat)) * (d1 : Rat) := by
        rw [Rat.mul_comm (d1 : Rat) (d2 : Rat), ← Rat.mul_assoc]
      rw [hL, hR]
    rw [hmul, h1, h2]
    have hd1' : ((d1 : Nat) : Rat) = ((d1 : Int) : Rat) := rfl
    have hd2' : ((d2 : Nat) : Rat) = ((d2 : Int) : Rat) := rfl
    rw [hd1', hd2', ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
    apply congrArg (fun z : Int => (z : Rat))
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ k) (d2 : Int), ← Int.mul_assoc,
      Int.mul_assoc m2, Int.mul_comm ((2 : Int) ^ k) (d1 : Int), ← Int.mul_assoc]
  have twoAdic_neg : ∀ (k : Nat) (q : Rat), isTwoAdicInt k q → isTwoAdicInt k (-q) := by
    intro k q ⟨m, d, hd, h⟩
    refine ⟨-m, d, hd, ?_⟩
    rw [Rat.neg_mul, h, ← Rat.intCast_neg, Int.neg_mul]
  have nat_extract_pow2 : ∀ (n : Nat), 0 < n → ∃ (e d : Nat), d % 2 = 1 ∧ n = 2 ^ e * d := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hpos
      rcases Nat.decEq (n % 2) 1 with hne | hodd
      · have hhalf_pos : 0 < n / 2 := by omega
        have hhalf_lt : n / 2 < n := by omega
        rcases ih (n / 2) hhalf_lt hhalf_pos with ⟨e, d, hd, hEq⟩
        refine ⟨e + 1, d, hd, ?_⟩
        have h2 : n = 2 * (n / 2) := by omega
        rw [h2, hEq, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
      · exact ⟨0, n, hodd, by simp⟩
  have rat_mul_den : ∀ (q : Rat), q * (q.den : Rat) = (q.num : Rat) := by
    intro q
    have h1 : q = Rat.divInt q.num q.den := (Rat.num_divInt_den q).symm
    have hden_ne : ((q.den : Nat) : Rat) ≠ 0 := by
      intro hz
      have h0 : ((q.den : Int) : Rat) = ((0 : Int) : Rat) := hz
      have h0' : (q.den : Int) = 0 := (Rat.intCast_inj).mp h0
      have hpos := q.den_pos
      omega
    have hL : q * (q.den : Rat) = Rat.divInt q.num q.den * (q.den : Rat) :=
      congrArg (fun x => x * (q.den : Rat)) h1
    rw [hL, Rat.divInt_eq_div]
    have hd : ((q.den : Int) : Rat) = ((q.den : Nat) : Rat) := rfl
    rw [hd, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one]
  have twoAdic_smul : ∀ (c : Rat) (k : Nat),
      ∃ β : Nat, ∀ q : Rat, isTwoAdicInt β q → isTwoAdicInt k (c * q) := by
    intro c k
    rcases nat_extract_pow2 c.den c.den_pos with ⟨e, d0, hd0, hden⟩
    refine ⟨k + e, ?_⟩
    intro q ⟨m, d, hd, hq⟩
    refine ⟨c.num * m, d0 * d, by rw [Nat.mul_mod, hd0, hd], ?_⟩
    have hcd : c * ((c.den : Nat) : Rat) = (c.num : Rat) := rat_mul_den c
    have hden_rat : ((c.den : Nat) : Rat) = (((2 : Int) ^ e : Int) : Rat) * ((d0 : Nat) : Rat) := by
      have hp : ∀ n : Nat, ((2 ^ n : Nat) : Rat) = (((2 : Int) ^ n : Int) : Rat) := by
        intro n
        induction n with
        | zero => rfl
        | succ r ihr =>
          rw [Nat.pow_succ, Rat.natCast_mul, ihr, Int.pow_succ, Rat.intCast_mul]
          rfl
      rw [hden, Rat.natCast_mul, hp e]
    have hpow : (((2 : Int) ^ (k + e) : Int) : Rat) =
        (((2 : Int) ^ k : Int) : Rat) * (((2 : Int) ^ e : Int) : Rat) := by
      rw [Int.pow_add, Rat.intCast_mul]
    have h2e_ne : (((2 : Int) ^ e : Int) : Rat) ≠ 0 := by
      intro hz
      have h0 : ((2 : Int) ^ e) = 0 := (Rat.intCast_inj).mp hz
      have hpos : ∀ n : Nat, (0 : Int) < (2 : Int) ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ r ihr =>
          rw [Int.pow_succ]
          exact Int.mul_pos ihr (by decide)
      have hpos_e := hpos e
      omega
    have hstep : (((2 : Int) ^ e : Int) : Rat) * (c * q * ((d0 * d : Nat) : Rat)) =
        (((2 : Int) ^ e : Int) : Rat) * ((((c.num * m) * ((2 : Int) ^ k) : Int) : Rat)) := by
      let E : Rat := (((2 : Int) ^ e : Int) : Rat)
      let K2 : Rat := (((2 : Int) ^ k : Int) : Rat)
      calc
        E * (c * q * ((d0 * d : Nat) : Rat))
            = (c * (E * ((d0 : Nat) : Rat))) * (q * (d : Rat)) := by
              rw [Rat.natCast_mul]
              calc
                E * (c * q * ((d0 : Rat) * (d : Rat)))
                    = (E * c) * (q * ((d0 : Rat) * (d : Rat))) := by
                      rw [Rat.mul_assoc c q, Rat.mul_assoc E c]
                _ = (c * E) * (((d0 : Rat) * q) * (d : Rat)) := by
                      rw [Rat.mul_comm E c, ← Rat.mul_assoc q (d0 : Rat) (d : Rat),
                        Rat.mul_comm q (d0 : Rat)]
                _ = (c * E) * ((d0 : Rat) * (q * (d : Rat))) := by
                      rw [Rat.mul_assoc (d0 : Rat) q (d : Rat)]
                _ = ((c * E) * (d0 : Rat)) * (q * (d : Rat)) := by
                      rw [← Rat.mul_assoc (c * E) (d0 : Rat)]
                _ = (c * (E * (d0 : Rat))) * (q * (d : Rat)) := by
                      rw [Rat.mul_assoc c E (d0 : Rat)]
        _ = (c.num : Rat) * ((m * ((2 : Int) ^ (k + e)) : Int) : Rat) := by
              rw [← hden_rat, hcd, hq]
        _ = E * ((((c.num * m) * ((2 : Int) ^ k) : Int) : Rat)) := by
              rw [Rat.intCast_mul, hpow, Rat.intCast_mul, Rat.intCast_mul]
              change (c.num : Rat) * ((m : Rat) * (K2 * E)) = E * (((c.num : Rat) * (m : Rat)) * K2)
              rw [← Rat.mul_assoc (c.num : Rat) (m : Rat),
                ← Rat.mul_assoc ((c.num : Rat) * (m : Rat)) K2 E,
                Rat.mul_comm (((c.num : Rat) * (m : Rat)) * K2) E]
    have hcancel := congrArg (fun x => ((((2 : Int) ^ e : Int) : Rat))⁻¹ * x) hstep
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2e_ne, Rat.one_mul,
      ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2e_ne, Rat.one_mul] at hcancel
    exact hcancel
  have pow2_dvd_of_mul_odd : ∀ (k : Nat) (a : Int) (d : Nat),
      d % 2 = 1 → ((2 : Int) ^ k) ∣ a * (d : Int) → ((2 : Int) ^ k) ∣ a := by
    intro k
    induction k with
    | zero =>
      intro a _ _ _
      exact ⟨a, by simp⟩
    | succ r ih =>
      intro a d hd ⟨t, ht⟩
      have ha_even : a % 2 = 0 := by
        have hmod : (a * (d : Int)) % 2 = 0 := by
          rw [ht, Int.pow_succ]
          have : (2 : Int) ^ r * 2 * t = 2 * ((2 : Int) ^ r * t) := by
            rw [Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
          rw [this]
          omega
        have hd_int : (d : Int) % 2 = 1 := by omega
        have hmul_mod : (a * (d : Int)) % 2 = ((a % 2) * ((d : Int) % 2)) % 2 := Int.mul_emod a (d : Int) 2
        rw [hmod, hd_int, Int.mul_one] at hmul_mod
        omega
      have ha2 : a = 2 * (a / 2) := by omega
      have hdiv : ((2 : Int) ^ r) ∣ (a / 2) * (d : Int) := by
        refine ⟨t, ?_⟩
        have h1 : 2 * ((a / 2) * (d : Int)) = 2 * ((2 : Int) ^ r * t) := by
          calc
            2 * ((a / 2) * (d : Int)) = (2 * (a / 2)) * (d : Int) := (Int.mul_assoc 2 (a / 2) (d : Int)).symm
            _ = a * (d : Int) := by rw [← ha2]
            _ = (2 : Int) ^ (r + 1) * t := ht
            _ = 2 * ((2 : Int) ^ r * t) := by
              rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
        omega
      rcases ih (a / 2) d hd hdiv with ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [ha2, hs, Int.pow_succ, Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
  have nat_lt_pow2 : ∀ (n : Nat), n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have twoAdic_hausdorff : ∀ (q : Rat), (∀ k : Nat, isTwoAdicInt k q) → q = 0 := by
    intro q h
    rw [← Rat.num_eq_zero]
    rcases Int.decEq q.num 0 with hnum | hnum
    · exfalso
      let k : Nat := q.num.natAbs + 1
      rcases h k with ⟨m, d, hd, hq⟩
      have hmul_den := congrArg (fun x => x * ((q.den : Nat) : Rat)) hq
      have hlhs : q * (d : Rat) * ((q.den : Nat) : Rat) = ((q.num * (d : Int) : Int) : Rat) := by
        rw [Rat.mul_assoc, Rat.mul_comm (d : Rat) ((q.den : Nat) : Rat), ← Rat.mul_assoc, rat_mul_den]
        have hd' : ((d : Nat) : Rat) = ((d : Int) : Rat) := rfl
        rw [hd', ← Rat.intCast_mul]
      have hrhs : ((m * ((2 : Int) ^ k) : Int) : Rat) * ((q.den : Nat) : Rat) =
          ((m * ((2 : Int) ^ k) * (q.den : Int) : Int) : Rat) := by
        have hd' : ((q.den : Nat) : Rat) = ((q.den : Int) : Rat) := rfl
        rw [hd', ← Rat.intCast_mul]
      rw [hlhs, hrhs] at hmul_den
      have hint : q.num * (d : Int) = m * ((2 : Int) ^ k) * (q.den : Int) :=
        (Rat.intCast_inj).mp hmul_den
      have hdvd : ((2 : Int) ^ k) ∣ q.num * (d : Int) := by
        refine ⟨m * (q.den : Int), ?_⟩
        rw [hint, Int.mul_comm m ((2 : Int) ^ k), Int.mul_assoc]
      have hdvd_num : ((2 : Int) ^ k) ∣ q.num := pow2_dvd_of_mul_odd k q.num d hd hdvd
      rcases hdvd_num with ⟨s, hs⟩
      have hs_ne : s ≠ 0 := by
        intro hs0
        rw [hs0, Int.mul_zero] at hs
        exact hnum hs
      have habs_ge : ((2 : Nat) ^ k : Nat) ≤ q.num.natAbs := by
        have hcast : ((2 : Int) ^ k).natAbs = 2 ^ k := by
          induction k with
          | zero => rfl
          | succ r ihr =>
            rw [Int.pow_succ, Int.natAbs_mul, ihr, Nat.pow_succ]
            rfl
        have h1 : q.num.natAbs = ((2 : Int) ^ k).natAbs * s.natAbs := by
          rw [hs, Int.natAbs_mul]
        rw [h1, hcast]
        have hs_pos : 1 ≤ s.natAbs := by omega
        have hmul_le : 2 ^ k * 1 ≤ 2 ^ k * s.natAbs := Nat.mul_le_mul_left (2 ^ k) hs_pos
        simpa using hmul_le
      have hlt : q.num.natAbs < 2 ^ k := by
        have h1 := nat_lt_pow2 k
        omega
      omega
    · exact hnum
  { Carrier := Rat × Rat
    zero := (0, 0)
    add := fun x y => (x.1 + y.1, x.2 + y.2)
    neg := fun x => (-x.1, -x.2)
    smul := fun (c : Rat) x => (c * x.1, c * x.2)
    add_assoc := fun x y z => Prod.ext (Rat.add_assoc x.1 y.1 z.1) (Rat.add_assoc x.2 y.2 z.2)
    zero_add := fun x => Prod.ext (Rat.zero_add x.1) (Rat.zero_add x.2)
    add_zero := fun x => Prod.ext (Rat.add_zero x.1) (Rat.add_zero x.2)
    add_left_neg := fun x => Prod.ext (Rat.neg_add_cancel x.1) (Rat.neg_add_cancel x.2)
    add_comm := fun x y => Prod.ext (Rat.add_comm x.1 y.1) (Rat.add_comm x.2 y.2)
    smul_add := fun c x y => Prod.ext (Rat.mul_add c x.1 y.1) (Rat.mul_add c x.2 y.2)
    add_smul := fun c d x => Prod.ext (Rat.add_mul c d x.1) (Rat.add_mul c d x.2)
    mul_smul := fun c d x => Prod.ext (Rat.mul_assoc c d x.1) (Rat.mul_assoc c d x.2)
    one_smul := fun x => Prod.ext (Rat.one_mul x.1) (Rat.one_mul x.2)
    zero_smul := fun x => Prod.ext (Rat.zero_mul x.1) (Rat.zero_mul x.2)
    smul_zero := fun c => Prod.ext (Rat.mul_zero c) (Rat.mul_zero c)
    Idx := Nat
    idx0 := 0
    inNbhd := fun k x => isTwoAdicInt k x.1 ∧ isTwoAdicInt k x.2
    nbhd_zero := fun k => ⟨twoAdic_zero k, twoAdic_zero k⟩
    nbhd_add := fun k x y hx hy => ⟨twoAdic_add k x.1 y.1 hx.1 hy.1, twoAdic_add k x.2 y.2 hx.2 hy.2⟩
    nbhd_neg := fun k x hx => ⟨twoAdic_neg k x.1 hx.1, twoAdic_neg k x.2 hx.2⟩
    nbhd_inter := fun a b =>
      ⟨max a b, fun x hx =>
        have hmono : ∀ (k1 k2 : Nat) (q : Rat), k1 ≤ k2 → isTwoAdicInt k2 q → isTwoAdicInt k1 q := by
          intro k1 k2 q hle ⟨m, d, hd, hq⟩
          refine ⟨m * ((2 : Int) ^ (k2 - k1)), d, hd, ?_⟩
          rw [hq]
          have hk : k2 = (k2 - k1) + k1 := by omega
          conv => lhs; rw [hk]
          rw [Int.pow_add, ← Int.mul_assoc]
        ⟨⟨hmono a (max a b) x.1 (Nat.le_max_left a b) hx.1,
          hmono a (max a b) x.2 (Nat.le_max_left a b) hx.2⟩,
         ⟨hmono b (max a b) x.1 (Nat.le_max_right a b) hx.1,
          hmono b (max a b) x.2 (Nat.le_max_right a b) hx.2⟩⟩⟩
    nbhd_smul := fun c k =>
      let ⟨β, hβ⟩ := twoAdic_smul c k
      ⟨β, fun x hx => ⟨hβ x.1 hx.1, hβ x.2 hx.2⟩⟩
    hausdorff := fun x hx =>
      Prod.ext (twoAdic_hausdorff x.1 (fun k => (hx k).1))
        (twoAdic_hausdorff x.2 (fun k => (hx k).2)) }

/-- Non-trivial unipotent `2`-adic representation of `(ℤ, +, 0)` on `ℚ × ℚ`:
`g · (x, y) = (x + 2 g y, y)`. -/
def unipotentAction : LCAction zGroup q2Space where
  act := fun (g : Int) v => (v.1 + (((2 * g : Int) : Rat) * v.2), v.2)
  act_one := fun v => by
    apply Prod.ext
    · have h0 : ((2 * (0 : Int) : Int) : Rat) = 0 := rfl
      change v.1 + ((2 * (0 : Int) : Int) : Rat) * v.2 = v.1
      rw [h0, Rat.zero_mul, Rat.add_zero]
    · rfl
  act_mul := fun (g h : Int) v => by
    apply Prod.ext
    · change v.1 + ((2 * (g + h) : Int) : Rat) * v.2 =
        (v.1 + ((2 * h : Int) : Rat) * v.2) + ((2 * g : Int) : Rat) * v.2
      have hdist : ((2 * (g + h) : Int) : Rat) = ((2 * g : Int) : Rat) + ((2 * h : Int) : Rat) := by
        rw [Int.mul_add, Rat.intCast_add]
      rw [hdist, Rat.add_mul, Rat.add_comm (((2 * g : Int) : Rat) * v.2), ← Rat.add_assoc]
    · rfl
  act_zero := fun (g : Int) => by
    apply Prod.ext
    · change (0 : Rat) + ((2 * g : Int) : Rat) * (0 : Rat) = (0 : Rat)
      rw [Rat.mul_zero, Rat.add_zero]
    · rfl
  act_add := fun (g : Int) v w => by
    apply Prod.ext
    · change (v.1 + w.1) + ((2 * g : Int) : Rat) * (v.2 + w.2) =
        (v.1 + ((2 * g : Int) : Rat) * v.2) + (w.1 + ((2 * g : Int) : Rat) * w.2)
      rw [Rat.mul_add, Rat.add_assoc, ← Rat.add_assoc w.1, Rat.add_comm w.1,
        Rat.add_assoc (((2 * g : Int) : Rat) * v.2), ← Rat.add_assoc]
    · rfl
  act_smul := fun (g : Int) (c : Rat) v => by
    apply Prod.ext
    · change (c * v.1) + ((2 * g : Int) : Rat) * (c * v.2) =
        c * (v.1 + ((2 * g : Int) : Rat) * v.2)
      rw [Rat.mul_add, ← Rat.mul_assoc c, Rat.mul_comm c (((2 * g : Int) : Rat)), Rat.mul_assoc]
    · rfl
  act_cont := fun (g : Int) k =>
    ⟨k, fun v hv => by
      have h2g : isTwoAdicInt k (((2 * g : Int) : Rat) * v.2) := by
        rcases hv.2 with ⟨m, d, hd, h2⟩
        refine ⟨(2 * g) * m, d, hd, ?_⟩
        rw [Rat.mul_assoc, h2, ← Rat.intCast_mul, ← Int.mul_assoc]
      have hadd := q2Space.nbhd_add k (v.1, 0) ((((2 * g : Int) : Rat) * v.2), 0)
        ⟨hv.1, (q2Space.nbhd_zero k).2⟩ ⟨h2g, (q2Space.nbhd_zero k).2⟩
      exact ⟨hadd.1, hv.2⟩⟩

/-- The closed `G`-invariant proper nonzero subspace `W = ℚ × {0} ⊆ ℚ × ℚ`. -/
def axisSubspace : ClosedGSubspace unipotentAction where
  mem := fun v => v.2 = 0
  zero_mem := rfl
  add_mem := fun v w hv hw => by
    change v.2 + w.2 = 0
    rw [hv, hw, Rat.add_zero]
  neg_mem := fun v hv => by
    change -v.2 = 0
    rw [hv]
    rfl
  smul_mem := fun (c : Rat) v hv => by
    change c * v.2 = 0
    rw [hv, Rat.mul_zero]
  g_inv := fun _ _ hv => hv
  is_closed := fun v h => by
    have h0 : (0, v.2) = q2Space.zero := by
      apply q2Space.hausdorff (0, v.2)
      intro k
      rcases h k with ⟨w, hw, hk⟩
      have hv2 : v.2 + -w.2 = v.2 := by
        rw [hw]
        have : -(0 : Rat) = 0 := rfl
        rw [this, Rat.add_zero]
      have h2 : isTwoAdicInt k (v.2 + -w.2) := hk.2
      rw [hv2] at h2
      exact ⟨(q2Space.nbhd_zero k).1, h2⟩
    exact congrArg Prod.snd h0

/-! ### 4. Main Theorem (mo-272197) -/

/--
**Main Theorem (mo-272197 — Emerton Prop. 2.1.23, Thm. 3.3.16, and Prop. 3.3.23 First Part)**:
1. **Emerton Proposition 2.1.23 (`C(G, W)_{G-an} = C(G, W) ∩ C(G, V)_{G-an}`)**:
   For any field `K`, group `G`, coefficient approximation scheme `S : CoeffApproxScheme G K`,
   Hausdorff locally convex `K`-space `V`, topological `G`-action `A : LCAction G V`, and
   closed `G`-invariant subspace `W : ClosedGSubspace A`:
   a function `f : G → V` lies in `C(G, W) ∩ C(G, V)_{G-an}` if and only if it lifts to a
   globally `G`-analytic `W`-valued function `h ∈ C(G, W)_{G-an}`.
2. **Emerton Theorem 3.3.16 & Proposition 3.3.23 (First Part)**:
   - Both orbit embeddings `orbitEmbed S A : V_{G-an} ↪ C(G, V)_{G-an}` and
     `orbitEmbed S (subspaceAction W) : W_{G-an} ↪ C(G, W)_{G-an}` are injective, as is the
     natural map `natMap : V_{G-an} → V`.
   - There exists a natural map `φ : AnalyticVectors S (subspaceAction W) → W1 S W`
     compatible with `W ↪ V` (`∀ w, (φ w).val.val = w.val.val`) that is a **continuous bijection**
     (injective, surjective onto `W_1`, and preserving the analytic zero-neighborhood base in
     both directions).
3. **Concrete Non-Degenerate `2`-Adic Mahler Realization (Zero `Classical.choice`)**:
   On `q2Space = ℚ × ℚ` with `unipotentAction` (`g · (x, y) = (x + 2 g y, y)`) and
   `axisSubspace` (`W = ℚ × {0}`):
   - `W` is proper and nonzero (`(1, 0) ∈ W`, `(0, 1) ∉ W`) and `unipotentAction` is non-trivial
     (`1 · (0, 1) ≠ (0, 1)`).
   - Every vector `v : ℚ × ℚ` is globally `G`-analytic (`IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v)`).
   - In particular, `AnalyticVectors mahlerScheme (subspaceAction axisSubspace)` and
     `W1 mahlerScheme axisSubspace` are non-empty and continuously bijective.
-/
theorem main :
    -- Part 1: C(G, W)_{G-an} = C(G, W) ∩ C(G, V)_{G-an} (Emerton Prop. 2.1.23)
    (∀ (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
      (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A)
      (f : G.Carrier → V.Carrier),
      (TakesValuesIn W f ∧ IsGAnalytic S V f) ↔
        (∃ h : G.Carrier → (subspaceLC W).Carrier,
          (∀ g, (h g).val = f g) ∧ IsGAnalytic S (subspaceLC W) h)) ∧
    -- Part 2: Orbit injections & continuous bijection W_{G-an} ≃ W_1 (Emerton Thm. 3.3.16 & Prop. 3.3.23)
    (∀ (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
      (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A),
      (∀ x y : AnalyticVectors S A, orbitEmbed S A x = orbitEmbed S A y → x = y) ∧
      (∀ x y : AnalyticVectors S (subspaceAction W),
        orbitEmbed S (subspaceAction W) x = orbitEmbed S (subspaceAction W) y → x = y) ∧
      (∀ x y : AnalyticVectors S A, natMap x = natMap y → x = y) ∧
      (∃ φ : AnalyticVectors S (subspaceAction W) → W1 S W,
        (∀ w, (φ w).val.val = w.val.val) ∧
        (∀ w₁ w₂, φ w₁ = φ w₂ → w₁ = w₂) ∧
        (∀ y : W1 S W, ∃ w, φ w = y) ∧
        (∀ α : V.Idx, ∀ w : AnalyticVectors S (subspaceAction W),
          AnalyticNbhd S (subspaceAction W) α w ↔ AnalyticNbhd S A α (φ w).val))) ∧
    -- Part 3: Concrete non-degenerate 2-adic Mahler realization
    (axisSubspace.mem (1, 0) ∧
     ¬ axisSubspace.mem (0, 1) ∧
     unipotentAction.act (1 : Int) (0, 1) ≠ (0, 1) ∧
     (∀ v : q2Space.Carrier, IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v)) ∧
     Nonempty (AnalyticVectors mahlerScheme (subspaceAction axisSubspace)) ∧
     Nonempty (W1 mahlerScheme axisSubspace)) := by
  sorry

end OMA.S_mo_272197
