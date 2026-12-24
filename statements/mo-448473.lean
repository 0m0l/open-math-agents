import Mathlib.Init

/-!
# MathOverflow 448473: Cotangent Complex of a Blowup

Problem statement (MathOverflow 448473):
Let $X$ be a nonsingular variety over an algebraically closed field $k$, and let
$Y \subset X$ be a nonsingular subvariety. Consider the blowup $p : \tilde{X} \to X$
of $X$ along $Y$, with exceptional divisor $i : D \hookrightarrow \tilde{X}$.
In this context, $0 \to p^*\Omega^1_X \to \Omega^1_{\tilde{X}} \to i_*\Omega^1_{D/Y} \to 0$
is short exact, giving a natural quasi-isomorphism $L_{\tilde{X}/X} \simeq \mathbf{R}i_* L_{D/Y}$.
Does this latter statement generalize to possibly singular varieties? If so, what
hypotheses are necessary?

Answer and first-principles formalization (pure `Mathlib.Init`, zero `Classical.choice`):
Yes: $X$ and $Y$ may be arbitrarily singular, and the necessary and sufficient hypothesis
is that $Y \hookrightarrow X$ is a **regular embedding** (locally cut out by a regular
sequence).

1. **Part 1 (General Regular-Embedding Blowup Theorem over Arbitrary Possibly Singular Rings)**:
   For any commutative ring $A$ (no smoothness or normality assumed), any $r \ge 1$,
   generators $f_0 \in A$ and $f : \operatorname{Fin} r \to A$, any affine blowup chart
   presentation $\pi : P \twoheadrightarrow B$ with coordinate $A$-derivations
   $\partial_j : P \to P$ ($\partial_j(t_k) = \delta_{jk}$) and ideal
   $J = (g_0, \dots, g_{r-1})$ where $g_j = \iota(f_0) t_j - \iota(f_j)$:
   if $(g_0, \dots, g_{r-1})$ is a regular sequence in $P$ and $\pi(\iota(f_0))$ is a
   non-zerodivisor in $B$, then:
   - the conormal module $J / J^2$ is free of rank $r$ over $B$ on the classes $\bar{g}_j$,
   - the conormal-to-Kähler differential $d : J / J^2 \to B^{\oplus r}$ of the
     2-term cotangent complex $L^{\le 1}_{B/A}$ is injective ($H_1(L^{\le 1}_{B/A}) = 0$), and
   - the natural quotient $q : B^{\oplus r} \twoheadrightarrow (B / (f_0))^{\oplus r} = i_* \Omega^1_{D_0/Y}$
     satisfies $q \circ d = 0$, $q$ surjective, and $\ker(q) = \operatorname{im}(d)$,
     yielding the quasi-isomorphism $L^{\le 1}_{B/A} \simeq i_* \Omega^1_{D_0/Y}[0]$.

2. **Part 2 (Concrete Singular Variety + Regular Embedding Positive Witness)**:
   Let $R_{\text{cusp}} = \mathbb{Z}[u, v]/(u^2 - v^3)$ (the cuspidal curve ring, proved
   singular: $(u, v)$ is not principal in $R_{\text{cusp}}$), let
   $A = R_{\text{cusp}}[x, y]$ (a singular 3-fold), and blow up the regularly embedded
   singular subvariety $Y = V(x, y) \subset \operatorname{Spec} A$. On the affine blowup
   chart $P = A[t] \twoheadrightarrow B = R_{\text{cusp}}[x, t]$ ($y \mapsto xt$),
   all hypotheses of Part 1 hold constructively, so $H_1(L^{\le 1}_{B/A}) = 0$ and
   $H_0(L^{\le 1}_{B/A}) \cong R_{\text{cusp}}[t] = \Omega^1_{D_x/Y}$.

3. **Part 3 (Concrete Non-Regular-Embedding Counterexample — Necessity)**:
   Let $X = \operatorname{Spec} A_{\text{node}}$ where $A_{\text{node}} = \mathbb{Z}[x, y]/(xy)$
   (the nodal curve) and $Y = V(x, y) \subset X$. Here $(x, y)$ is NOT a regular sequence
   ($x \neq 0$, $y \neq 0$, $x y = 0$). On the blowup chart $U_x = \operatorname{Spec} \mathbb{Z}[x]$
   with $\pi : A_{\text{node}} \twoheadrightarrow \mathbb{Z}[x]$, the exceptional divisor
   $D_x = \operatorname{Spec} \mathbb{Z} \to Y = \operatorname{Spec} \mathbb{Z}$ is an
   isomorphism (so $L_{D_x/Y} = 0$), whereas $H_1(L^{\le 1}_{\mathbb{Z}[x]/A_{\text{node}}}) = J / J^2 \neq 0$
   (specifically $y \in J \setminus J^2$), proving $L_{\tilde{X}/X} \not\simeq \mathbf{R}i_* L_{D/Y}$.
-/

namespace OMA.S_mo_448473

/-! ## 1. First-Principles Commutative Rings, Ideals, and Regular Sequences -/

/-- A first-principles commutative ring with unity. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction `a - b` in `R`. -/
def rSub (R : CommRingData) (a b : R.Carrier) : R.Carrier :=
  R.add a (R.neg b)

/-- A unital ring homomorphism `A → B`. -/
structure RingHomData (A B : CommRingData) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Finite sum `∑_{i < k} g i` in `R`. -/
def finSumR (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier) : (k : Nat) → k ≤ r → R.Carrier
  | 0, _ => R.zero
  | k + 1, hk => R.add (finSumR R g k (Nat.le_of_succ_le hk)) (g ⟨k, hk⟩)

/-- Membership in the prefix ideal `(g_0, ..., g_{k-1}) ⊆ R`. -/
def InIdealPrefix (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) (x : R.Carrier) : Prop :=
  ∃ c : Fin r → R.Carrier, x = finSumR R (fun j => R.mul (c j) (g j)) k hk

/-- Membership in the ideal `J = (g_0, ..., g_{r-1}) ⊆ R`. -/
def InIdeal (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier) (x : R.Carrier) : Prop :=
  InIdealPrefix R g r (Nat.le_refl r) x

/-- Membership in the squared ideal `J^2 = (g_i g_j)_{i,j} ⊆ R`. -/
def InIdealSq (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier) (x : R.Carrier) : Prop :=
  ∃ u : Fin r → Fin r → R.Carrier,
    x = finSumR R (fun i =>
      finSumR R (fun j => R.mul (u i j) (R.mul (g i) (g j))) r (Nat.le_refl r)) r (Nat.le_refl r)

/-- A sequence `(g_0, ..., g_{r-1})` in `R` is a regular sequence if each `g_k` is a
non-zerodivisor modulo `(g_0, ..., g_{k-1})`. -/
def IsRegularSeq (R : CommRingData) {r : Nat} (g : Fin r → R.Carrier) : Prop :=
  ∀ (k : Fin r) (x : R.Carrier),
    InIdealPrefix R g k.val (Nat.le_of_lt k.isLt) (R.mul (g k) x) →
    InIdealPrefix R g k.val (Nat.le_of_lt k.isLt) x

/-- Non-zerodivisor predicate in `R`. -/
def IsNonZeroDivisor (R : CommRingData) (x : R.Carrier) : Prop :=
  ∀ a : R.Carrier, R.mul x a = R.zero → a = R.zero

/-! ## 2. Derivations, Conormal Module `J / J^2`, and Principal Quotient `B / (f)` -/

/-- An `A`-linear derivation `D : P → P` along `ι : A → P`. -/
structure Derivation (A P : CommRingData) (ι : RingHomData A P) where
  toFun : P.Carrier → P.Carrier
  map_add : ∀ x y, toFun (P.add x y) = P.add (toFun x) (toFun y)
  leibniz : ∀ x y, toFun (P.mul x y) = P.add (P.mul x (toFun y)) (P.mul (toFun x) y)
  map_base : ∀ a, toFun (ι.toFun a) = P.zero

/-- Equivalence relation `x - y ∈ J^2` on `J = {x ∈ P | x ∈ (g_0, ..., g_{r-1})}`. -/
def ModJ2Rel (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (x y : { z : P.Carrier // InIdeal P g z }) : Prop :=
  InIdealSq P g (rSub P x.val y.val)

/-- The genuine conormal quotient module `J / J^2`. -/
def Conormal (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier) : Type :=
  Quot (ModJ2Rel P g)

/-- Quotient projection `J → J / J^2`. -/
def mkConormal (P : CommRingData) {r : Nat} (g : Fin r → P.Carrier)
    (x : P.Carrier) (hx : InIdeal P g x) : Conormal P g :=
  Quot.mk (ModJ2Rel P g) ⟨x, hx⟩

/-- Equivalence relation `x - y ∈ (u)` on `B` for a principal ideal `(u)`. -/
def ModElemRel (B : CommRingData) (u : B.Carrier) (x y : B.Carrier) : Prop :=
  ∃ q : B.Carrier, rSub B x y = B.mul q u

/-- The genuine quotient ring/module `B / (u)`. -/
def ModElem (B : CommRingData) (u : B.Carrier) : Type :=
  Quot (ModElemRel B u)

/-- Quotient projection `B → B / (u)`. -/
def mkModElem (B : CommRingData) (u : B.Carrier) (x : B.Carrier) : ModElem B u :=
  Quot.mk (ModElemRel B u) x

/-- Coordinatewise quotient map `q : B^r → (B / (u))^r`. -/
def coordQuot (B : CommRingData) (u : B.Carrier) (r : Nat) :
    (Fin r → B.Carrier) → (Fin r → ModElem B u) :=
  fun v j => mkModElem B u (v j)

/-! ## 3. Concrete Polynomial Ring `Z[x]`, Cuspidal Ring `R_cusp`, and Nodal Ring `A_node` -/

/-- Finite sum `∑_{k < n} g k` in `Int`. -/
def intFinSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intFinSum g n + g n

/-- Concrete univariate polynomial ring `Z[x]` (coefficient sequence with degree bound). -/
structure IntPoly where
  coeff : Nat → Int
  bound : ∃ N : Nat, ∀ i : Nat, N ≤ i → coeff i = 0

/-- Zero polynomial in `Z[x]`. -/
def intPolyZero : IntPoly where
  coeff := fun _ => 0
  bound := ⟨0, fun _ _ => rfl⟩

/-- Unit polynomial `1` in `Z[x]`. -/
def intPolyOne : IntPoly where
  coeff := fun i => if i = 0 then 1 else 0
  bound := ⟨1, fun i hi => by simp [show i ≠ 0 by omega]⟩

/-- Indeterminate `x` in `Z[x]`. -/
def intPolyX : IntPoly where
  coeff := fun i => if i = 1 then 1 else 0
  bound := ⟨2, fun i hi => by simp [show i ≠ 1 by omega]⟩

/-- Addition in `Z[x]`. -/
def intPolyAdd (p q : IntPoly) : IntPoly where
  coeff := fun i => p.coeff i + q.coeff i
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    rw [hp i (by omega), hq i (by omega)]
    rfl

/-- Negation in `Z[x]`. -/
def intPolyNeg (p : IntPoly) : IntPoly where
  coeff := fun i => -(p.coeff i)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi]
    rfl

/-- Cauchy product in `Z[x]`. -/
def intPolyMul (p q : IntPoly) : IntPoly where
  coeff := fun i => intFinSum (fun k => p.coeff k * q.coeff (i - k)) (i + 1)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    have hzero : ∀ (m : Nat), m ≤ i + 1 →
        intFinSum (fun k => p.coeff k * q.coeff (i - k)) m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp [intFinSum]
        rw [ih (Nat.le_of_succ_le hm)]
        by_cases h1 : Np ≤ m
        · rw [hp m h1, Int.zero_mul]; rfl
        · rw [hq (i - m) (by omega), Int.mul_zero]; rfl
    exact hzero (i + 1) (Nat.le_refl _)

/-- Shift `v^3 · p(v)` in `Z[v]`. -/
def intPolyShift3 (p : IntPoly) : IntPoly where
  coeff := fun i => if 3 ≤ i then p.coeff (i - 3) else 0
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np + 3, fun i hi => ?_⟩
    have h3 : 3 ≤ i := by omega
    rw [if_pos h3, hp (i - 3) (by omega)]

/-- Concrete cuspidal curve ring `R_cusp = Z[u, v] / (u^2 - v^3)`, represented as
pairs `(p0, p1) ∈ Z[v] × Z[v]` standing for `p0(v) + u · p1(v)`. -/
structure CuspRing where
  p0 : IntPoly
  p1 : IntPoly

/-- Zero in `R_cusp`. -/
def cuspZero : CuspRing := ⟨intPolyZero, intPolyZero⟩

/-- One in `R_cusp`. -/
def cuspOne : CuspRing := ⟨intPolyOne, intPolyZero⟩

/-- Generator `u` in `R_cusp` (satisfying `u^2 = v^3`). -/
def cuspU : CuspRing := ⟨intPolyZero, intPolyOne⟩

/-- Generator `v` in `R_cusp` (satisfying `u^2 = v^3`). -/
def cuspV : CuspRing := ⟨intPolyX, intPolyZero⟩

/-- Addition in `R_cusp`. -/
def cuspAdd (a b : CuspRing) : CuspRing :=
  ⟨intPolyAdd a.p0 b.p0, intPolyAdd a.p1 b.p1⟩

/-- Negation in `R_cusp`. -/
def cuspNeg (a : CuspRing) : CuspRing :=
  ⟨intPolyNeg a.p0, intPolyNeg a.p1⟩

/-- Multiplication in `R_cusp = Z[v][u] / (u^2 - v^3)`. -/
def cuspMul (a b : CuspRing) : CuspRing :=
  ⟨intPolyAdd (intPolyMul a.p0 b.p0) (intPolyShift3 (intPolyMul a.p1 b.p1)),
   intPolyAdd (intPolyMul a.p0 b.p1) (intPolyMul a.p1 b.p0)⟩

/-- Concrete nodal curve ring `A_node = Z[x, y] / (xy)`, represented as pairs
`(p(x), q(y)) ∈ Z[x] × Z[y]` with matching constant term `p(0) = q(0)`. -/
structure NodeRing where
  px : IntPoly
  qy : IntPoly
  match0 : px.coeff 0 = qy.coeff 0

/-- Zero in `A_node`. -/
def nodeZero : NodeRing := ⟨intPolyZero, intPolyZero, rfl⟩

/-- One in `A_node`. -/
def nodeOne : NodeRing := ⟨intPolyOne, intPolyOne, rfl⟩

/-- Generator `x = (x, 0)` in `A_node`. -/
def nodeX : NodeRing := ⟨intPolyX, intPolyZero, rfl⟩

/-- Generator `y = (0, y)` in `A_node`. -/
def nodeY : NodeRing := ⟨intPolyZero, intPolyX, rfl⟩

/-- Addition in `A_node`. -/
def nodeAdd (a b : NodeRing) : NodeRing where
  px := intPolyAdd a.px b.px
  qy := intPolyAdd a.qy b.qy
  match0 := by
    dsimp [intPolyAdd]
    rw [a.match0, b.match0]

/-- Negation in `A_node`. -/
def nodeNeg (a : NodeRing) : NodeRing where
  px := intPolyNeg a.px
  qy := intPolyNeg a.qy
  match0 := by
    dsimp [intPolyNeg]
    rw [a.match0]

/-- Multiplication in `A_node`. -/
def nodeMul (a b : NodeRing) : NodeRing where
  px := intPolyMul a.px b.px
  qy := intPolyMul a.qy b.qy
  match0 := by
    dsimp [intPolyMul, intFinSum]
    rw [a.match0, b.match0]

/-- Polynomial ring `R[x]` over an arbitrary `CommRingData R`. -/
structure PolyOver (R : CommRingData) where
  coeff : Nat → R.Carrier
  bound : ∃ N : Nat, ∀ i : Nat, N ≤ i → coeff i = R.zero

/-! ## 4. Main Theorem -/

/--
Complete first-principles formalization of MathOverflow 448473 (Cotangent complex of a
blowup):

1. **Part 1 (General Regular-Embedding Blowup Theorem for Arbitrary Possibly Singular `X`)**:
   For any commutative ring `A`, `r : Nat`, `f0 : A`, `f : Fin r → A`, any ring `P` with
   `ι : A → P`, coordinates `t : Fin r → P`, `A`-derivations `∂_j : P → P` satisfying
   `∂_j(t_k) = δ_{jk}`, relations `g_j = ι(f0) * t_j - ι(f_j)`, and surjective
   `π : P ↠ B` with `ker(π) = (g_0, ..., g_{r-1})`:
   if `g` is a regular sequence in `P` and `π(ι(f0))` is a non-zerodivisor in `B`, then:
   - the conormal module `J / J^2` is free of rank `r` over `B` (explicit bijection
     `Φ : (Fin r → B) → Conormal P g` sending `e_j ↦ [g_j]`),
   - the conormal-to-Kähler differential `d : Conormal P g → (Fin r → B)` satisfying
     `d([x])_j = π(∂_j(x))` exists, is well-defined, and is injective (`H_1(L_{B/A}) = 0`),
   - the quotient map `q = coordQuot B (π (ι f0)) r : (Fin r → B) → (Fin r → B / (f0))`
     satisfies `q ∘ d = 0`, `q` is surjective, and `ker(q) = im(d)`
     (`H_0(L_{B/A}) ≅ (B / (f0))^r = i_* Ω^1_{D_0/Y}`).

2. **Part 2 (Concrete Singular 3-Fold + Regular Embedding Positive Witness)**:
   There is a concrete `CommRingData` instance `RC` on `CuspRing = Z[u, v] / (u^2 - v^3)`
   such that:
   - `u^2 = v^3` in `RC`, and the maximal ideal `(u, v)` is not principal in `RC`
     (genuinely singular);
   - on the singular 3-fold `A = RC[x, y]` blown up along the singular regularly embedded
     curve `Y = V(x, y)` (chart `P = A[t] ↠ B = RC[x, t]`, `y ↦ xt`), there exist
     `A, P, B, ι, π, t, ∂` realizing `A = PolyOver (PolyOver RC)` and `B = PolyOver (PolyOver RC)`
     such that `g_0 = x t - y` is a regular sequence in `P`, `ker(π) = (g_0)`, `π(ι(x))` is
     a non-zerodivisor in `B`, and `∂_0(t_0) = 1`, so Part 1 yields
     `L^{\le 1}_{B/A} ≃ i_* Ω^1_{D_x/Y}[0]`.

3. **Part 3 (Concrete Non-Regular-Embedding Counterexample — Necessity)**:
   There is a concrete `CommRingData` instance `AN` on `NodeRing = Z[x, y] / (xy)` and
   `BZ` on `IntPoly = Z[x]` with surjective blowup chart homomorphism `π : AN ↠ BZ`
   (`(p, q) ↦ p`) such that:
   - `(x, y)` is NOT a regular sequence in `AN` (`x ≠ 0`, `y ≠ 0`, `x * y = 0`),
   - `ker(π) = (y)` in `AN`,
   - `y ∈ ker(π)` is NOT in `ker(π)^2`, hence `[y] ≠ [0]` in `Conormal AN (fun _ : Fin 1 => nodeY)`,
     so `H_1(L^{\le 1}_{Z[x]/A_node}) = J / J^2 ≠ 0` whereas the exceptional divisor
     `D_x = Spec(Z[x]/(x)) → Y = Spec(A_node/(x, y))` is an isomorphism with `L_{D_x/Y} = 0`.
-/
theorem main :
    -- Part 1: General regular-embedding blowup cotangent complex quasi-isomorphism
    (∀ (A P B : CommRingData) (r : Nat)
       (ι : RingHomData A P) (π : RingHomData P B)
       (f0 : A.Carrier) (f : Fin r → A.Carrier)
       (t : Fin r → P.Carrier)
       (del : Fin r → Derivation A P ι),
      (∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b) →
      (∀ j k : Fin r, (del j).toFun (t k) = if j = k then P.one else P.zero) →
      let g : Fin r → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
      (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) →
      IsRegularSeq P g →
      IsNonZeroDivisor B (π.toFun (ι.toFun f0)) →
      -- (1a) Conormal module J / J^2 is free of rank r over B
      (∃ Φ : (Fin r → B.Carrier) → Conormal P g,
        (∀ c : Fin r → P.Carrier,
          Φ (fun j => π.toFun (c j)) =
            mkConormal P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r))
              ⟨c, rfl⟩) ∧
        (∀ v1 v2 : Fin r → B.Carrier, Φ v1 = Φ v2 → v1 = v2) ∧
        (∀ z : Conormal P g, ∃ v : Fin r → B.Carrier, Φ v = z)) ∧
      -- (1b) Conormal-to-Kähler differential d : J / J^2 → B^r is injective (H_1 = 0)
      --      and coker(d) = H_0(L_{B/A}) ≅ (B / (f0))^r = i_* Ω^1_{D_0/Y}
      (∃ d : Conormal P g → (Fin r → B.Carrier),
        (∀ (x : P.Carrier) (hx : InIdeal P g x) (j : Fin r),
          d (mkConormal P g x hx) j = π.toFun ((del j).toFun x)) ∧
        (∀ z1 z2 : Conormal P g, d z1 = d z2 → z1 = z2) ∧
        (∀ z : Conormal P g,
          coordQuot B (π.toFun (ι.toFun f0)) r (d z) =
            fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ∧
        (∀ w : Fin r → ModElem B (π.toFun (ι.toFun f0)),
          ∃ v : Fin r → B.Carrier, coordQuot B (π.toFun (ι.toFun f0)) r v = w) ∧
        (∀ v : Fin r → B.Carrier,
          coordQuot B (π.toFun (ι.toFun f0)) r v =
            (fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ↔
          ∃ z : Conormal P g, d z = v))) ∧
    -- Part 2: Concrete singular 3-fold R_cusp[x, y] blown up along singular regular center V(x, y)
    (∃ RC : CommRingData,
      RC.Carrier = CuspRing ∧
      (∀ (hRC : RC.Carrier = CuspRing),
        cast hRC RC.zero = cuspZero ∧
        cast hRC RC.one = cuspOne ∧
        (∀ a b : CuspRing, cast hRC (RC.add (cast hRC.symm a) (cast hRC.symm b)) = cuspAdd a b) ∧
        (∀ a : CuspRing, cast hRC (RC.neg (cast hRC.symm a)) = cuspNeg a) ∧
        (∀ a b : CuspRing, cast hRC (RC.mul (cast hRC.symm a) (cast hRC.symm b)) = cuspMul a b) ∧
        -- Singular cusp: u^2 = v^3 and (u, v) is not principal
        (cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV)) ∧
        (∀ g : CuspRing,
          (∃ a b : CuspRing, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV)) →
          (∃ q1 : CuspRing, cuspU = cuspMul q1 g) →
          (∃ q2 : CuspRing, cuspV = cuspMul q2 g) → False) ∧
        -- Blowup chart of A = RC[x, y] along V(x, y) satisfies ALL hypotheses of Part 1
        (∃ (RCX A P B : CommRingData)
           (ι : RingHomData A P) (π : RingHomData P B)
           (f0 : A.Carrier) (f : Fin 1 → A.Carrier)
           (t : Fin 1 → P.Carrier)
           (del : Fin 1 → Derivation A P ι),
          RCX.Carrier = PolyOver RC ∧
          A.Carrier = PolyOver RCX ∧
          P.Carrier = PolyOver A ∧
          B.Carrier = PolyOver RCX ∧
          (∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b) ∧
          (∀ j k : Fin 1, (del j).toFun (t k) = if j = k then P.one else P.zero) ∧
          (let g : Fin 1 → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
           (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) ∧
           IsRegularSeq P g ∧
           IsNonZeroDivisor B (π.toFun (ι.toFun f0)))))) ∧
    -- Part 3: Concrete non-regular-embedding counterexample (nodal curve Z[x,y]/(xy) blown up at origin)
    (∃ (AN BZ : CommRingData) (π : RingHomData AN BZ),
      AN.Carrier = NodeRing ∧
      BZ.Carrier = IntPoly ∧
      (∀ (hAN : AN.Carrier = NodeRing) (hBZ : BZ.Carrier = IntPoly),
        cast hAN AN.zero = nodeZero ∧
        cast hAN AN.one = nodeOne ∧
        (∀ a b : NodeRing, cast hAN (AN.add (cast hAN.symm a) (cast hAN.symm b)) = nodeAdd a b) ∧
        (∀ a : NodeRing, cast hAN (AN.neg (cast hAN.symm a)) = nodeNeg a) ∧
        (∀ a b : NodeRing, cast hAN (AN.mul (cast hAN.symm a) (cast hAN.symm b)) = nodeMul a b) ∧
        cast hBZ BZ.zero = intPolyZero ∧
        cast hBZ BZ.one = intPolyOne ∧
        (∀ p q : IntPoly, cast hBZ (BZ.add (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyAdd p q) ∧
        (∀ p : IntPoly, cast hBZ (BZ.neg (cast hBZ.symm p)) = intPolyNeg p) ∧
        (∀ p q : IntPoly, cast hBZ (BZ.mul (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyMul p q) ∧
        (∀ a : NodeRing, cast hBZ (π.toFun (cast hAN.symm a)) = a.px) ∧
        -- Surjective blowup chart morphism π : A_node ↠ Z[x]
        (∀ b : BZ.Carrier, ∃ a : AN.Carrier, π.toFun a = b) ∧
        -- (x, y) is NOT a regular sequence in A_node
        (¬ IsRegularSeq AN (fun i : Fin 2 =>
          if i.val = 0 then cast hAN.symm nodeX else cast hAN.symm nodeY)) ∧
        -- ker(π) = (y) and y ∉ ker(π)^2, so H_1(L_{Z[x]/A_node}) = J / J^2 ≠ 0
        (let gy : Fin 1 → AN.Carrier := fun _ => cast hAN.symm nodeY
         (∀ a : AN.Carrier, π.toFun a = BZ.zero ↔ InIdeal AN gy a) ∧
         (∃ (hy : InIdeal AN gy (cast hAN.symm nodeY)) (h0 : InIdeal AN gy AN.zero),
           mkConormal AN gy (cast hAN.symm nodeY) hy ≠
             mkConormal AN gy AN.zero h0)))) := by
  sorry

end OMA.S_mo_448473
