import Mathlib.Init

/-!
# Discrepancy of a Divisor Over a Different Model (MO 430042 / Kollár–Mori Lemma 2.30)

Question (MO 430042):
Let $f : Y \to X$ be a proper birational morphism between normal varieties, and let
$\Delta_Y, \Delta_X$ be $\mathbb{Q}$-divisors on $Y, X$ such that
$$K_Y + \Delta_Y \equiv f^*(K_X + \Delta_X) \quad \text{and} \quad f_* \Delta_Y = \Delta_X.$$
Kollár–Mori Lemma 2.30 asserts that for any divisor $F$ over $X$,
$a(F, Y, \Delta_Y) = a(F, X, \Delta_X)$.
1. If $F$ is a divisor on a model $g : Z \to X$ that does not factor through $f : Y \to X$,
   how is $a(F, Y, \Delta_Y)$ defined?
2. How do we prove $a(F, Y, \Delta_Y) = a(F, X, \Delta_X)$ when $g$ does not factor through $f$?

Mathematical answer formalized from first principles in pure `Mathlib.Init`:
1. **Negativity Lemma & Pushforward-Zero Criterion (Kollár–Mori Lemma 3.39)**:
   On any finite exceptional divisor lattice $\mathbb{Z}^r$ with a symmetric, off-diagonally
   non-negative, negative-definite intersection matrix $M$:
   - If $(M v)_i \le 0$ for all $i$ ($-v$ is $f$-nef), then $v_i \ge 0$ for all $i$ ($v$ is effective).
   - In particular, if $v$ is $f$-exceptional and numerically $f$-trivial ($(M v)_i = 0$ for all $i$),
     then $v = 0$. Applied to $D = (K_Y + \Delta_Y) - f^*(K_X + \Delta_X)$ (which is $f$-exceptional
     since $f_* \Delta_Y = \Delta_X$), this upgrades $K_Y + \Delta_Y \equiv_f f^*(K_X + \Delta_X)$
     to exact equality $K_Y + \Delta_Y = f^*(K_X + \Delta_X)$.
2. **Common Dominating Models, Well-Definedness of $a(F, Y, \Delta_Y)$, and Lemma 2.30**:
   A divisor $F$ over $X$ is a divisorial valuation of $K(X) \cong K(Y)$. Even when $g : Z \to X$
   carrying $F$ does not factor through $f : Y \to X$, one chooses a common dominating proper
   birational model $W$ with $p : W \to Z$, $q : W \to Y$, and $g \circ p = f \circ q$. Because a
   proper birational morphism is an isomorphism at the generic point of any prime divisor on a
   normal target, $F$ lifts to a prime divisor on $W$, and $a(F, Y, \Delta_Y)$ is defined as
   $\operatorname{coeff}_F(K_W - q^*(K_Y + \Delta_Y))$. We prove:
   - **Well-definedness**: any two models $W_1, W_2$ dominating $Y$ on which $F$ is a divisor
     yield the exact same discrepancy (via a common domination $W_3$).
   - **Kollár–Mori Lemma 2.30**: whenever $K_Y + \Delta_Y = f^*(K_X + \Delta_X)$, for any divisor
     $F$ on any model $g : Z \to X$ (without assuming $g$ factors through $f$), passing to a common
     domination $W$ yields $a(F, Y, \Delta_Y) = a(F, X, \Delta_X)$.
3. **Explicit Non-Factoring Toric Blowup Witness on $\mathbb{A}^2$**:
   Let $X = \mathbb{A}^2$ ($\Delta_X = 0$), $f : Y = \mathrm{Bl}_0(\mathbb{A}^2) \to X$ with
   exceptional divisor $E$ (ray $(1,1)$, $\Delta_Y = -E$), and $g : Z = \mathrm{Bl}_{(1,2)}(\mathbb{A}^2) \to X$
   with $(1,2)$-weighted blowup divisor $F$ (ray $(1,2)$). We prove:
   - Neither fan refines the other ($g$ does not factor through $f$, and $f$ does not factor through $g$);
   - The common resolution $W = \mathrm{Bl}_P(Y)$ (rays $(1,0),(1,1),(1,2),(0,1)$) has intersection
     matrix $M_W = \begin{pmatrix} -2 & 1 \\ 1 & -1 \end{pmatrix}$ which is symmetric, off-diagonally
     non-negative, and negative definite;
   - $q^* E = E_W + F_W$ satisfies $(q^* E) \cdot F_W = 0$ and $(q^* E) \cdot E_W = -1$, and
     $a(F, Y, \Delta_Y) = 2 = a(F, X, \Delta_X)$, whereas $a(F, Y, 0) = 1 \ne 2$.
-/

namespace OMA.S_mo_430042

/-! ## Part 1: Negativity Lemma on Negative-Definite Exceptional Intersection Lattices -/

/-- Finite sum of an integer-valued function on `Fin r`. -/
def finSum : {r : Nat} → (Fin r → Int) → Int
  | 0, _ => 0
  | r + 1, f => finSum (fun i : Fin r => f i.castSucc) + f ⟨r, Nat.lt_succ_self r⟩

/-- Matrix-vector product `(M v)_i = ∑_j M i j * v j`. -/
def matVec {r : Nat} (M : Fin r → Fin r → Int) (v : Fin r → Int) (i : Fin r) : Int :=
  finSum (fun j => M i j * v j)

/-- Bilinear intersection pairing `u^T M v = ∑_i u_i * (M v)_i`. -/
def bilinForm {r : Nat} (M : Fin r → Fin r → Int) (u v : Fin r → Int) : Int :=
  finSum (fun i => u i * matVec M v i)

/-- A symmetric, off-diagonally non-negative, negative-definite intersection matrix on `r`
    exceptional prime divisors (modeling the intersection form of `f`-exceptional divisors). -/
structure ExceptionalIntersection (r : Nat) where
  M : Fin r → Fin r → Int
  symm : ∀ i j, M i j = M j i
  off_diag_nonneg : ∀ i j, i ≠ j → 0 ≤ M i j
  neg_semidef : ∀ v, bilinForm M v v ≤ 0
  neg_def : ∀ v, bilinForm M v v = 0 → ∀ i, v i = 0

/-! ## Part 2: Birational Models, Common Dominance, and Discrepancy Invariance -/

/-- An additive abelian group for divisor coefficients (modeling `ℚ`-divisors). -/
structure AbGroupData where
  El : Type
  zero : El
  add : El → El → El
  neg : El → El
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Subtraction `a - b` in an `AbGroupData`. -/
def abSub (G : AbGroupData) (a b : G.El) : G.El :=
  G.add a (G.neg b)

/-- A category of normal proper birational models over a base normal variety `X`,
    equipped with divisorial valuations `Val`, `ℚ`-divisor groups `Divs Z`, canonical
    divisors `K Z`, functorial pullbacks `pb`, and the codimension-1 generic-point
    isomorphism law for proper birational morphisms. -/
structure BirationalSystem where
  Coeff : AbGroupData
  Model : Type
  Val : Type
  Mor : Model → Model → Type
  idMor : ∀ Z, Mor Z Z
  compMor : ∀ {W Z Y}, Mor Z Y → Mor W Z → Mor W Y
  /-- Any two models `Z, Y` over a common base `X` admit a common dominating model `W`
      making the square commute (`g ∘ p = f ∘ q`). -/
  commonDom : ∀ {X Z Y : Model} (g : Mor Z X) (f : Mor Y X),
    ∃ (W : Model) (p : Mor W Z) (q : Mor W Y), compMor g p = compMor f q
  Divs : Model → Type
  divAdd : ∀ {Z}, Divs Z → Divs Z → Divs Z
  divNeg : ∀ {Z}, Divs Z → Divs Z
  K : ∀ Z, Divs Z
  pb : ∀ {W Z}, Mor W Z → Divs Z → Divs W
  pb_id : ∀ {Z} (D : Divs Z), pb (idMor Z) D = D
  pb_comp : ∀ {W Z Y} (f : Mor Z Y) (q : Mor W Z) (D : Divs Y),
    pb (compMor f q) D = pb q (pb f D)
  pb_add : ∀ {W Z} (p : Mor W Z) (D1 D2 : Divs Z),
    pb p (divAdd D1 D2) = divAdd (pb p D1) (pb p D2)
  pb_neg : ∀ {W Z} (p : Mor W Z) (D : Divs Z),
    pb p (divNeg D) = divNeg (pb p D)
  /-- Whether divisorial valuation `F` is realized as a prime divisor on model `Z`. -/
  IsDivisorOn : Val → Model → Prop
  /-- Coefficient of prime divisor `F` in a divisor `D` on model `Z`. -/
  coeff : ∀ {Z}, Val → Divs Z → Coeff.El
  coeff_add : ∀ {Z} (F : Val) (D1 D2 : Divs Z),
    coeff F (divAdd D1 D2) = Coeff.add (coeff F D1) (coeff F D2)
  coeff_neg : ∀ {Z} (F : Val) (D : Divs Z),
    coeff F (divNeg D) = Coeff.neg (coeff F D)
  /-- Proper birational morphisms are isomorphisms at codimension-1 points of normal
      targets: if `F` is a prime divisor on `Z` and `p : W → Z` is proper birational,
      then `F` lifts to a prime divisor on `W`, `coeff_F(K_W - p^* K_Z) = 0`, and
      `coeff_F(p^* D) = coeff_F(D)`. -/
  lift_divisor : ∀ {W Z}, Mor W Z → ∀ (F : Val), IsDivisorOn F Z → IsDivisorOn F W
  ramif_zero_on_strict : ∀ {W Z} (p : Mor W Z) (F : Val),
    IsDivisorOn F Z →
    abSub Coeff (coeff F (K W)) (coeff F (pb p (K Z))) = Coeff.zero
  coeff_pb_on_strict : ∀ {W Z} (p : Mor W Z) (F : Val) (D : Divs Z),
    IsDivisorOn F Z → coeff F (pb p D) = coeff F D

/-- Discrepancy `a(F, Y, Δ_Y)` computed on a dominating model `q : W → Y` carrying `F`:
    `coeff_F(K_W - q^*(K_Y + Δ_Y))`. -/
def discrepVia (B : BirationalSystem) {W Y : B.Model}
    (q : B.Mor W Y) (ΔY : B.Divs Y) (F : B.Val) : B.Coeff.El :=
  abSub B.Coeff (B.coeff F (B.K W)) (B.coeff F (B.pb q (B.divAdd (B.K Y) ΔY)))

/-! ## Part 3: Concrete Non-Factoring Toric Blowup Witness on `𝔸²` -/

/-- A 2D lattice ray `(a, b) ∈ ℤ × ℤ`. -/
abbrev Ray2 := Int × Int

/-- A toric model over `𝔸²` given by its list of primitive rays in the first quadrant. -/
def fanY : List Ray2 := [(1, 0), (1, 1), (0, 1)]
def fanZ : List Ray2 := [(1, 0), (1, 2), (0, 1)]
def fanW : List Ray2 := [(1, 0), (1, 1), (1, 2), (0, 1)]

/-- Fan refinement relation: every ray of the target fan appears in the dominating fan. -/
def FanRefines (dom tgt : List Ray2) : Prop :=
  ∀ r : Ray2, r ∈ tgt → r ∈ dom

/-- Intersection matrix `M_W = [[-2, 1], [1, -1]]` on `(E_W, F_W)` for `W = Bl_P(Bl_0(𝔸²))`. -/
def matW : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => -2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1

/-- Exceptional divisor `q^* E = E_W + F_W` on `W` (coordinates `(1, 1)`). -/
def pullbackE : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1

/-- Relative canonical divisor `K_W - q^* K_Y = F_W` on `W` (coordinates `(0, 1)`). -/
def relCanWY : Fin 2 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Relative discrepancy divisor `K_W - q^*(K_Y + Δ_Y) = (K_W - q^* K_Y) - q^*(-E) = E_W + 2 F_W`. -/
def relDiscrepWY : Fin 2 → Int :=
  fun i => relCanWY i + pullbackE i

/-- Toric discrepancy of a ray `(a, b)` over `(𝔸², 0)`: `a + b - 1`. -/
def toricDiscrepA2 (r : Ray2) : Int :=
  r.1 + r.2 - 1

/-! ## Main Theorem -/

/-- Main theorem for MO 430042 (Kollár–Mori Lemma 2.30):
    1. **Negativity Lemma & Pushforward-Zero Criterion**:
       On any negative-definite exceptional intersection lattice `E : ExceptionalIntersection r`:
       - If `(E.M v)_i ≤ 0` for all `i`, then `v_i ≥ 0` for all `i`.
       - If `(E.M v)_i = 0` for all `i`, then `v_i = 0` for all `i`.
    2. **Well-Definedness of `a(F, Y, Δ_Y)` via Common Dominance**:
       In any `BirationalSystem`, if `q1 : W1 → Y` and `q2 : W2 → Y` are two models dominating `Y`
       with `IsDivisorOn F W1` and `IsDivisorOn F W2`, then
       `discrepVia B q1 ΔY F = discrepVia B q2 ΔY F`.
    3. **Kollár–Mori Lemma 2.30 Without Factoring**:
       For any proper birational morphism `f : Y → X` with `K_Y + Δ_Y = f^*(K_X + Δ_X)` and any
       divisor `F` on any model `g : Z → X` (not assumed to factor through `f`), there exists a
       common dominating model `W` with `p : W → Z`, `q : W → Y`, `g ∘ p = f ∘ q`, `IsDivisorOn F W`,
       such that
       `discrepVia B q ΔY F = discrepVia B (g ∘ p) ΔX F` and
       `discrepVia B (g ∘ p) ΔX F = discrepVia B g ΔX F`.
    4. **Explicit Non-Factoring Toric Blowup Witness on `𝔸²`**:
       - `¬ FanRefines fanZ fanY` and `¬ FanRefines fanY fanZ`, while `FanRefines fanW fanY` and
         `FanRefines fanW fanZ`;
       - `matW` defines a valid `ExceptionalIntersection 2` on `(E_W, F_W)`;
       - `matVec matW pullbackE ⟨1, _⟩ = 0` and `matVec matW pullbackE ⟨0, _⟩ = -1`;
       - `relDiscrepWY ⟨1, _⟩ = toricDiscrepA2 (1, 2)` (both equal `2`), whereas
         `relCanWY ⟨1, _⟩ ≠ toricDiscrepA2 (1, 2)` (`1 ≠ 2`). -/
theorem main :
    (∀ (r : Nat) (E : ExceptionalIntersection r) (v : Fin r → Int),
      ((∀ i, matVec E.M v i ≤ 0) → ∀ i, 0 ≤ v i) ∧
      ((∀ i, matVec E.M v i = 0) → ∀ i, v i = 0)) ∧
    (∀ (B : BirationalSystem) (Y W1 W2 : B.Model)
      (q1 : B.Mor W1 Y) (q2 : B.Mor W2 Y) (ΔY : B.Divs Y) (F : B.Val),
      B.IsDivisorOn F W1 → B.IsDivisorOn F W2 →
      discrepVia B q1 ΔY F = discrepVia B q2 ΔY F) ∧
    (∀ (B : BirationalSystem) (X Y Z : B.Model)
      (f : B.Mor Y X) (g : B.Mor Z X) (ΔY : B.Divs Y) (ΔX : B.Divs X) (F : B.Val),
      B.divAdd (B.K Y) ΔY = B.pb f (B.divAdd (B.K X) ΔX) →
      B.IsDivisorOn F Z →
      ∃ (W : B.Model) (p : B.Mor W Z) (q : B.Mor W Y),
        B.compMor g p = B.compMor f q ∧
        B.IsDivisorOn F W ∧
        discrepVia B q ΔY F = discrepVia B (B.compMor g p) ΔX F ∧
        discrepVia B (B.compMor g p) ΔX F = discrepVia B g ΔX F) ∧
    (¬ FanRefines fanZ fanY ∧
     ¬ FanRefines fanY fanZ ∧
     FanRefines fanW fanY ∧
     FanRefines fanW fanZ ∧
     (∃ E : ExceptionalIntersection 2, E.M = matW) ∧
     matVec matW pullbackE ⟨1, Nat.lt_succ_self 1⟩ = 0 ∧
     matVec matW pullbackE ⟨0, Nat.zero_lt_succ 1⟩ = -1 ∧
     relDiscrepWY ⟨1, Nat.lt_succ_self 1⟩ = toricDiscrepA2 (1, 2) ∧
     relCanWY ⟨1, Nat.lt_succ_self 1⟩ ≠ toricDiscrepA2 (1, 2)) := by
  sorry

end OMA.S_mo_430042
