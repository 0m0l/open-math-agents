import Mathlib.Init

/-!
# Why Naive Higher-Dimensional Nearby Cycles Fail Over `ℂ^r` for `r ≥ 2` (`mo-347828`)

First-principles algebraic-topological and geometric formalization of the properties
of the nearby cycles functor `ψ_f` that break down when the one-dimensional base `ℂ`
is replaced by `ℂ^r` (`r ≥ 2`):

1. **Collapse of Perverse `t`-Exactness (Any Shift Fails for `r ≥ 2`)**:
   For `r = 1`, the universal cover of `ℂ \ {0}` is contractible (`pt`), so the stalk
   of `ψ_id(ℤ_ℂ[1])` at `0` has cohomology concentrated in the single degree `-1`
   (perverse after shifting by `[-1]`). For `r ≥ 2`, `ℂ^r \ {0} ≃ S^{2r-1}` is simply
   connected (`2r - 1 ≥ 3`), so its universal cover is itself; the stalk of the naive
   nearby cycles `ψ_id(ℤ_{ℂ^r}[r])` at `0` has non-vanishing cohomology in *two*
   distinct degrees `-r` and `r - 1` (spread `2r - 1 ≥ 3`), hence cannot be
   concentrated in a single perverse degree under *any* cohomological shift `s ∈ ℤ`.
2. **Failure of Affineness / Artin Vanishing via the Alternating Čech Complex**:
   On the standard cover `U_r = {D(z_0), …, D(z_{r-1})}` of `𝔸^r \ {0}`, the
   alternating Čech differential satisfies `d ∘ d = 0` in every multi-degree `m : Fin r → ℤ`.
   For `r = 1`, all higher Čech cohomology vanishes (`H^q = 0` for `q ≥ 1` and all `m`),
   reflecting affineness of `𝔸^1 \ {0} ↪ 𝔸^1`. For every `r ≥ 2`, at the multi-degree
   `m = (-1, …, -1)` the top Čech cohomology `H^{r-1}` is non-vanishing (`q = r - 1 ≥ 1`),
   obstructing affineness and `t`-exactness of `Rj_*`.
3. **Trivialization of Monodromy & CW 2-Skeleton Collapse**:
   For `r = 1`, the universal cover of `S^1` carries a free `ℤ`-deck action (nontrivial
   monodromy). For every `r ≥ 2`, the standard CW structure on `S^{2r-1}` has cells
   only in dimensions `0` and `2r - 1 ≥ 3` (no `1`-cells or `2`-cells), collapsing
   the `2`-skeleton and deck-transformation monodromy to the trivial group.
4. **Directional Dependence of Limits on the Blow-Up `Bl_0(𝔸^r) → 𝔸^r`**:
   Outside the origin `0`, the blow-up `Bl_0(𝔸^r) = {(x, [u]) | x_i u_j = x_j u_i}`
   has unique fibers over every `x ≠ 0`. Over `0`, the fiber is unique when `r = 1`,
   whereas for every `r ≥ 2` approaching `0` along distinct lines `t · e_0` and `t · e_1`
   yields distinct, non-collinear limit points `(0, [e_0]) ≠ (0, [e_1])` in the
   exceptional fiber `ℙ^{r-1}`.
-/

namespace OMA.S_mo_347828

/-! ### Part 1: Abelian Groups, Cochain Complexes, Shifts & Perverse Concentration -/

/-- First-principles abelian group. -/
structure AbGroupData where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : carrier, add a b = add b a
  zero_add : ∀ a : carrier, add zero a = a
  add_neg : ∀ a : carrier, add a (neg a) = zero

/-- The additive group `ℤ`. -/
def ZAb : AbGroupData where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

/-- The trivial additive group `0`. -/
def TrivialAb : AbGroupData where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl

/-- `ℤ`-graded cochain complex of abelian groups. -/
structure IntCochainComplex where
  obj : Int → AbGroupData
  d : ∀ k : Int, (obj k).carrier → (obj (k + 1)).carrier
  d_zero : ∀ k : Int, d k (obj k).zero = (obj (k + 1)).zero
  d_add : ∀ k : Int, ∀ x y : (obj k).carrier,
    d k ((obj k).add x y) = (obj (k + 1)).add (d k x) (d k y)
  d_sq : ∀ k : Int, ∀ x : (obj k).carrier, d (k + 1) (d k x) = (obj (k + 1 + 1)).zero

/-- Vanishing of cohomology `H^k(C) = 0`: every `k`-cocycle is a `k`-coboundary. -/
def HasZeroCohomology (C : IntCochainComplex) (k : Int) : Prop :=
  ∀ (m : Int) (hm : m + 1 = k) (x : (C.obj k).carrier),
    C.d k x = (C.obj (k + 1)).zero →
    ∃ y : (C.obj m).carrier, hm ▸ C.d m y = x

/-- Non-vanishing of cohomology `H^k(C) ≠ 0`. -/
def HasNonzeroCohomology (C : IntCochainComplex) (k : Int) : Prop :=
  ¬ HasZeroCohomology C k

/-- Degree shift `C[s]` of a cochain complex (`(C[s])^k = C^{s + k}`). -/
def shiftComplex (C : IntCochainComplex) (s : Int) : IntCochainComplex where
  obj k := C.obj (s + k)
  d k x := (Int.add_assoc s k 1) ▸ C.d (s + k) x
  d_zero k := by
    have h : ∀ {a b : Int} (e : a = b), e ▸ (C.obj a).zero = (C.obj b).zero := by
      intro _ _ e; cases e; rfl
    rw [C.d_zero (s + k)]
    exact h (Int.add_assoc s k 1)
  d_add k x y := by
    have h : ∀ {a b : Int} (e : a = b) (u v : (C.obj a).carrier),
        e ▸ (C.obj a).add u v = (C.obj b).add (e ▸ u) (e ▸ v) := by
      intro _ _ e _ _; cases e; rfl
    rw [C.d_add (s + k) x y]
    exact h (Int.add_assoc s k 1) _ _
  d_sq k x := by
    have h : ∀ {a b c : Int} (e1 : a + 1 = b) (e2 : b + 1 = c) (u : (C.obj a).carrier),
        e2 ▸ C.d b (e1 ▸ C.d a u) = (C.obj c).zero := by
      intro a b c e1 e2 u; cases e1; cases e2; exact C.d_sq a u
    exact h (Int.add_assoc s k 1) (Int.add_assoc s (k + 1) 1) x

/-- Perverse concentration at degree `0` on a point `{0}`: `H^0(C) ≠ 0` and `H^k(C) = 0` for `k ≠ 0`. -/
def IsPerverseAtPoint (C : IntCochainComplex) : Prop :=
  HasNonzeroCohomology C 0 ∧ ∀ k : Int, k ≠ 0 → HasZeroCohomology C k

/-! ### Part 2: Cellular Cochain Complexes of `pt ≃ \widetilde{ℂ^*}` and `S^{2r-1} ≃ ℂ^r \ {0}` -/

/-- Cellular cochain complex of a point (modeling the contractible universal cover `\widetilde{ℂ^*}`). -/
def ptComplex : IntCochainComplex where
  obj k := if k = 0 then ZAb else TrivialAb
  d k _ := (if k + 1 = 0 then ZAb else TrivialAb).zero
  d_zero _ := rfl
  d_add k _ _ := ((if k + 1 = 0 then ZAb else TrivialAb).zero_add _).symm
  d_sq _ _ := rfl

/-- Standard cellular cochain complex of the real `n`-sphere `S^n` (`n ≥ 1`, cells in degrees `0` and `n`). -/
def sphereComplex (n : Nat) : IntCochainComplex where
  obj k := if k = 0 ∨ k = (n : Int) then ZAb else TrivialAb
  d k _ := (if k + 1 = 0 ∨ k + 1 = (n : Int) then ZAb else TrivialAb).zero
  d_zero _ := rfl
  d_add k _ _ := ((if k + 1 = 0 ∨ k + 1 = (n : Int) then ZAb else TrivialAb).zero_add _).symm
  d_sq _ _ := rfl

/-- Stalk complex of `ψ_id(ℤ_ℂ[1])` at `0` via the contractible universal cover `\widetilde{ℂ^*}`. -/
def nearby1Stalk : IntCochainComplex :=
  shiftComplex ptComplex 1

/-- Stalk complex of the naive higher-dimensional nearby cycles `ψ_id(ℤ_{ℂ^r}[r])` at `0`
    (`r ≥ 2`, where `ℂ^r \ {0} ≃ S^{2r-1}` is simply connected so its universal cover is itself). -/
def naiveNearbyStalk (r : Nat) : IntCochainComplex :=
  shiftComplex (sphereComplex (2 * r - 1)) (r : Int)

/-! ### Part 3: Alternating Čech Complex of `𝔸^r \ {0}` (Affineness Obstruction) -/

/-- Number of `true` entries in `mask : Fin r → Bool` at indices `< k`. -/
def countTrueUpTo {r : Nat} (mask : Fin r → Bool) : (k : Nat) → k ≤ r → Nat
  | 0, _ => 0
  | k + 1, hk => countTrueUpTo mask k (Nat.le_of_succ_le hk) + if mask ⟨k, hk⟩ then 1 else 0

/-- Sum of `f : Fin r → Int` over indices `< k`. -/
def sumFinUpTo {r : Nat} (f : Fin r → Int) : (k : Nat) → k ≤ r → Int
  | 0, _ => 0
  | k + 1, hk => sumFinUpTo f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Alternating sign `(-1)^n`. -/
def altSign (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

/-- Remove index `i` from a subset mask `mask : Fin r → Bool`. -/
def clearBit {r : Nat} (mask : Fin r → Bool) (i : Fin r) : Fin r → Bool :=
  fun j => if j = i then false else mask j

/-- Laurent monomial `z^m` is regular on `⋂_{i ∈ mask} D(z_i)` iff every negative exponent is inverted. -/
def MonomialInOpen (r : Nat) (m : Fin r → Int) (mask : Fin r → Bool) : Prop :=
  ∀ i : Fin r, m i < 0 → mask i = true

/-- A function `c : (Fin r → Bool) → Int` is a valid Čech `q`-cochain in multi-degree `m` on `U_r`. -/
def IsCechCochain (r : Nat) (m : Fin r → Int) (q : Int) (c : (Fin r → Bool) → Int) : Prop :=
  ∀ mask : Fin r → Bool,
    ((countTrueUpTo mask r (Nat.le_refl r) : Int) ≠ q + 1 ∨ ¬ MonomialInOpen r m mask) → c mask = 0

/-- Alternating Čech coboundary operator `(d c)(J) = ∑_{i ∈ J} (-1)^{rank(i, J)} c(J \ {i})`. -/
def cechDiff (r : Nat) (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) : Int :=
  sumFinUpTo (fun i =>
    if mask i then altSign (countTrueUpTo mask i.val (Nat.le_of_lt i.isLt)) * c (clearBit mask i)
    else 0) r (Nat.le_refl r)

/-! ### Part 4: Monodromy / CW 2-Skeleton & Blow-Up `Bl_0(𝔸^r) → 𝔸^r` -/

/-- Deck-transformation action of `ℤ` on the universal cover of `S^1 ≃ ℂ \ {0}`. -/
def deckAction1 (n : Int) (x : Int) : Int := x + n

/-- Collinearity of two vectors in `ℤ^r` (defining equality in `ℙ^{r-1}` and incidence in `Bl_0(𝔸^r)`). -/
def Collinear (r : Nat) (u v : Fin r → Int) : Prop :=
  ∀ i j : Fin r, u i * v j = u j * v i

/-- Non-vanishing of a vector in `ℤ^r`. -/
def NonZeroVec (r : Nat) (u : Fin r → Int) : Prop :=
  ∃ i : Fin r, u i ≠ 0

/-- Point of the blow-up `Bl_0(𝔸^r) = {(x, [u]) ∈ 𝔸^r × ℙ^{r-1} | x_i u_j = x_j u_i}`. -/
structure BlowUpPoint (r : Nat) where
  base : Fin r → Int
  dir : Fin r → Int
  dir_nz : NonZeroVec r dir
  incident : Collinear r base dir

/-! ### Main Theorem -/

theorem main :
    -- (1) Perverse t-exactness succeeds for r = 1 (via shift [-1]) and fails for every r ≥ 2 under EVERY shift s ∈ ℤ:
    (IsPerverseAtPoint (shiftComplex nearby1Stalk (-1))) ∧
    (∀ (r : Nat), 2 ≤ r →
      HasNonzeroCohomology (naiveNearbyStalk r) (-(r : Int)) ∧
      HasNonzeroCohomology (naiveNearbyStalk r) ((r : Int) - 1) ∧
      ((r : Int) - 1) - (-(r : Int)) ≥ 3 ∧
      ∀ s : Int, ¬ IsPerverseAtPoint (shiftComplex (naiveNearbyStalk r) s)) ∧
    -- (2) Alternating Čech complex on 𝔸^r \ {0}:
    --     (a) d preserves valid cochains and satisfies d ∘ d = 0 for all r, m, q;
    --     (b) For r = 1, all higher Čech cochains (q ≥ 1) vanish identically (affineness);
    --     (c) For every r ≥ 2, at multi-degree m = (-1, …, -1), H^{r-1} ≠ 0 (non-affineness).
    (∀ (r : Nat) (m : Fin r → Int) (q : Int) (c : (Fin r → Bool) → Int),
      IsCechCochain r m q c →
        IsCechCochain r m (q + 1) (cechDiff r c) ∧
        ∀ mask : Fin r → Bool, cechDiff r (cechDiff r c) mask = 0) ∧
    (∀ (m : Fin 1 → Int) (q : Int), 1 ≤ q → ∀ c : (Fin 1 → Bool) → Int,
      IsCechCochain 1 m q c → ∀ mask : Fin 1 → Bool, c mask = 0) ∧
    (∀ (r : Nat), 2 ≤ r →
      ∃ c : (Fin r → Bool) → Int,
        IsCechCochain r (fun _ => -1) ((r : Int) - 1) c ∧
        (∀ mask : Fin r → Bool, cechDiff r c mask = 0) ∧
        (∀ b : (Fin r → Bool) → Int,
          IsCechCochain r (fun _ => -1) ((r : Int) - 2) b →
          ∃ mask : Fin r → Bool, cechDiff r b mask ≠ c mask)) ∧
    -- (3) Monodromy & CW 2-skeleton collapse:
    --     r = 1 has a free ℤ-deck action, whereas for r ≥ 2, S^{2r-1} has no 1-cells or 2-cells.
    ((∀ a b x : Int, deckAction1 a (deckAction1 b x) = deckAction1 (a + b) x) ∧
      (∀ n x : Int, deckAction1 n x = x → n = 0)) ∧
    (∀ (r d : Nat), 2 ≤ r → (d = 0 ∨ d = 2 * r - 1) → d ≠ 1 ∧ d ≠ 2) ∧
    -- (4) Blow-up Bl_0(𝔸^r) → 𝔸^r directional dependence:
    --     (a) Over every x ≠ 0, the blow-up fiber is non-empty and unique up to collinearity;
    --     (b) Over 0, the fiber is unique for r = 1;
    --     (c) For every r ≥ 2, two distinct coordinate lines t · e_0 and t · e_1 approach 0
    --         with distinct, non-collinear limit points in the exceptional fiber ℙ^{r-1}.
    (∀ (r : Nat) (x : Fin r → Int), NonZeroVec r x →
      (∃ p : BlowUpPoint r, p.base = x) ∧
      (∀ p q : BlowUpPoint r, p.base = x → q.base = x → Collinear r p.dir q.dir)) ∧
    (∀ p q : BlowUpPoint 1, p.base = (fun _ => 0) → q.base = (fun _ => 0) → Collinear 1 p.dir q.dir) ∧
    (∀ (r : Nat), 2 ≤ r →
      ∃ p0 p1 : BlowUpPoint r,
        p0.base = (fun _ => 0) ∧ p1.base = (fun _ => 0) ∧
        (∀ t : Int, t ≠ 0 → ∀ q : BlowUpPoint r, q.base = (fun i => t * p0.dir i) → Collinear r q.dir p0.dir) ∧
        (∀ t : Int, t ≠ 0 → ∀ q : BlowUpPoint r, q.base = (fun i => t * p1.dir i) → Collinear r q.dir p1.dir) ∧
        ¬ Collinear r p0.dir p1.dir) := by
  sorry

end OMA.S_mo_347828
