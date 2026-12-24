import Mathlib.Init

/-!
# Formal Statement for mo-294772:
# Skyscraper sheaf on a stack associated to a singular surface

Reference: MathOverflow 294772 ("Skyscraper sheaf on a stack associated to a singular surface").

Let `X` be a normal surface with a du Val singularity `p`, locally `A^2 / G` for a finite
subgroup `G ⊂ SL_2(K)` (with the `A_{n-1}` family `G = mu_n = Z/nZ`, `n >= 2`, and `A_1`
given by `G = Z/2Z` acting by `(x, y) |-> (-x, -y)` on `R = K[x, y]`), let `X_stack = [A^2 / G]`
be the associated smooth Deligne-Mumford quotient stack, and let `Y -> X` be the crepant
resolution (`Y = Tot(O_{P^1}(-2))` for `A_1` with exceptional curve `C ~= P^1`).

This formalization establishes from first principles (sole import `Mathlib.Init`, zero
`Classical.choice`) over an arbitrary field `K`:

1. **Singular Surface Obstruction (`pd_S(k(p)) = infinity`)**:
   Over the `A_1` coordinate ring `S = K[x, y]_{even} ~= K[u, v, w]/(u*w - v^2)`:
   - the reflexive non-free `S`-module `M = K[x, y]_{odd}` sits in the exact 1-periodic sequence
     `0 -> M -> S^2 -> M -> 0`, giving `d : S^2 -> S^2` with `ker(d) = im(d)` and `eval_0 o d = 0`;
   - the skyscraper sheaf `k(p) = S / m_p` admits **no** finite free `S`-resolution of any length
     `m` (ungraded, arbitrary finite ranks).

2. **Stack Lifting & Resolution on `X_stack = [A^2 / mu_n]` (Question 1)**:
   - For every `A_{n-1}` (`n >= 2`) and every character `chi : Fin n`, the equivariant skyscraper
     sheaf `S_chi = k(0) otimes chi` lifts to `Coh([A^2 / mu_n])` and admits an explicit length-2
     **locally free** equivariant Koszul resolution
     `0 -> R(chi) -> R(chi + 1) (+) R(chi - 1) -> R(chi) -> S_chi -> 0`
     (exact at every degree and weight-preserving mod `n`).
   - On `X_2 = [A^2 / mu_2]`, `k(0)_triv` still admits **no** finite **free** `O_{X_2}`-resolution
     (using only copies of the trivial bundle `R(0)`).

3. **Derived `Ext^*` & Affine `A_{n-1}` McKay-Cartan Euler Pairing**:
   - Applying `Hom_{X_n}(-, S_psi)` to the Koszul resolution of `S_chi` yields zero differentials
     and the exact affine `tilde{A}_{n-1}` Cartan Euler pairing
     `chi(S_chi, S_psi) = 2*delta_{chi,psi} - delta_{chi+1,psi} - delta_{chi-1,psi}`,
     with the regular-representation class `sum_chi [S_chi]` in the radical.

4. **Crepant Resolution `Y = Tot(O_{P^1}(-2))` & BKR / Kawamata Image (Question 2)**:
   - Explicit 2-chart crepant contraction `Y -> Spec K[u, v, w]/(u*w - v^2)` via `t_1 = s^2 * t_0`.
   - Explicit 2-chart Cech cohomology of `O_C(d)` on `C ~= P^1` proving for the tilting bundle
     `T = O_Y (+) O_Y(1)` that:
     * `RGamma(Hom_Y(T, O_C))` has `(H^0(O_C), H^1(O_C)) = (K, 0)` and `(H^0(O_C(-1)), H^1(O_C(-1))) = (0, 0)`,
       identifying `phi(k(0)_triv) = O_C`;
     * `RGamma(Hom_Y(T, O_C(-1)[1]))` has `(H^0(O_C(-1)), H^1(O_C(-1))) = (0, 0)` and
       `(H^0(O_C(-2)), H^1(O_C(-2))) = (0, K)`, identifying `phi(k(0)_sign) = O_C(-1)[1]`.
   - Concrete non-vacuous witness `fieldF2 : FieldData` on `Bool`.
-/

namespace OMA.S_mo_294772

/-- First-principles field structure in `Type`. -/
structure FieldData where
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
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

/-- Concrete finite field `F_2` on `Bool` for non-vacuity. -/
def fieldF2 : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg x := x
  mul := Bool.and
  inv x := x
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide

/-- Finite sum `sum_{k=0}^{n-1} f k` in `K`. -/
def finSum (K : FieldData) : (n : Nat) → (Nat → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (finSum K n f) (f n)

/-- Bivariate polynomial ring `R = K[x, y]` with finite total-degree support. -/
structure Poly2 (K : FieldData) where
  coeff : Nat → Nat → K.Carrier
  supp : ∃ d : Nat, ∀ i j : Nat, d < i + j → coeff i j = K.zero

/-- Zero polynomial in `K[x, y]`. -/
def poly2Zero (K : FieldData) : Poly2 K where
  coeff _ _ := K.zero
  supp := ⟨0, fun _ _ _ => rfl⟩

/-- Addition in `K[x, y]`. -/
def poly2Add (K : FieldData) (f g : Poly2 K) : Poly2 K where
  coeff i j := K.add (f.coeff i j) (g.coeff i j)
  supp := by
    rcases f.supp with ⟨df, hdf⟩
    rcases g.supp with ⟨dg, hdg⟩
    refine ⟨df + dg, fun i j hij => ?_⟩
    rw [hdf i j (by omega), hdg i j (by omega), K.zero_add]

/-- Negation in `K[x, y]`. -/
def poly2Neg (K : FieldData) (f : Poly2 K) : Poly2 K where
  coeff i j := K.neg (f.coeff i j)
  supp := by
    rcases f.supp with ⟨df, hdf⟩
    refine ⟨df, fun i j hij => ?_⟩
    rw [hdf i j hij]
    have h0 := K.add_neg K.zero
    rw [K.zero_add] at h0
    exact h0

/-- Cauchy product in `K[x, y]`. -/
def poly2Mul (K : FieldData) (f g : Poly2 K) : Poly2 K where
  coeff i j := finSum K (i + 1) (fun a =>
    finSum K (j + 1) (fun b => K.mul (f.coeff a b) (g.coeff (i - a) (j - b))))
  supp := by
    rcases f.supp with ⟨df, hdf⟩
    rcases g.supp with ⟨dg, hdg⟩
    have hmul0L : ∀ x : K.Carrier, K.mul K.zero x = K.zero := fun x => by
      have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
      rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    have hsum0 : ∀ (n : Nat) (h : Nat → K.Carrier),
        (∀ k, k < n → h k = K.zero) → finSum K n h = K.zero := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro h hh
        change K.add (finSum K n h) (h n) = K.zero
        rw [ih h (fun k hk => hh k (by omega)), hh n (by omega), K.zero_add]
    refine ⟨df + dg, fun i j hij => ?_⟩
    apply hsum0
    intro a ha
    apply hsum0
    intro b hb
    by_cases h1 : df < a + b
    · rw [hdf a b h1, hmul0L]
    · rw [hdg (i - a) (j - b) (by omega), K.mul_comm, hmul0L]

/-- Multiplication by `x` in `K[x, y]`. -/
def poly2MulX (K : FieldData) (f : Poly2 K) : Poly2 K where
  coeff i j := match i with
    | 0 => K.zero
    | i' + 1 => f.coeff i' j
  supp := by
    rcases f.supp with ⟨df, hdf⟩
    refine ⟨df + 1, fun i j hij => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hdf i' j (by omega)

/-- Multiplication by `y` in `K[x, y]`. -/
def poly2MulY (K : FieldData) (f : Poly2 K) : Poly2 K where
  coeff i j := match j with
    | 0 => K.zero
    | j' + 1 => f.coeff i j'
  supp := by
    rcases f.supp with ⟨df, hdf⟩
    refine ⟨df + 1, fun i j hij => ?_⟩
    cases j with
    | zero => rfl
    | succ j' => exact hdf i j' (by omega)

/-- Even predicate for the `A_1` (`Z/2Z`-invariant) subring `S = K[x, y]_{even}`. -/
def IsEvenPoly (K : FieldData) (f : Poly2 K) : Prop :=
  ∀ i j : Nat, (i + j) % 2 = 1 → f.coeff i j = K.zero

/-- Odd predicate for the reflexive non-free `S`-module `M = K[x, y]_{odd}`. -/
def IsOddPoly (K : FieldData) (f : Poly2 K) : Prop :=
  ∀ i j : Nat, (i + j) % 2 = 0 → f.coeff i j = K.zero

/-- Coordinate ring `S = K[x, y]^{Z/2Z} ~= K[u, v, w]/(u*w - v^2)` of the `A_1` surface singularity. -/
def EvenPoly (K : FieldData) : Type := { f : Poly2 K // IsEvenPoly K f }

/-- Reflexive non-free `S`-module `M = K[x, y]_{odd}`. -/
def OddPoly (K : FieldData) : Type := { f : Poly2 K // IsOddPoly K f }

/-- Addition on `S = K[x, y]_{even}`. -/
def evenAdd (K : FieldData) (f g : EvenPoly K) : EvenPoly K :=
  ⟨poly2Add K f.1 g.1, fun i j h => by
    change K.add (f.1.coeff i j) (g.1.coeff i j) = K.zero
    rw [f.2 i j h, g.2 i j h, K.zero_add]⟩

/-- Multiplication on `S = K[x, y]_{even}`. -/
def evenMul (K : FieldData) (f g : EvenPoly K) : EvenPoly K :=
  ⟨poly2Mul K f.1 g.1, fun i j hij => by
    have hmul0L : ∀ x : K.Carrier, K.mul K.zero x = K.zero := fun x => by
      have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
      rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    have hsum0 : ∀ (n : Nat) (h : Nat → K.Carrier),
        (∀ k, k < n → h k = K.zero) → finSum K n h = K.zero := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro h hh
        change K.add (finSum K n h) (h n) = K.zero
        rw [ih h (fun k hk => hh k (by omega)), hh n (by omega), K.zero_add]
    apply hsum0
    intro a ha
    apply hsum0
    intro b hb
    by_cases hp : (a + b) % 2 = 1
    · rw [f.2 a b hp, hmul0L]
    · rw [g.2 (i - a) (j - b) (by omega), K.mul_comm, hmul0L]⟩

/-- Zero in `S = K[x, y]_{even}`. -/
def evenZero (K : FieldData) : EvenPoly K :=
  ⟨poly2Zero K, fun _ _ _ => rfl⟩

/-- Augmentation `S -> k(p) = K` evaluating at the singular point `p = (0, 0)`. -/
def evenEval0 (K : FieldData) (f : EvenPoly K) : K.Carrier :=
  f.1.coeff 0 0

/-- `S`-linear map `S^a -> S^b`. -/
structure SLinearMap (K : FieldData) (a b : Nat) where
  toFun : (Fin a → EvenPoly K) → (Fin b → EvenPoly K)
  map_zero : ∀ j, toFun (fun _ => evenZero K) j = evenZero K
  map_add : ∀ v w j, toFun (fun i => evenAdd K (v i) (w i)) j =
    evenAdd K (toFun v j) (toFun w j)
  map_smul : ∀ (s : EvenPoly K) v j,
    toFun (fun i => evenMul K s (v i)) j = evenMul K s (toFun v j)

/-- `S`-linear augmentation `S^b -> k(p) = K`. -/
structure SEvalMap (K : FieldData) (b : Nat) where
  toFun : (Fin b → EvenPoly K) → K.Carrier
  map_zero : toFun (fun _ => evenZero K) = K.zero
  map_add : ∀ v w, toFun (fun i => evenAdd K (v i) (w i)) = K.add (toFun v) (toFun w)
  map_smul : ∀ (s : EvenPoly K) v,
    toFun (fun i => evenMul K s (v i)) = K.mul (evenEval0 K s) (toFun v)

/-- Arbitrary (ungraded) finite free `S`-resolution `0 -> S^{b_m} -> ... -> S^{b_0} -> k(p) -> 0`. -/
structure FiniteFreeResS (K : FieldData) (m : Nat) where
  rank : Fin (m + 1) → Nat
  diff : ∀ q : Fin m, SLinearMap K (rank ⟨q.1 + 1, by omega⟩) (rank ⟨q.1, by omega⟩)
  aug : SEvalMap K (rank ⟨0, by omega⟩)
  aug_surj : ∀ c : K.Carrier, ∃ v, aug.toFun v = c
  exact_zero : ∀ v, aug.toFun v = K.zero →
    (∃ (h : 0 < m) (w : Fin (rank ⟨1, by omega⟩) → EvenPoly K),
      (diff ⟨0, h⟩).toFun w = v) ∨ (m = 0 ∧ v = fun _ => evenZero K)
  diff_aug : ∀ (h : 0 < m) w, aug.toFun ((diff ⟨0, h⟩).toFun w) = K.zero
  diff_sq : ∀ (q : Fin m) (hq : q.1 + 1 < m) w,
    (diff q).toFun ((diff ⟨q.1 + 1, hq⟩).toFun w) = fun _ => evenZero K
  exact_mid : ∀ (q : Fin m) (hq : q.1 + 1 < m) v,
    (diff q).toFun v = (fun _ => evenZero K) →
    ∃ w, (diff ⟨q.1 + 1, hq⟩).toFun w = v
  injective_top : ∀ (h : 0 < m) v,
    (diff ⟨m - 1, by omega⟩).toFun v = (fun _ => evenZero K) →
    v = fun _ => evenZero K

/-- `Z/2Z`-equivariant `R`-linear map `R^a -> R^b` (between free `O_{X_2}`-modules). -/
structure StackFreeMap (K : FieldData) (a b : Nat) where
  toFun : (Fin a → Poly2 K) → (Fin b → Poly2 K)
  map_zero : ∀ j, toFun (fun _ => poly2Zero K) j = poly2Zero K
  map_add : ∀ v w j, toFun (fun i => poly2Add K (v i) (w i)) j =
    poly2Add K (toFun v j) (toFun w j)
  map_smul : ∀ (r : Poly2 K) v j,
    toFun (fun i => poly2Mul K r (v i)) j = poly2Mul K r (toFun v j)
  preserves_even : ∀ v, (∀ i, IsEvenPoly K (v i)) → ∀ j, IsEvenPoly K (toFun v j)

/-- `Z/2Z`-equivariant `R`-linear augmentation `R^b -> k(0)_triv`. -/
structure StackFreeAug (K : FieldData) (b : Nat) where
  toFun : (Fin b → Poly2 K) → K.Carrier
  map_zero : toFun (fun _ => poly2Zero K) = K.zero
  map_add : ∀ v w, toFun (fun i => poly2Add K (v i) (w i)) = K.add (toFun v) (toFun w)
  map_smul : ∀ (r : Poly2 K) v,
    toFun (fun i => poly2Mul K r (v i)) = K.mul (r.coeff 0 0) (toFun v)
  vanishes_odd : ∀ v, (∀ i, IsOddPoly K (v i)) → toFun v = K.zero

/-- Arbitrary finite **free** `O_{X_2}`-resolution of `k(0)_triv` on `X_2 = [A^2 / mu_2]`. -/
structure FiniteFreeStackRes (K : FieldData) (m : Nat) where
  rank : Fin (m + 1) → Nat
  diff : ∀ q : Fin m, StackFreeMap K (rank ⟨q.1 + 1, by omega⟩) (rank ⟨q.1, by omega⟩)
  aug : StackFreeAug K (rank ⟨0, by omega⟩)
  aug_surj : ∀ c : K.Carrier, ∃ v, aug.toFun v = c
  exact_zero : ∀ v, aug.toFun v = K.zero →
    (∃ (h : 0 < m) (w : Fin (rank ⟨1, by omega⟩) → Poly2 K),
      (diff ⟨0, h⟩).toFun w = v) ∨ (m = 0 ∧ v = fun _ => poly2Zero K)
  diff_aug : ∀ (h : 0 < m) w, aug.toFun ((diff ⟨0, h⟩).toFun w) = K.zero
  diff_sq : ∀ (q : Fin m) (hq : q.1 + 1 < m) w,
    (diff q).toFun ((diff ⟨q.1 + 1, hq⟩).toFun w) = fun _ => poly2Zero K
  exact_mid : ∀ (q : Fin m) (hq : q.1 + 1 < m) v,
    (diff q).toFun v = (fun _ => poly2Zero K) →
    ∃ w, (diff ⟨q.1 + 1, hq⟩).toFun w = v
  injective_top : ∀ (h : 0 < m) v,
    (diff ⟨m - 1, by omega⟩).toFun v = (fun _ => poly2Zero K) →
    v = fun _ => poly2Zero K

/-- Homogeneous weight `w` predicate in the `mu_n`-equivariant line bundle `R(chi)`
where `wt(x) = +1 mod n` and `wt(y) = -1 mod n`. -/
def IsEquivHomog (K : FieldData) (n : Nat) (χ w : Fin n) (f : Poly2 K) : Prop :=
  ∀ i j : Nat, (i + (n - 1) * j + χ.1) % n ≠ w.1 → f.coeff i j = K.zero

/-- Character shift `chi + 1 mod n`. -/
def shiftPlus (n : Nat) (hn : 2 ≤ n) (χ : Fin n) : Fin n :=
  ⟨(χ.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Character shift `chi - 1 mod n`. -/
def shiftMinus (n : Nat) (hn : 2 ≤ n) (χ : Fin n) : Fin n :=
  ⟨(χ.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩

/-- First Koszul differential `alpha(f) = (-y * f, x * f)`. -/
def koszulAlpha (K : FieldData) (f : Poly2 K) : Poly2 K × Poly2 K :=
  (poly2Neg K (poly2MulY K f), poly2MulX K f)

/-- Second Koszul differential `beta(g, h) = x * g + y * h`. -/
def koszulBeta (K : FieldData) (p : Poly2 K × Poly2 K) : Poly2 K :=
  poly2Add K (poly2MulX K p.1) (poly2MulY K p.2)

/-- Koszul augmentation `eps(f) = f(0, 0)`. -/
def koszulEps (K : FieldData) (f : Poly2 K) : K.Carrier :=
  f.coeff 0 0

/-- Dimension of `Ext^k_{X_n}(S_chi, S_psi)` computed from the `mu_n`-equivariant Koszul complex. -/
def koszulExtDim (n : Nat) (hn : 2 ≤ n) (χ ψ : Fin n) : Nat → Nat
  | 0 => if χ = ψ then 1 else 0
  | 1 => (if shiftPlus n hn χ = ψ then 1 else 0) + (if shiftMinus n hn χ = ψ then 1 else 0)
  | 2 => if χ = ψ then 1 else 0
  | _ => 0

/-- Affine `tilde{A}_{n-1}` Cartan matrix entry `2*delta_{i,j} - delta_{i+1,j} - delta_{i-1,j}`. -/
def affineCartanA (n : Nat) (hn : 2 ≤ n) (χ ψ : Fin n) : Int :=
  (if χ = ψ then (2 : Int) else 0) -
    (if shiftPlus n hn χ = ψ then (1 : Int) else 0) -
    (if shiftMinus n hn χ = ψ then (1 : Int) else 0)

/-- Sum of an integer function over `Fin n`. -/
def intFinSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intFinSum n (fun i => f ⟨i.1, by omega⟩) + f ⟨n, by omega⟩

/-- Univariate Laurent polynomials `K[s, s^{-1}]` on the overlap `U_0 ∩ U_1` of `C ~= P^1`. -/
structure Laurent (K : FieldData) where
  coeff : Int → K.Carrier
  supp : ∃ N : Nat, ∀ k : Int, N < k.natAbs → coeff k = K.zero

/-- Regular functions `K[s]` on the affine chart `U_0 ⊂ P^1`. -/
def U0Poly (K : FieldData) : Type := { f : Laurent K // ∀ k : Int, k < 0 → f.coeff k = K.zero }

/-- Regular functions `K[s^{-1}]` on the affine chart `U_1 ⊂ P^1`. -/
def U1Poly (K : FieldData) : Type := { g : Laurent K // ∀ k : Int, 0 < k → g.coeff k = K.zero }

/-- 2-chart Cech differential `delta_d(f, g) = f - s^d * g` for `O_{P^1}(d)` on `C ~= P^1`. -/
def cechDiff (K : FieldData) (d : Int) (f : U0Poly K) (g : U1Poly K) : Laurent K where
  coeff k := K.add (f.1.coeff k) (K.neg (g.1.coeff (k - d)))
  supp := by
    rcases f.1.supp with ⟨Nf, hNf⟩
    rcases g.1.supp with ⟨Ng, hNg⟩
    have hneg0 : K.neg K.zero = K.zero := by
      have h := K.add_neg K.zero
      rw [K.zero_add] at h
      exact h
    refine ⟨Nf + Ng + d.natAbs, fun k hk => ?_⟩
    rw [hNf k (by omega), hNg (k - d) (by omega), hneg0, K.zero_add]

/-- Main theorem (mo-294772):
1. **Singular Surface Obstruction (`pd_S(k(p)) = infinity`)**:
   Over `S = K[x, y]_{even}`, `M = K[x, y]_{odd}` admits an exact 1-periodic free resolution
   `0 -> M -> S^2 -> M -> 0`, and `k(p) = S / m_p` admits **no** finite free `S`-resolution of any
   length `m`.
2. **Smooth DM Stack `X_n = [A^2 / mu_n]` (Question 1)**:
   - For every `n >= 2` and every character `chi : Fin n`, the equivariant Koszul complex
     `0 -> R(chi) -> R(chi+1) (+) R(chi-1) -> R(chi) -> S_chi -> 0` is weight-preserving and exact
     at every degree, giving a length-2 **locally free** resolution of `S_chi` on `X_n`.
   - On `X_2 = [A^2 / mu_2]`, `k(0)_triv` admits **no** finite **free** `O_{X_2}`-resolution.
3. **Affine `tilde{A}_{n-1}` McKay-Cartan Euler Pairing**:
   The Euler characteristic of `koszulExtDim` equals `affineCartanA n hn χ ψ`, and the
   regular-representation sum `sum_chi affineCartanA n hn χ ψ = 0` for all `ψ`.
4. **Crepant Resolution `Y = Tot(O_{P^1}(-2))` & BKR / Kawamata Images (Question 2)**:
   - On `Y`, the contraction `(u, v, w) = (t_0, s*t_0, s^2*t_0)` glues with `(s^{-2}*t_1, s^{-1}*t_1, t_1)`
     under `t_1 = s^2*t_0` and satisfies `u*w = v^2`.
   - Explicit 2-chart Cech cohomology on `C ~= P^1` establishes:
     * `O_C`: `ker(delta_0) ~= K` and `delta_0` is surjective (`H^0 = K, H^1 = 0`);
     * `O_C(-1)`: `delta_{-1}` is bijective (`H^0 = 0, H^1 = 0`);
     * `O_C(-2)`: `delta_{-2}` is injective and `im(delta_{-2}) = ker(coeff_{-1})` with `coeff_{-1}`
       surjective onto `K` (`H^0 = 0, H^1 ~= K`),
     identifying `phi(k(0)_triv) = O_C` and `phi(k(0)_sign) = O_C(-1)[1]` under the tilting equivalence.
   - Non-vacuity: `fieldF2.one ≠ fieldF2.zero`. -/
theorem main :
    (∀ (K : FieldData),
      (∃ (ι : OddPoly K → EvenPoly K × EvenPoly K) (π : EvenPoly K × EvenPoly K → OddPoly K),
        (∀ c1 c2, ι c1 = ι c2 → c1 = c2) ∧
        (∀ c, ∃ p, π p = c) ∧
        (∀ p, π p = ⟨poly2Zero K, fun _ _ _ => rfl⟩ ↔ ∃ c, ι c = p) ∧
        (∀ c, evenEval0 K (ι c).1 = K.zero ∧ evenEval0 K (ι c).2 = K.zero)) ∧
      (∀ (m : Nat), FiniteFreeResS K m → False)) ∧
    (∀ (K : FieldData) (n : Nat) (hn : 2 ≤ n) (χ : Fin n),
      (∀ w f, IsEquivHomog K n χ w f →
        IsEquivHomog K n (shiftPlus n hn χ) w (koszulAlpha K f).1 ∧
        IsEquivHomog K n (shiftMinus n hn χ) w (koszulAlpha K f).2) ∧
      (∀ w g h, IsEquivHomog K n (shiftPlus n hn χ) w g →
        IsEquivHomog K n (shiftMinus n hn χ) w h →
        IsEquivHomog K n χ w (koszulBeta K (g, h))) ∧
      (∀ f1 f2, koszulAlpha K f1 = koszulAlpha K f2 → f1 = f2) ∧
      (∀ p, koszulBeta K p = poly2Zero K ↔ ∃ f, koszulAlpha K f = p) ∧
      (∀ f, koszulEps K f = K.zero ↔ ∃ p, koszulBeta K p = f) ∧
      (∀ c, ∃ f, IsEquivHomog K n χ χ f ∧ koszulEps K f = c)) ∧
    (∀ (K : FieldData) (m : Nat), FiniteFreeStackRes K m → False) ∧
    (∀ (n : Nat) (hn : 2 ≤ n) (ψ : Fin n),
      (∀ χ : Fin n,
        (koszulExtDim n hn χ ψ 0 : Int) - (koszulExtDim n hn χ ψ 1 : Int) +
          (koszulExtDim n hn χ ψ 2 : Int) = affineCartanA n hn χ ψ) ∧
      intFinSum n (fun χ => affineCartanA n hn χ ψ) = 0) ∧
    (∀ (K : FieldData) (s t0 : K.Carrier), s ≠ K.zero →
      let s2 := K.mul s s
      let t1 := K.mul s2 t0
      let u := t0
      let v := K.mul s t0
      let w := K.mul s2 t0
      K.mul u w = K.mul v v ∧
      K.mul (K.mul (K.inv s) (K.inv s)) t1 = u ∧
      K.mul (K.inv s) t1 = v) ∧
    (∀ (K : FieldData),
      ((∃ sec0 : K.Carrier → U0Poly K × U1Poly K,
          (∀ c, cechDiff K 0 (sec0 c).1 (sec0 c).2 = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩) ∧
          (∀ c1 c2, sec0 c1 = sec0 c2 → c1 = c2) ∧
          (∀ f g, cechDiff K 0 f g = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩ →
            ∃ c, sec0 c = (f, g))) ∧
        (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K 0 f g = h)) ∧
      ((∀ f1 g1 f2 g2, cechDiff K (-1) f1 g1 = cechDiff K (-1) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
        (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-1) f g = h)) ∧
      ((∀ f1 g1 f2 g2, cechDiff K (-2) f1 g1 = cechDiff K (-2) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
        (∀ h : Laurent K, h.coeff (-1) = K.zero ↔
          ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-2) f g = h) ∧
        (∀ c : K.Carrier, ∃ h : Laurent K, h.coeff (-1) = c))) ∧
    (fieldF2.one ≠ fieldF2.zero) := by
  sorry

end OMA.S_mo_294772
