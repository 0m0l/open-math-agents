import Mathlib.Algebra.Field.Defs

/-!
# mo-242059: Why define curves over perfect fields?

Formalizes the structural differences between plane algebraic curves over:
1. **Perfect fields** (`IsPerfectField k`): at every closed point `m` (maximal ideal with
   finite residue field), regularity (`f ∉ m^2`) is **equivalent** to smoothness
   (`∂f/∂X ∉ m ∨ ∂f/∂Y ∉ m`, the Jacobian criterion).
2. **Arbitrary imperfect fields** (`k` of prime characteristic `p` with `t ∈ k \ k^p`,
   `K = k[u]/(u^p - t)`):
   - **(2a) Geometrically non-reduced regular curve**: `f₁(X, Y) = X^p - Y^p - t` is regular
     at `m = (X^p - t, Y)` (`f₁ ∉ m^2`) and everywhere has vanishing Jacobian
     (`∂f₁/∂X = ∂f₁/∂Y = 0`), while its base change to `K` has a nonzero nilpotent element
     `ε = X - Y - u` (`ε ∉ (f₁)` yet `ε^p ∈ (f₁)`).
   - **(2b) Geometrically integral regular curve becoming singular over `K`**:
     `f₂(X, Y) = Y^(p+1) - X^p + t` is regular at the closed point `m = (X^p - t, Y)`
     (`f₂ ∉ m^2`), fails smoothness at `m` (`∂f₂/∂X, ∂f₂/∂Y ∈ m`), remains integral
     (domain quotient) after base change to `K`, yet becomes genuinely singular at the
     `K`-rational point `mK = (X - u, Y)` (`f₂ ∈ mK^2`).
3. **Perfect vs. algebraically closed fields**:
   - **(3a)** Over an algebraically closed field `k`, every closed point `m` of `𝔸²_k`
     is `k`-rational (`m = ker(eval_{(a, b)})` for a unique `(a, b) ∈ k²`).
   - **(3b)** Over any non-algebraically closed field `k` (having a monic irreducible
     polynomial `g ∈ k[X]` of degree `≥ 2`), there exists a plane curve `f₃ ∈ k[X, Y]`
     that is **smooth at every `k`-rational point** `(a, b) ∈ V(f₃)(k)` yet **singular**
     at the non-rational closed point `m = (g(X), Y)` (`f₃ ∈ m^2`).
-/

namespace OMA.S_mo_242059

universe u

/-! ### 1. Univariate Polynomials over a Commutative Ring -/

/-- Univariate polynomials `R[X]` represented as finitely supported coefficient sequences. -/
structure Poly (R : Type u) [CommRing R] where
  coeff : Nat → R
  eventually_zero : ∃ N : Nat, ∀ n : Nat, N ≤ n → coeff n = 0

/-- Finite sum `∑_{i=0}^{n-1} f i` in an additive commutative group. -/
def sumNat {M : Type u} [AddCommGroup M] : Nat → (Nat → M) → M
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Zero polynomial. -/
def polyZero {R : Type u} [CommRing R] : Poly R where
  coeff _ := 0
  eventually_zero := ⟨0, fun _ _ => rfl⟩

/-- Constant polynomial `C a`. -/
def polyC {R : Type u} [CommRing R] (a : R) : Poly R where
  coeff
    | 0 => a
    | _ + 1 => 0
  eventually_zero := ⟨1, fun n hn => by cases n with | zero => cases hn | succ _ => rfl⟩

/-- Indeterminate `X`. -/
def polyX {R : Type u} [CommRing R] : Poly R where
  coeff
    | 1 => 1
    | _ => 0
  eventually_zero := ⟨2, fun n hn => by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ _ => rfl⟩

/-- Addition of polynomials. -/
def polyAdd {R : Type u} [CommRing R] (f g : Poly R) : Poly R where
  coeff n := f.coeff n + g.coeff n
  eventually_zero := by
    rcases f.eventually_zero with ⟨N₁, h₁⟩
    rcases g.eventually_zero with ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [h₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn),
        h₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn), add_zero]

/-- Negation of a polynomial. -/
def polyNeg {R : Type u} [CommRing R] (f : Poly R) : Poly R where
  coeff n := -f.coeff n
  eventually_zero := by
    rcases f.eventually_zero with ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [h n hn]
    have h0 : -(0 : R) = 0 := by
      have h1 := neg_add_cancel (0 : R)
      rw [add_zero] at h1
      exact h1
    exact h0

/-- Subtraction of polynomials. -/
def polySub {R : Type u} [CommRing R] (f g : Poly R) : Poly R :=
  polyAdd f (polyNeg g)

/-- Cauchy product of polynomials. -/
def polyMul {R : Type u} [CommRing R] (f g : Poly R) : Poly R where
  coeff n := sumNat (n + 1) (fun i => f.coeff i * g.coeff (n - i))
  eventually_zero := by
    rcases f.eventually_zero with ⟨N₁, h₁⟩
    rcases g.eventually_zero with ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, fun n hn => ?_⟩
    have hzero : ∀ m : Nat, (∀ i < m, f.coeff i * g.coeff (n - i) = 0) →
        sumNat m (fun i => f.coeff i * g.coeff (n - i)) = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        show sumNat k _ + f.coeff k * g.coeff (n - k) = 0
        rw [ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)), hk k (Nat.lt_succ_self k), add_zero]
    apply hzero
    intro i _
    by_cases hi : N₁ ≤ i
    · rw [h₁ i hi]
      have h0 : ∀ x : R, (0 : R) * x = 0 := fun x => by
        have h1 : (0 : R) * x + (0 : R) * x = (0 : R) * x := by rw [← right_distrib, add_zero]
        have h2 := congrArg (-(0 * x) + ·) h1
        rw [← add_assoc, neg_add_cancel, zero_add] at h2
        exact h2
      exact h0 _
    · have hj : N₂ ≤ n - i := by omega
      rw [h₂ (n - i) hj]
      have h0 : ∀ x : R, x * (0 : R) = 0 := fun x => by
        have h1 : x * (0 : R) + x * (0 : R) = x * (0 : R) := by rw [← left_distrib, add_zero]
        have h2 := congrArg (-(x * 0) + ·) h1
        rw [← add_assoc, neg_add_cancel, zero_add] at h2
        exact h2
      exact h0 _

/-- Power of a polynomial by a natural number. -/
def polyPow {R : Type u} [CommRing R] (f : Poly R) : Nat → Poly R
  | 0 => polyC 1
  | n + 1 => polyMul (polyPow f n) f

/-- Natural number cast into a commutative ring. -/
def natCastRing {R : Type u} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => natCastRing n + 1

/-- Formal derivative of a polynomial: `(deriv f).coeff n = (n + 1) * f.coeff (n + 1)`. -/
def polyDeriv {R : Type u} [CommRing R] (f : Poly R) : Poly R where
  coeff n := natCastRing (n + 1) * f.coeff (n + 1)
  eventually_zero := by
    rcases f.eventually_zero with ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [h (n + 1) (Nat.le_trans hn (Nat.le_succ n))]
    have h0 : ∀ x : R, x * (0 : R) = 0 := fun x => by
      have h1 : x * (0 : R) + x * (0 : R) = x * (0 : R) := by rw [← left_distrib, add_zero]
      have h2 := congrArg (-(x * 0) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2
    exact h0 _

/-- `f` has degree `d` (meaning `f.coeff d ≠ 0` and `f.coeff n = 0` for all `n > d`). -/
def HasDeg {R : Type u} [CommRing R] (f : Poly R) (d : Nat) : Prop :=
  f.coeff d ≠ 0 ∧ ∀ n : Nat, d < n → f.coeff n = 0

/-- `f` is monic of degree `d`. -/
def IsMonicDeg {R : Type u} [CommRing R] (f : Poly R) (d : Nat) : Prop :=
  f.coeff d = 1 ∧ ∀ n : Nat, d < n → f.coeff n = 0

/-- `f` is irreducible in `k[X]` (degree `≥ 1` and admits no factorization into smaller positive-degree polynomials). -/
def IsIrredPoly {k : Type u} [Field k] (f : Poly k) : Prop :=
  (∃ d : Nat, 1 ≤ d ∧ HasDeg f d) ∧
  ∀ a b : Poly k, f = polyMul a b →
    (∃ c : k, a = polyC c) ∨ (∃ c : k, b = polyC c)

/-- Ring homomorphism between commutative rings. -/
structure RingHom' (R S : Type u) [CommRing R] [CommRing S] where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

/-- Natural power in a commutative ring. -/
def ringPow {R : Type u} [CommRing R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => ringPow a n * a

/-- Evaluation of a polynomial `f : Poly R` at `a : S` along a ring hom `ι : R → S`. -/
noncomputable def polyEvalHom {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) (a : S) : S :=
  sumNat (Classical.choose f.eventually_zero) (fun i => ι.toFun (f.coeff i) * ringPow a i)

/-- Identity ring homomorphism. -/
def ringHomId (R : Type u) [CommRing R] : RingHom' R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Evaluation of `f : Poly R` at `a : R`. -/
noncomputable def polyEval {R : Type u} [CommRing R] (f : Poly R) (a : R) : R :=
  polyEvalHom (ringHomId R) f a

/-- Base change of a univariate polynomial along a ring hom `ι : R → S`. -/
def polyMap {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) : Poly S where
  coeff n := ι.toFun (f.coeff n)
  eventually_zero := by
    rcases f.eventually_zero with ⟨N, h⟩
    exact ⟨N, fun n hn => by rw [h n hn, ι.map_zero]⟩

/-! ### 2. Bivariate Polynomials `k[X, Y]` via `Poly (Poly k)` -/

/-- `Poly R` as a commutative ring (needed to iterate `Poly (Poly k)`). -/
instance instPolyCommRing (R : Type u) [CommRing R] : CommRing (Poly R) := by
  have h_ext : ∀ {f g : Poly R}, (∀ n, f.coeff n = g.coeff n) → f = g := by
    intro f g h; cases f; cases g; congr; funext n; exact h n
  have h_sum_congr : ∀ {n : Nat} {u v : Nat → R}, (∀ i < n, u i = v i) → sumNat n u = sumNat n v := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro u v h
      show sumNat k u + u k = sumNat k v + v k
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
  have h_sum_zero : ∀ n : Nat, sumNat n (fun _ => (0 : R)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => show sumNat k _ + 0 = 0; rw [ih, add_zero]
  have h_sum_add : ∀ (n : Nat) (u v : Nat → R), sumNat n (fun i => u i + v i) = sumNat n u + sumNat n v := by
    intro n; induction n with
    | zero => intro _ _; exact (add_zero (0 : R)).symm
    | succ k ih =>
      intro u v
      show sumNat k (fun i => u i + v i) + (u k + v k) = (sumNat k u + u k) + (sumNat k v + v k)
      rw [ih, add_assoc, ← add_assoc (sumNat k v), add_comm (sumNat k v) (u k), add_assoc, ← add_assoc]
  have h_sum_mul_left : ∀ (c : R) (n : Nat) (u : Nat → R), c * sumNat n u = sumNat n (fun i => c * u i) := by
    intro c n; induction n with
    | zero =>
      intro _
      have h1 : c * (0 : R) + c * (0 : R) = c * (0 : R) := by rw [← left_distrib, add_zero]
      have h2 := congrArg (-(c * 0) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2
    | succ k ih => intro u; show c * (sumNat k u + u k) = sumNat k _ + c * u k; rw [left_distrib, ih]
  have h_sum_mul_right : ∀ (c : R) (n : Nat) (u : Nat → R), sumNat n u * c = sumNat n (fun i => u i * c) := by
    intro c n u; rw [mul_comm, h_sum_mul_left]
    exact h_sum_congr (fun i _ => mul_comm c (u i))
  have h_sum_rev : ∀ (n : Nat) (u : Nat → R), sumNat (n + 1) (fun i => u (n - i)) = sumNat (n + 1) u := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      show sumNat (k + 1) (fun i => u (k + 1 - i)) + u (k + 1 - (k + 1)) =
        sumNat (k + 1) u + u (k + 1)
      have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
      rw [hsub0]
      have hshift : sumNat (k + 1) (fun i => u (k + 1 - i)) =
          sumNat (k + 1) (fun i => u ((k - i) + 1)) :=
        h_sum_congr (fun i hi => congrArg u (by omega))
      rw [hshift, ih (fun j => u (j + 1))]
      have hstep : ∀ m : Nat, sumNat m (fun j => u (j + 1)) + u 0 = sumNat (m + 1) u := by
        intro m; induction m with
        | zero => show (0 : R) + u 0 = (0 : R) + u 0; rfl
        | succ j ihj =>
          show (sumNat j (fun i => u (i + 1)) + u (j + 1)) + u 0 = sumNat (j + 1) u + u (j + 1)
          rw [add_assoc, add_comm (u (j + 1)) (u 0), ← add_assoc, ihj]
      exact hstep (k + 1)
  have h_zero_mul : ∀ x : R, (0 : R) * x = 0 := fun x => by
    have h1 : (0 : R) * x + (0 : R) * x = (0 : R) * x := by rw [← right_distrib, add_zero]
    have h2 := congrArg (-(0 * x) + ·) h1
    rw [← add_assoc, neg_add_cancel, zero_add] at h2
    exact h2
  have h_mul_zero : ∀ x : R, x * (0 : R) = 0 := fun x => by rw [mul_comm, h_zero_mul]
  have h_sum_ite : ∀ (n : Nat) (k : Nat) (u : Nat → R), k < n →
      sumNat n (fun i => if i = k then u i else 0) = u k := by
    intro n; induction n with
    | zero => intro _ _ hk; cases hk
    | succ m ih =>
      intro k u hk
      show sumNat m (fun i => if i = k then u i else 0) + (if m = k then u m else 0) = u k
      by_cases hmk : m = k
      · subst hmk
        have h0 : sumNat m (fun i => if i = m then u i else 0) = 0 := by
          rw [h_sum_congr (v := fun _ => (0 : R)) (fun i hi => by
            have hne : i ≠ m := Nat.ne_of_lt hi
            simp only [hne, ↓reduceIte]), h_sum_zero]
        rw [h0, zero_add]; simp only [↓reduceIte]
      · have hlt : k < m := by omega
        rw [ih k u hlt]; simp only [hmk, ↓reduceIte, add_zero]
  have h_sum_tri : ∀ (n : Nat) (F : Nat → Nat → R),
      sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i))) =
      sumNat (n + 1) (fun i => sumNat (n - i + 1) (fun j => F i j)) := by
    intro n
    induction n with
    | zero => intro F; show (0 : R) + (0 + F 0 0) = 0 + (0 + F 0 0); rfl
    | succ m ih =>
      intro F
      show sumNat (m + 1) (fun k => sumNat (k + 1) (fun i => F i (k - i))) +
          sumNat (m + 2) (fun i => F i (m + 1 - i)) =
        sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun j => F i j)) +
          sumNat (m + 1 - (m + 1) + 1) (fun j => F (m + 1) j)
      rw [ih]
      have hlast : sumNat (m + 2) (fun i => F i (m + 1 - i)) =
          sumNat (m + 1) (fun i => F i (m + 1 - i)) + F (m + 1) 0 := by
        show sumNat (m + 1) (fun i => F i (m + 1 - i)) + F (m + 1) (m + 1 - (m + 1)) = _
        rw [Nat.sub_self]
      rw [hlast, ← add_assoc, ← h_sum_add]
      have hL : sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => F i j) + F i (m + 1 - i)) =
          sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun j => F i j)) := by
        apply h_sum_congr; intro i hi
        have hsub : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub]; rfl
      rw [hL]
      have hR : sumNat (m + 1 - (m + 1) + 1) (fun j => F (m + 1) j) = F (m + 1) 0 := by
        rw [Nat.sub_self]; show (0 : R) + F (m + 1) 0 = F (m + 1) 0; exact zero_add _
      rw [hR]
  exact
    { add := polyAdd
      zero := polyZero
      neg := polyNeg
      mul := polyMul
      one := polyC 1
      nsmul := @nsmulRec _ ⟨polyZero⟩ ⟨polyAdd⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec _ ⟨polyZero⟩ ⟨polyAdd⟩ ⟨polyNeg⟩ (@nsmulRec _ ⟨polyZero⟩ ⟨polyAdd⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      npow := @npowRec _ ⟨polyC 1⟩ ⟨polyMul⟩
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      add_assoc := fun a b c => h_ext (fun n => add_assoc (a.coeff n) (b.coeff n) (c.coeff n))
      zero_add := fun a => h_ext (fun n => zero_add (a.coeff n))
      add_zero := fun a => h_ext (fun n => add_zero (a.coeff n))
      add_comm := fun a b => h_ext (fun n => add_comm (a.coeff n) (b.coeff n))
      neg_add_cancel := fun a => h_ext (fun n => neg_add_cancel (a.coeff n))
      mul_assoc := fun a b c => h_ext (fun n => by
        show sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => a.coeff i * b.coeff (k - i)) * c.coeff (n - k)) =
          sumNat (n + 1) (fun i => a.coeff i * sumNat (n - i + 1) (fun j => b.coeff j * c.coeff (n - i - j)))
        rw [h_sum_congr (fun k _ => h_sum_mul_right (c.coeff (n - k)) (k + 1) _)]
        rw [h_sum_congr (v := fun k => sumNat (k + 1) (fun i => a.coeff i * (b.coeff (k - i) * c.coeff (n - i - (k - i)))))
          (fun k hk => h_sum_congr (fun i hi => by
            have heq : n - k = n - i - (k - i) := by omega
            rw [heq, mul_assoc]))]
        rw [h_sum_tri n (fun i j => a.coeff i * (b.coeff j * c.coeff (n - i - j)))]
        exact h_sum_congr (fun i _ => (h_sum_mul_left (a.coeff i) (n - i + 1) _).symm))
      mul_comm := fun a b => h_ext (fun n => by
        show sumNat (n + 1) (fun i => a.coeff i * b.coeff (n - i)) =
          sumNat (n + 1) (fun i => b.coeff i * a.coeff (n - i))
        rw [← h_sum_rev n (fun i => b.coeff i * a.coeff (n - i))]
        exact h_sum_congr (fun i hi => by
          have heq : n - (n - i) = i := by omega
          rw [heq, mul_comm]))
      one_mul := fun a => h_ext (fun n => by
        show sumNat (n + 1) (fun i => (polyC (1 : R)).coeff i * a.coeff (n - i)) = a.coeff n
        rw [h_sum_congr (v := fun i => if i = 0 then a.coeff n else 0) (fun i _ => by
          cases i with
          | zero => show (1 : R) * a.coeff (n - 0) = a.coeff n; rw [one_mul]; rfl
          | succ m => show (0 : R) * a.coeff (n - (m + 1)) = 0; exact h_zero_mul _)]
        exact h_sum_ite (n + 1) 0 (fun _ => a.coeff n) (Nat.zero_lt_succ n))
      mul_one := fun a => h_ext (fun n => by
        show sumNat (n + 1) (fun i => a.coeff i * (polyC (1 : R)).coeff (n - i)) = a.coeff n
        rw [h_sum_congr (v := fun i => if i = n then a.coeff n else 0) (fun i hi => by
          by_cases hin : i = n
          · subst hin; rw [Nat.sub_self]; simp only [↓reduceIte]; exact mul_one _
          · have hpos : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
            rcases hpos with ⟨m, hm⟩
            rw [hm]; simp only [hin, ↓reduceIte]; exact h_mul_zero _)]
        exact h_sum_ite (n + 1) n (fun _ => a.coeff n) (Nat.lt_succ_self n))
      left_distrib := fun a b c => h_ext (fun n => by
        show sumNat (n + 1) (fun i => a.coeff i * (b.coeff (n - i) + c.coeff (n - i))) =
          sumNat (n + 1) (fun i => a.coeff i * b.coeff (n - i)) +
          sumNat (n + 1) (fun i => a.coeff i * c.coeff (n - i))
        rw [← h_sum_add]; exact h_sum_congr (fun i _ => left_distrib _ _ _))
      right_distrib := fun a b c => h_ext (fun n => by
        show sumNat (n + 1) (fun i => (a.coeff i + b.coeff i) * c.coeff (n - i)) =
          sumNat (n + 1) (fun i => a.coeff i * c.coeff (n - i)) +
          sumNat (n + 1) (fun i => b.coeff i * c.coeff (n - i))
        rw [← h_sum_add]; exact h_sum_congr (fun i _ => right_distrib _ _ _))
      zero_mul := fun a => h_ext (fun n => by
        show sumNat (n + 1) (fun i => (0 : R) * a.coeff (n - i)) = 0
        rw [h_sum_congr (v := fun _ => (0 : R)) (fun i _ => h_zero_mul _), h_sum_zero])
      mul_zero := fun a => h_ext (fun n => by
        show sumNat (n + 1) (fun i => a.coeff i * (0 : R)) = 0
        rw [h_sum_congr (v := fun _ => (0 : R)) (fun i _ => h_mul_zero _), h_sum_zero]) }

/-- Bivariate polynomial ring `k[X, Y] = (k[X])[Y]`. -/
abbrev Poly2 (k : Type u) [CommRing k] : Type u := Poly (Poly k)

/-- Inclusion `k[X] ↪ k[X, Y]`. -/
def ofPolyX {k : Type u} [CommRing k] (g : Poly k) : Poly2 k := polyC g

/-- Constant bivariate polynomial `c ∈ k ↪ k[X, Y]`. -/
def poly2C {k : Type u} [CommRing k] (c : k) : Poly2 k := polyC (polyC c)

/-- Indeterminate `X ∈ k[X, Y]`. -/
def poly2X {k : Type u} [CommRing k] : Poly2 k := polyC polyX

/-- Indeterminate `Y ∈ k[X, Y]`. -/
def poly2Y {k : Type u} [CommRing k] : Poly2 k := polyX

/-- Partial derivative `∂f/∂X` in `k[X, Y]`, applying `polyDeriv` to each `Y`-coefficient. -/
def partialX {k : Type u} [CommRing k] (f : Poly2 k) : Poly2 k where
  coeff n := polyDeriv (f.coeff n)
  eventually_zero := by
    rcases f.eventually_zero with ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [h n hn]
    change polyDeriv (polyZero : Poly k) = polyZero
    have h1 : ∀ m : Nat, (polyDeriv (polyZero : Poly k)).coeff m = (0 : k) := fun m => by
      show natCastRing (m + 1) * (0 : k) = 0
      exact mul_zero _
    have h2 : ∀ {a b : Poly k}, (∀ m, a.coeff m = b.coeff m) → a = b := by
      intro a b hab; cases a; cases b; congr; funext m; exact hab m
    exact h2 h1

/-- Partial derivative `∂f/∂Y` in `k[X, Y]`. -/
def partialY {k : Type u} [CommRing k] (f : Poly2 k) : Poly2 k :=
  polyDeriv f

/-- Base change `k[X, Y] → K[X, Y]` induced by a ring hom `ι : k → K`. -/
def mapPoly2 {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (f : Poly2 k) : Poly2 K where
  coeff n := polyMap ι (f.coeff n)
  eventually_zero := by
    rcases f.eventually_zero with ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [h n hn]
    have h2 : ∀ {a b : Poly K}, (∀ m, a.coeff m = b.coeff m) → a = b := by
      intro a b hab; cases a; cases b; congr; funext m; exact hab m
    exact h2 (fun _ => ι.map_zero)

/-- Evaluation of `f ∈ k[X, Y]` at `(a, b) ∈ k²`. -/
noncomputable def eval2 {k : Type u} [CommRing k] (f : Poly2 k) (a b : k) : k :=
  sumNat (Classical.choose f.eventually_zero) (fun j => polyEval (f.coeff j) a * ringPow b j)

/-! ### 3. Ideals, Closed Points, Regularity & Smoothness of Plane Curves -/

/-- An ideal of `k[X, Y]`. -/
structure Ideal2 (k : Type u) [CommRing k] where
  mem : Poly2 k → Prop
  zero_mem : mem 0
  add_mem : ∀ {f g}, mem f → mem g → mem (f + g)
  mul_mem : ∀ (a : Poly2 k) {f}, mem f → mem (a * f)

/-- A maximal ideal of `k[X, Y]`. -/
def IsMaximalIdeal2 {k : Type u} [CommRing k] (m : Ideal2 k) : Prop :=
  ¬ m.mem 1 ∧ ∀ f : Poly2 k, ¬ m.mem f → ∃ a g : Poly2 k, m.mem g ∧ a * f + g = 1

/-- The square `m²` of an ideal `m ⊆ k[X, Y]` (finite sums of products `a * b` with `a, b ∈ m`). -/
inductive IdealSq {k : Type u} [CommRing k] (m : Ideal2 k) : Poly2 k → Prop
  | zero : IdealSq m 0
  | add {f g : Poly2 k} : IdealSq m f → IdealSq m g → IdealSq m (f + g)
  | mul {a b : Poly2 k} : m.mem a → m.mem b → IdealSq m (a * b)

/-- A closed point `m ⊆ k[X, Y]` has finite residue field over `k` (both `X` and `Y` satisfy
    nonzero monic polynomials in `k[T]` modulo `m`). -/
def IsFiniteResPoint {k : Type u} [Field k] (m : Ideal2 k) : Prop :=
  (∃ (d : Nat) (g : Poly k), 1 ≤ d ∧ IsMonicDeg g d ∧ m.mem (ofPolyX g)) ∧
  (∃ (d : Nat) (h : Poly k), 1 ≤ d ∧ IsMonicDeg h d ∧
    m.mem (sumNat (d + 1) (fun j => poly2C (h.coeff j) * polyPow poly2Y j)))

/-- Regularity of the plane curve `V(f)` at `m`: `f ∈ m` and `f ∉ m²` (so `dim_κ(m/(m²+(f))) = 1`). -/
def IsRegularAt {k : Type u} [CommRing k] (f : Poly2 k) (m : Ideal2 k) : Prop :=
  m.mem f ∧ ¬ IdealSq m f

/-- Smoothness (Jacobian criterion) of `V(f)` at `m`: `f ∈ m` and `(∂f/∂X, ∂f/∂Y) ∉ m × m`. -/
def IsSmoothAt {k : Type u} [CommRing k] (f : Poly2 k) (m : Ideal2 k) : Prop :=
  m.mem f ∧ (¬ m.mem (partialX f) ∨ ¬ m.mem (partialY f))

/-- Principal ideal membership `f ∣ g` in `Poly2 K`. -/
def Divides2 {K : Type u} [CommRing K] (f g : Poly2 K) : Prop :=
  ∃ q : Poly2 K, g = q * f

/-- The quotient ring `K[X, Y]/(f)` is an integral domain (`(f)` is a prime ideal). -/
def IsIntegralCurve {K : Type u} [Field K] (f : Poly2 K) : Prop :=
  ¬ Divides2 f 1 ∧ ∀ a b : Poly2 K, Divides2 f (a * b) → Divides2 f a ∨ Divides2 f b

/-! ### 4. Perfect Fields and Algebraically Closed Fields -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A field `k` is **perfect** if either `char(k) = 0`, or `char(k) = p` (prime) and
    every element of `k` has a `p`-th root. -/
def IsPerfectField (k : Type u) [Field k] : Prop :=
  (∀ n : Nat, n ≠ 0 → natCastRing (R := k) n ≠ 0) ∨
  (∃ p : Nat, IsPrimeNat p ∧ natCastRing (R := k) p = 0 ∧ ∀ a : k, ∃ b : k, ringPow b p = a)

/-- A field `k` is **algebraically closed** if every polynomial of degree `≥ 1` has a root in `k`. -/
def IsAlgClosedField (k : Type u) [Field k] : Prop :=
  ∀ (g : Poly k) (d : Nat), 1 ≤ d → HasDeg g d → ∃ a : k, polyEval g a = 0

/-! ### 5. Main Theorem (`mo-242059`) -/

/--
**Why define curves over perfect fields? (`mo-242059`)**

1. **Perfect fields — regularity equals smoothness**: Over any perfect field `k`, for every
   plane curve `f ∈ k[X, Y]` and every closed point `m` with finite residue field,
   `IsRegularAt f m ↔ IsSmoothAt f m`.
2. **Imperfect fields — failure of smoothness, geometric reducedness, and geometric regularity**:
   For any field `k` of prime characteristic `p` with `t ∈ k \ k^p`, there exists a field
   extension `ι : k → K` with `u ∈ K` satisfying `u^p = ι(t)` such that:
   - **(2a)** `f₁ = X^p - Y^p - t` is regular at a maximal ideal `m₁` with finite residue
     field (`IsRegularAt f₁ m₁`), is **nowhere smooth** (`partialX f₁ = 0 ∧ partialY f₁ = 0`),
     and its base change `mapPoly2 ι f₁` is **non-reduced** (`∃ ε, ¬ Divides2 (mapPoly2 ι f₁) ε ∧
     Divides2 (mapPoly2 ι f₁) (polyPow ε p)`).
   - **(2b)** `f₂ = Y^(p+1) - X^p + t` is regular at a maximal ideal `m₂` with finite residue
     field (`IsRegularAt f₂ m₂`), fails smoothness at `m₂` (`¬ IsSmoothAt f₂ m₂`), remains
     **integral** after base change (`IsIntegralCurve (mapPoly2 ι f₂)`), yet becomes
     **singular** at a `K`-rational maximal ideal `mK` (`¬ IsRegularAt (mapPoly2 ι f₂) mK` with
     `mK.mem (mapPoly2 ι f₂)`).
3. **Perfect vs. algebraically closed fields — rationality of points and singularities**:
   - **(3a)** Over any algebraically closed field `k`, every maximal ideal `m ⊆ k[X, Y]` with
     finite residue field is `k`-rational (`∃! (a, b) : k × k, ∀ f, m.mem f ↔ eval2 f a b = 0`).
   - **(3b)** Over any field `k` admitting a monic irreducible polynomial `g ∈ k[X]` of
     degree `d ≥ 2` (e.g., any non-algebraically closed perfect field), there exists a plane
     curve `f₃ ∈ k[X, Y]` and a non-rational closed point `m` (`IsMaximalIdeal2 m`,
     `IsFiniteResPoint m`, `¬ ∃ a b : k, ∀ f, m.mem f ↔ eval2 f a b = 0`) such that
     `V(f₃)` is **singular at `m`** (`m.mem f₃ ∧ IdealSq m f₃`) yet **smooth at every
     `k`-rational point** (`∀ a b : k, eval2 f₃ a b = 0 → eval2 (partialX f₃) a b ≠ 0 ∨
     eval2 (partialY f₃) a b ≠ 0`).
-/
theorem main :
    -- Part 1: Over a perfect field, regularity ↔ smoothness at every closed point
    (∀ (k : Type u) [Field k], IsPerfectField k →
      ∀ (f : Poly2 k) (m : Ideal2 k),
        IsMaximalIdeal2 m → IsFiniteResPoint m →
        (IsRegularAt f m ↔ IsSmoothAt f m)) ∧
    -- Part 2: Over any imperfect field (char p prime, t ∉ k^p), both pathologies occur
    (∀ (k : Type u) [Field k] (p : Nat), IsPrimeNat p → natCastRing (R := k) p = 0 →
      ∀ (t : k), (∀ b : k, ringPow b p ≠ t) →
        ∃ (K : Type u) (_ : Field K) (ι : RingHom' k K) (u : K),
          ringPow u p = ι.toFun t ∧
          -- (2a) Geometrically non-reduced regular curve `f₁ = X^p - Y^p - t`
          (let f₁ : Poly2 k := polySub (polySub (polyPow poly2X p) (polyPow poly2Y p)) (poly2C t)
           (∃ m₁ : Ideal2 k, IsMaximalIdeal2 m₁ ∧ IsFiniteResPoint m₁ ∧ IsRegularAt f₁ m₁) ∧
           partialX f₁ = 0 ∧ partialY f₁ = 0 ∧
           (∃ ε : Poly2 K, ¬ Divides2 (mapPoly2 ι f₁) ε ∧
             Divides2 (mapPoly2 ι f₁) (polyPow ε p))) ∧
          -- (2b) Geometrically integral regular curve `f₂ = Y^(p+1) - X^p + t` becoming singular over `K`
          (let f₂ : Poly2 k := polyAdd (polySub (polyPow poly2Y (p + 1)) (polyPow poly2X p)) (poly2C t)
           (∃ m₂ : Ideal2 k, IsMaximalIdeal2 m₂ ∧ IsFiniteResPoint m₂ ∧
             IsRegularAt f₂ m₂ ∧ ¬ IsSmoothAt f₂ m₂) ∧
           IsIntegralCurve (mapPoly2 ι f₂) ∧
           (∃ mK : Ideal2 K, IsMaximalIdeal2 mK ∧
             (∀ g : Poly2 K, mK.mem g ↔ eval2 g u 0 = 0) ∧
             (mapPoly2 ι f₂ |> mK.mem) ∧ ¬ IsRegularAt (mapPoly2 ι f₂) mK))) ∧
    -- Part 3: Algebraically closed vs. non-algebraically closed fields
    ((∀ (k : Type u) [Field k], IsAlgClosedField k →
        ∀ (m : Ideal2 k), IsMaximalIdeal2 m → IsFiniteResPoint m →
          ∃ pt : k × k, (∀ f : Poly2 k, m.mem f ↔ eval2 f pt.1 pt.2 = 0) ∧
            ∀ pt' : k × k, (∀ f : Poly2 k, m.mem f ↔ eval2 f pt'.1 pt'.2 = 0) → pt' = pt) ∧
     (∀ (k : Type u) [Field k] (d : Nat) (g : Poly k),
        2 ≤ d → IsMonicDeg g d → IsIrredPoly g →
        ∃ (f₃ : Poly2 k) (m : Ideal2 k),
          IsMaximalIdeal2 m ∧ IsFiniteResPoint m ∧
          (¬ ∃ pt : k × k, ∀ f : Poly2 k, m.mem f ↔ eval2 f pt.1 pt.2 = 0) ∧
          m.mem f₃ ∧ IdealSq m f₃ ∧
          (∀ a b : k, eval2 f₃ a b = 0 →
            eval2 (partialX f₃) a b ≠ 0 ∨ eval2 (partialY f₃) a b ≠ 0))) := by
  sorry

end OMA.S_mo_242059
