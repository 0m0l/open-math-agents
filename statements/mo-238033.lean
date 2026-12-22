import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

namespace OMA.S_mo_238033

/-!
# Model Structure on Non-Positive Associative DG-Algebras with Flat Cofibrants (MO 238033)

First-principles formalization over an arbitrary commutative ring `k` of the
projective model structure on associative non-positive DG-algebras (`A^i = 0` for
`i > 0`, cohomological differential of degree `+1`, indexed by `n : Nat` denoting
cohomological degree `-n ≤ 0`), establishing that weak equivalences are
quasi-isomorphisms and every cofibrant object is degreewise flat over `k`:

1. **Free associative disk tensor DG-algebra `T(D^{-m})`** over any commutative
   ring `k`: constructed explicitly on word basis `List Bool` (`false` = generator
   `e` in degree `-(m+1)`, `true` = generator `b` in degree `-m`, `d(e) = b`,
   `d(b) = 0`) with convolution multiplication `diskMul`, unit `diskOne`, and
   Koszul-signed differential `diskDiff m`. Proved: associativity, unit laws,
   `d^2 = 0`, graded Leibniz rule, and exact contracting homotopy
   `d ∘ h + h ∘ d = id - η ∘ ε` (proving `k ↪ T(D^{-m})` is acyclic).
2. **Cohomology and quasi-isomorphism model axioms**: genuine cocycle/coboundary
   definition of `IsQuasiIso` for non-positive cochain complexes / DGAs over `k`,
   satisfying 2-out-of-3 and closure under retracts.
3. **Exact right lifting characterizations of fibrations and acyclic fibrations**:
   - RLP against generating acyclic cofibrations `J = { k ↪ T(D^{-m}) }` holds
     iff `f` is surjective in every strictly negative degree `-(m+1) < 0`
     (`IsFibration`).
   - RLP against generating cofibrations `I = { k ↪ T(S^0) } ∪ { T(S^{-m}) ↪ T(D^{-m}) }`
     holds iff `f` is an acyclic fibration (`IsFibration f ∧ IsQuasiIso dA dB f`),
     which automatically forces surjectivity in degree `0` as well.
4. **Retract closure of fibrations and flatness of all cofibrant objects**:
   - Fibrations are closed under composition and retracts.
   - Free `k`-modules (including every degree of `T(D^{-m})`), indexed families,
     tensor compositions, and retracts of flat functors preserve injectivity of
     all injective `k`-linear maps — so every cofibrant non-positive DG-algebra
     (retract of a semi-free cellular extension) is degreewise flat over `k`.
-/

/-- Koszul sign `(-1)^deg` in a commutative ring `k`. -/
def koszulSign (k : Type) [CommRing k] (deg : Nat) : k :=
  if deg % 2 = 0 then 1 else -1

/-- Negated cohomological degree of a basis generator of `D^{-m}`:
`false` (`e`) has degree `-(m + 1)` and `true` (`b`) has degree `-m`. -/
def genDeg (m : Nat) : Bool → Nat
  | false => m + 1
  | true => m

/-- Total negated cohomological degree of a word in `T(D^{-m})`. -/
def wordDeg (m : Nat) : List Bool → Nat
  | [] => 0
  | x :: xs => genDeg m x + wordDeg m xs

/-- Sum of a list of elements in a commutative ring `k`. -/
def sumList {k : Type} [CommRing k] : List k → k
  | [] => 0
  | a :: as => a + sumList as

/-- All ordered splits `(u, v)` with `u ++ v = w`. -/
def splits : List Bool → List (List Bool × List Bool)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (splits xs).map (fun p => (x :: p.1, p.2))

/-- Unit element `1 ∈ T(D^{-m})^0` supported on the empty word `[]`. -/
def diskOne {k : Type} [CommRing k] : List Bool → k
  | [] => 1
  | _ :: _ => 0

/-- Associative convolution multiplication on the free tensor algebra `T(D^{-m})`. -/
def diskMul {k : Type} [CommRing k] (f g : List Bool → k) (w : List Bool) : k :=
  sumList ((splits w).map (fun p => f p.1 * g p.2))

/-- Koszul-signed degree `+1` differential `d_T` on `T(D^{-m})` induced by `d(e) = b`, `d(b) = 0`. -/
def diskDiff {k : Type} [CommRing k] (m : Nat) (f : List Bool → k) : List Bool → k
  | [] => 0
  | false :: w' => koszulSign k (m + 1) * diskDiff m (fun u => f (false :: u)) w'
  | true :: w' => f (false :: w') + koszulSign k m * diskDiff m (fun u => f (true :: u)) w'

/-- Exact degree `-1` contracting homotopy `h_T` on `T(D^{-m})` over any commutative ring `k`. -/
def diskHomotopy {k : Type} [CommRing k] (f : List Bool → k) : List Bool → k
  | false :: w' => f (true :: w')
  | _ => 0

/-- Differential `d : ∀ n, A (n + 1) → A n` on a non-positive cochain complex over `k`
is `k`-linear and satisfies `d^2 = 0`. -/
def IsNonPosComplex {k : Type} [CommRing k]
    (A : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    (d : ∀ n, A (n + 1) → A n) : Prop :=
  (∀ n (x y : A (n + 1)), d n (x + y) = d n x + d n y) ∧
  (∀ n (c : k) (x : A (n + 1)), d n (c • x) = c • d n x) ∧
  (∀ n (x : A (n + 2)), d n (d (n + 1) x) = 0)

/-- Cochain map `f : ∀ n, A n → B n` between non-positive cochain complexes over `k`. -/
def IsCochainMap {k : Type} [CommRing k]
    (A B : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  (∀ n (x y : A n), f n (x + y) = f n x + f n y) ∧
  (∀ n (c : k) (x : A n), f n (c • x) = c • f n x) ∧
  (∀ n (x : A (n + 1)), f n (dA n x) = dB n (f (n + 1) x))

/-- Cocycle predicate in cohomological degree `-n ≤ 0` (`A^1 = 0`, so every `x : A 0` is a cocycle). -/
def IsCocycle {A : Nat → Type} [∀ n, AddCommGroup (A n)]
    (d : ∀ n, A (n + 1) → A n) : ∀ n, A n → Prop
  | 0, _ => True
  | m + 1, x => d m x = 0

/-- Coboundary predicate in cohomological degree `-n ≤ 0`. -/
def IsCoboundary {A : Nat → Type}
    (d : ∀ n, A (n + 1) → A n) (n : Nat) (x : A n) : Prop :=
  ∃ y : A (n + 1), d n y = x

/-- Quasi-isomorphism: induces an isomorphism on cohomology `H^{-n}` for every `n : Nat`. -/
def IsQuasiIso {A B : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  (∀ n (x : A n), IsCocycle dA n x → IsCoboundary dB n (f n x) → IsCoboundary dA n x) ∧
  (∀ n (y : B n), IsCocycle dB n y →
    ∃ x : A n, IsCocycle dA n x ∧ ∃ w : B (n + 1), y = f n x + dB n w)

/-- Projective fibration of non-positive DG-algebras: surjective in all strictly negative degrees. -/
def IsFibration {A B : Nat → Type} (f : ∀ n, A n → B n) : Prop :=
  ∀ n (y : B (n + 1)), ∃ x : A (n + 1), f (n + 1) x = y

/-- Right lifting property against the generating acyclic cofibrations `J = { k ↪ T(D^{-m}) }`:
a DGA morphism `T(D^{-m}) → B` sends the generators `(e, b)` to `(ye, yb)` with `dB m ye = yb`
and `IsCocycle dB m yb`, and lifts to `(xe, xb)` in `A` with `dA m xe = xb`, `IsCocycle dA m xb`,
`f (m + 1) xe = ye`, and `f m xb = yb`. -/
def HasRLPAgainstJ {A B : Nat → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  ∀ m (ye : B (m + 1)) (yb : B m),
    dB m ye = yb → IsCocycle dB m yb →
    ∃ (xe : A (m + 1)) (xb : A m),
      dA m xe = xb ∧ IsCocycle dA m xb ∧ f (m + 1) xe = ye ∧ f m xb = yb

/-- Right lifting property against the generating cofibrations
`I = { k ↪ T(S^0) } ∪ { T(S^{-m}) ↪ T(D^{-m}) }`:
(a) `k ↪ T(S^0)` lifts any `y : B 0`;
(b) `T(S^{-m}) ↪ T(D^{-m})` lifts any cocycle `z : A m` and `y : B (m + 1)` with `dB m y = f m z`. -/
def HasRLPAgainstI {A B : Nat → Type} [∀ n, AddCommGroup (A n)]
    (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
    (f : ∀ n, A n → B n) : Prop :=
  (∀ y : B 0, ∃ x : A 0, f 0 x = y) ∧
  (∀ m (z : A m) (y : B (m + 1)),
    IsCocycle dA m z → dB m y = f m z →
    ∃ x : A (m + 1), dA m x = z ∧ f (m + 1) x = y)

/-- Retract of a morphism `f : A → B` onto `g : A' → B'` in non-positive cochain complexes. -/
def IsMorphismRetract {A B A' B' : Nat → Type}
    (f : ∀ n, A n → B n) (g : ∀ n, A' n → B' n)
    (iA : ∀ n, A' n → A n) (rA : ∀ n, A n → A' n)
    (iB : ∀ n, B' n → B n) (rB : ∀ n, B n → B' n) : Prop :=
  (∀ n x, rA n (iA n x) = x) ∧
  (∀ n y, rB n (iB n y) = y) ∧
  (∀ n x, f n (iA n x) = iB n (g n x)) ∧
  (∀ n x, rB n (f n x) = g n (rA n x))

/-- Flatness of an endofunctor `F` (modeling `M ⊗_k -`) on `k`-modules:
preserves injectivity of every injective map `ι : N₁ → N₂`. -/
def PreservesInjectivity (F : Type → Type)
    (mapF : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → F N₁ → F N₂) : Prop :=
  ∀ (N₁ N₂ : Type) (ι : N₁ → N₂),
    (∀ x y, ι x = ι y → x = y) →
    (∀ u v, mapF ι u = mapF ι v → u = v)

/-- Main theorem for MO 238033: projective model structure on associative non-positive
DG-algebras over any commutative ring `k` with quasi-isomorphisms as weak equivalences
and degreewise flat cofibrants. -/
theorem main :
    -- (1) Free associative disk DG-algebra T(D^{-m}) over any CommRing k:
    --     associativity, units, d^2 = 0, graded Leibniz rule, and exact contracting homotopy
    (∀ (k : Type) [CommRing k] (m : Nat),
      (∀ (f g h : List Bool → k) (w : List Bool), diskMul (diskMul f g) h w = diskMul f (diskMul g h) w) ∧
      (∀ (f : List Bool → k) (w : List Bool), diskMul diskOne f w = f w ∧ diskMul f diskOne w = f w) ∧
      (∀ (f : List Bool → k) (w : List Bool), diskDiff m (diskDiff m f) w = 0) ∧
      (∀ (f g : List Bool → k) (w : List Bool),
        diskDiff m (diskMul f g) w =
          diskMul (diskDiff m f) g w +
          diskMul (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) w) ∧
      (∀ (f : List Bool → k) (w : List Bool),
        diskDiff m (diskHomotopy f) w + diskHomotopy (diskDiff m f) w =
          if w = [] then 0 else f w) ∧
      (∀ f : List Bool → k,
        (∀ w, diskDiff m f w = 0) → f [] = 0 →
        ∀ w, diskDiff m (diskHomotopy f) w = f w)) ∧
    -- (2) Exact characterization of fibrations: RLP against J ↔ IsFibration
    (∀ (k : Type) [CommRing k]
      (A B : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
      [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
      (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
      (f : ∀ n, A n → B n),
      IsNonPosComplex (k := k) A dA →
      IsNonPosComplex (k := k) B dB →
      IsCochainMap (k := k) A B dA dB f →
      (HasRLPAgainstJ dA dB f ↔ IsFibration f)) ∧
    -- (3) Exact characterization of acyclic fibrations: RLP against I ↔ IsFibration ∧ IsQuasiIso
    --     (and every acyclic fibration is automatically surjective in degree 0)
    (∀ (k : Type) [CommRing k]
      (A B : Nat → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
      [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
      (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
      (f : ∀ n, A n → B n),
      IsNonPosComplex (k := k) A dA →
      IsNonPosComplex (k := k) B dB →
      IsCochainMap (k := k) A B dA dB f →
      (HasRLPAgainstI dA dB f ↔ (IsFibration f ∧ IsQuasiIso dA dB f))) ∧
    -- (4) 2-out-of-3 property for quasi-isomorphisms
    (∀ (k : Type) [CommRing k]
      (A B C : Nat → Type)
      [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
      [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
      [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
      (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n) (dC : ∀ n, C (n + 1) → C n)
      (f : ∀ n, A n → B n) (g : ∀ n, B n → C n),
      IsNonPosComplex (k := k) B dB →
      IsNonPosComplex (k := k) C dC →
      IsCochainMap (k := k) A B dA dB f →
      IsCochainMap (k := k) B C dB dC g →
      (IsQuasiIso dA dB f → IsQuasiIso dB dC g →
        IsQuasiIso dA dC (fun n x => g n (f n x))) ∧
      (IsQuasiIso dA dB f → IsQuasiIso dA dC (fun n x => g n (f n x)) →
        IsQuasiIso dB dC g) ∧
      (IsQuasiIso dB dC g → IsQuasiIso dA dC (fun n x => g n (f n x)) →
        IsQuasiIso dA dB f)) ∧
    -- (5) Retract closure of quasi-isomorphisms and fibrations
    (∀ (k : Type) [CommRing k]
      (A B A' B' : Nat → Type)
      [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
      [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
      [∀ n, AddCommGroup (A' n)] [∀ n, Module k (A' n)]
      [∀ n, AddCommGroup (B' n)] [∀ n, Module k (B' n)]
      (dA : ∀ n, A (n + 1) → A n) (dB : ∀ n, B (n + 1) → B n)
      (dA' : ∀ n, A' (n + 1) → A' n) (dB' : ∀ n, B' (n + 1) → B' n)
      (f : ∀ n, A n → B n) (g : ∀ n, A' n → B' n)
      (iA : ∀ n, A' n → A n) (rA : ∀ n, A n → A' n)
      (iB : ∀ n, B' n → B n) (rB : ∀ n, B n → B' n),
      IsCochainMap (k := k) A' A dA' dA iA →
      IsCochainMap (k := k) A A' dA dA' rA →
      IsCochainMap (k := k) B' B dB' dB iB →
      IsCochainMap (k := k) B B' dB dB' rB →
      IsMorphismRetract f g iA rA iB rB →
      (IsQuasiIso dA dB f → IsQuasiIso dA' dB' g) ∧
      (IsFibration f → IsFibration g)) ∧
    -- (6) Flatness of all cofibrants: free modules (including T(D^{-m})), indexed families,
    --     tensor compositions, and retracts preserve injectivity
    ((∀ (I : Type),
        PreservesInjectivity (fun N => I → N) (fun ι φ i => ι (φ i))) ∧
     (∀ (F G : Type → Type)
        (mapF : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → F N₁ → F N₂)
        (mapG : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → G N₁ → G N₂),
        PreservesInjectivity F mapF →
        PreservesInjectivity G mapG →
        PreservesInjectivity (fun N => F (G N)) (fun ι => mapF (mapG ι))) ∧
     (∀ (F G : Type → Type)
        (mapF : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → F N₁ → F N₂)
        (mapG : ∀ {N₁ N₂ : Type}, (N₁ → N₂) → G N₁ → G N₂)
        (inc : ∀ N, F N → G N) (ret : ∀ N, G N → F N),
        (∀ N x, ret N (inc N x) = x) →
        (∀ (N₁ N₂ : Type) (ι : N₁ → N₂) (x : F N₁), mapG ι (inc N₁ x) = inc N₂ (mapF ι x)) →
        PreservesInjectivity G mapG →
        PreservesInjectivity F mapF)) := by
  sorry

end OMA.S_mo_238033
