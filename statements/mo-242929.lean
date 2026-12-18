import Mathlib.Init

/-!
# Stable Homotopy Transfer for Attaching One Cell (mo-242929)

Formalizes the algebraic-topological / chain-complex theory of stable transfers
for the cofiber sequence `S^k --c--> X --p--> X' = Cone(c)` obtained by attaching
a single `(k+1)`-cell:

1. **Exact Cofiber Triangle of the Mapping Cone `Cone(c)`**: For any chain map
   `c : S -> X` between arbitrary `Nat`-graded chain complexes of abelian groups,
   the mapping cone `Cone(c)` is a chain complex (`d^2 = 0`), the canonical
   inclusion `p : X -> Cone(c)` and connecting projection `delta : Cone(c) -> S[-1]`
   are chain maps, `delta o p = 0`, and `p o c` is chain-nullhomotopic (`p o c ~ 0`).
2. **General Transfer Obstruction Theorem**: For any `Cone(c)` over a chain
   complex `S` and any integer `m : Int`, if there exists a degree-`m` transfer
   `tau : Cone(c) -> X` with `p o tau ~ m * id_{Cone(c)}`, then the scaled
   connecting map `m * delta : Cone(c) -> S[-1]` is chain-nullhomotopic.
3. **Sharp Divisibility Criterion on One-Cell Moore Complexes `Cone(q : S^k -> S^k)`**:
   For every `k : Nat`, `q : Int`, and `m : Int`, attaching a `(k+1)`-cell to the
   `k`-sphere chain complex `S^k` along the degree-`q` map `c_q : S^k -> S^k`
   admits a degree-`m` transfer chain map `tau : Cone(c_q) -> S^k` with
   `p o tau ~ m * id_{Cone(c_q)}` IF AND ONLY IF `q | m`.
   In particular, for `m = 1` and any `q >= 2` (or for Becker-Gottlieb Euler
   characteristic `m = 2` and any odd `q`), no such transfer exists.
-/

namespace OMA.S_mo_242929

/-- Abelian group axioms on a carrier `A`. -/
def IsAbGroup (A : Type) (z : A) (add : A → A → A) (neg : A → A) : Prop :=
  (∀ x y w, add (add x y) w = add x (add y w)) ∧
  (∀ x y, add x y = add y x) ∧
  (∀ x, add z x = x) ∧
  (∀ x, add (neg x) x = z)

/-- Additive homomorphism between two abelian groups. -/
def IsHom {A B : Type} (addA : A → A → A) (addB : B → B → B) (f : A → B) : Prop :=
  ∀ x y, f (addA x y) = addB (f x) (f y)

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul {A : Type} (z : A) (add : A → A → A) : Nat → A → A
  | 0, _ => z
  | n + 1, x => add x (nsmul z add n x)

/-- Integer scalar multiplication `m * x` in an abelian group. -/
def zsmul {A : Type} (z : A) (add : A → A → A) (neg : A → A) (m : Int) (x : A) : A :=
  match m with
  | Int.ofNat n => nsmul z add n x
  | Int.negSucc n => neg (nsmul z add (n + 1) x)

/-- `Nat`-graded chain complex of abelian groups with differential `d_n : X_{n+1} -> X_n`. -/
def IsChainComplex
    (X : Nat → Type)
    (z : ∀ n, X n)
    (add : ∀ n, X n → X n → X n)
    (neg : ∀ n, X n → X n)
    (d : ∀ n, X (n + 1) → X n) : Prop :=
  (∀ n, IsAbGroup (X n) (z n) (add n) (neg n)) ∧
  (∀ n, IsHom (add (n + 1)) (add n) (d n)) ∧
  (∀ n x, d n (d (n + 1) x) = z n)

/-- Chain map between `Nat`-graded chain complexes. -/
def IsChainMap
    {X Y : Nat → Type}
    (addX : ∀ n, X n → X n → X n)
    (addY : ∀ n, Y n → Y n → Y n)
    (dX : ∀ n, X (n + 1) → X n)
    (dY : ∀ n, Y (n + 1) → Y n)
    (f : ∀ n, X n → Y n) : Prop :=
  (∀ n, IsHom (addX n) (addY n) (f n)) ∧
  (∀ n x, dY n (f (n + 1) x) = f n (dX n x))

/-- Chain homotopy `f ~ g` between two chain maps `f, g : X -> Y`. -/
def ChainHomotopic
    {X Y : Nat → Type}
    (addX : ∀ n, X n → X n → X n)
    (addY : ∀ n, Y n → Y n → Y n)
    (negY : ∀ n, Y n → Y n)
    (dX : ∀ n, X (n + 1) → X n)
    (dY : ∀ n, Y (n + 1) → Y n)
    (f g : ∀ n, X n → Y n) : Prop :=
  ∃ h : ∀ n, X n → Y (n + 1),
    (∀ n, IsHom (addX n) (addY (n + 1)) (h n)) ∧
    (∀ x, addY 0 (f 0 x) (negY 0 (g 0 x)) = dY 0 (h 0 x)) ∧
    (∀ n x, addY (n + 1) (f (n + 1) x) (negY (n + 1) (g (n + 1) x)) =
      addY (n + 1) (dY (n + 1) (h (n + 1) x)) (h n (dX n x)))

/-- Mapping cone carrier `Cone(c)_0 = X_0`, `Cone(c)_{n+1} = X_{n+1} × S_n`. -/
def ConeObj (X S : Nat → Type) : Nat → Type
  | 0 => X 0
  | n + 1 => X (n + 1) × S n

/-- Zero element of `Cone(c)_n`. -/
def coneZero {X S : Nat → Type} (zX : ∀ n, X n) (zS : ∀ n, S n) : ∀ n, ConeObj X S n
  | 0 => zX 0
  | n + 1 => (zX (n + 1), zS n)

/-- Addition on `Cone(c)_n`. -/
def coneAdd {X S : Nat → Type}
    (addX : ∀ n, X n → X n → X n)
    (addS : ∀ n, S n → S n → S n) :
    ∀ n, ConeObj X S n → ConeObj X S n → ConeObj X S n
  | 0, x, y => addX 0 x y
  | n + 1, (x1, s1), (x2, s2) => (addX (n + 1) x1 x2, addS n s1 s2)

/-- Negation on `Cone(c)_n`. -/
def coneNeg {X S : Nat → Type}
    (negX : ∀ n, X n → X n)
    (negS : ∀ n, S n → S n) :
    ∀ n, ConeObj X S n → ConeObj X S n
  | 0, x => negX 0 x
  | n + 1, (x, s) => (negX (n + 1) x, negS n s)

/-- Mapping cone differential `d_Cone(x, s) = (d_X x + c s, - d_S s)`. -/
def coneDiff {X S : Nat → Type}
    (addX : ∀ n, X n → X n → X n)
    (negS : ∀ n, S n → S n)
    (dX : ∀ n, X (n + 1) → X n)
    (dS : ∀ n, S (n + 1) → S n)
    (c : ∀ n, S n → X n) :
    ∀ n, ConeObj X S (n + 1) → ConeObj X S n
  | 0, (x, s) => addX 0 (dX 0 x) (c 0 s)
  | n + 1, (x, s) => (addX (n + 1) (dX (n + 1) x) (c (n + 1) s), negS n (dS n s))

/-- Canonical cofiber inclusion `p : X -> Cone(c)`. -/
def coneIncl {X S : Nat → Type} (zS : ∀ n, S n) : ∀ n, X n → ConeObj X S n
  | 0, x => x
  | n + 1, x => (x, zS n)

/-- Shifted complex `S[-1]` with `(S[-1])_0 = Unit`, `(S[-1])_{n+1} = S_n`. -/
def ShiftObj (S : Nat → Type) : Nat → Type
  | 0 => Unit
  | n + 1 => S n

/-- Zero element of `S[-1]`. -/
def shiftZero {S : Nat → Type} (zS : ∀ n, S n) : ∀ n, ShiftObj S n
  | 0 => ()
  | n + 1 => zS n

/-- Addition on `S[-1]`. -/
def shiftAdd {S : Nat → Type} (addS : ∀ n, S n → S n → S n) :
    ∀ n, ShiftObj S n → ShiftObj S n → ShiftObj S n
  | 0, _, _ => ()
  | n + 1, s1, s2 => addS n s1 s2

/-- Negation on `S[-1]`. -/
def shiftNeg {S : Nat → Type} (negS : ∀ n, S n → S n) :
    ∀ n, ShiftObj S n → ShiftObj S n
  | 0, _ => ()
  | n + 1, s => negS n s

/-- Differential on `S[-1]`: `-d_S` in degrees `>= 1` and `0` into degree `0`. -/
def shiftDiff {S : Nat → Type} (negS : ∀ n, S n → S n) (dS : ∀ n, S (n + 1) → S n) :
    ∀ n, ShiftObj S (n + 1) → ShiftObj S n
  | 0, _ => ()
  | n + 1, s => negS n (dS n s)

/-- Canonical connecting projection `delta : Cone(c) -> S[-1]`. -/
def coneProj {X S : Nat → Type} : ∀ n, ConeObj X S n → ShiftObj S n
  | 0, _ => ()
  | _ + 1, (_, s) => s

/-- The `k`-sphere chain complex `S^k`: `Int` in degree `k` and `Unit` elsewhere. -/
def SphereObj (k n : Nat) : Type :=
  if n = k then Int else Unit

/-- Zero element of `S^k_n`. -/
def sphereZero (k n : Nat) : SphereObj k n :=
  if h : n = k then by simpa [SphereObj, h] using (0 : Int)
  else by simpa [SphereObj, h] using ()

/-- Addition on `S^k_n`. -/
def sphereAdd (k n : Nat) : SphereObj k n → SphereObj k n → SphereObj k n :=
  if h : n = k then by
    simpa [SphereObj, h] using (fun a b : Int => a + b)
  else by
    simpa [SphereObj, h] using (fun _ _ : Unit => ())

/-- Negation on `S^k_n`. -/
def sphereNeg (k n : Nat) : SphereObj k n → SphereObj k n :=
  if h : n = k then by
    simpa [SphereObj, h] using (fun a : Int => -a)
  else by
    simpa [SphereObj, h] using (fun _ : Unit => ())

/-- Zero differential on `S^k`. -/
def sphereDiff (k n : Nat) (_ : SphereObj k (n + 1)) : SphereObj k n :=
  sphereZero k n

/-- Degree-`q` attaching map `c_q : S^k -> S^k` (multiplication by `q` in degree `k`). -/
def sphereDegMap (k : Nat) (q : Int) (n : Nat) : SphereObj k n → SphereObj k n :=
  if h : n = k then by
    simpa [SphereObj, h] using (fun a : Int => q * a)
  else by
    simpa [SphereObj, h] using (fun _ : Unit => ())

/-- Main theorem establishing the mapping cone cofiber triangle, the general
degree-`m` transfer obstruction `p o tau ~ m * id => m * delta ~ 0`, and the
sharp `q | m` criterion for attaching a single cell `c_q : S^k -> S^k`. -/
theorem main :
    -- (1) Cofiber sequence exactness for any chain map c : S -> X
    (∀ (X S : Nat → Type)
       (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
       (dX : ∀ n, X (n + 1) → X n)
       (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
       (dS : ∀ n, S (n + 1) → S n)
       (c : ∀ n, S n → X n),
      IsChainComplex X zX addX negX dX →
      IsChainComplex S zS addS negS dS →
      IsChainMap addS addX dS dX c →
      IsChainComplex (ConeObj X S) (coneZero zX zS) (coneAdd addX addS)
        (coneNeg negX negS) (coneDiff addX negS dX dS c) ∧
      IsChainMap addX (coneAdd addX addS) dX (coneDiff addX negS dX dS c) (coneIncl zS) ∧
      IsChainMap (coneAdd addX addS) (shiftAdd addS) (coneDiff addX negS dX dS c)
        (shiftDiff negS dS) (coneProj (X := X) (S := S)) ∧
      (∀ (n : Nat) (x : X n), coneProj n (coneIncl zS n x) = shiftZero zS n) ∧
      ChainHomotopic addS (coneAdd addX addS) (coneNeg negX negS)
        dS (coneDiff addX negS dX dS c)
        (fun n s => coneIncl zS n (c n s))
        (fun n _ => coneZero zX zS n)) ∧
    -- (2) General transfer obstruction: p o tau ~ m * id_{Cone(c)} implies m * delta ~ 0
    (∀ (X S : Nat → Type)
       (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
       (dX : ∀ n, X (n + 1) → X n)
       (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
       (dS : ∀ n, S (n + 1) → S n)
       (c : ∀ n, S n → X n)
       (m : Int)
       (tau : ∀ n, ConeObj X S n → X n),
      IsChainComplex S zS addS negS dS →
      ChainHomotopic (coneAdd addX addS) (coneAdd addX addS) (coneNeg negX negS)
        (coneDiff addX negS dX dS c) (coneDiff addX negS dX dS c)
        (fun n y => coneIncl zS n (tau n y))
        (fun n y => zsmul (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) m y) →
      ChainHomotopic (coneAdd addX addS) (shiftAdd addS) (shiftNeg negS)
        (coneDiff addX negS dX dS c) (shiftDiff negS dS)
        (fun n y => zsmul (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) m (coneProj n y))
        (fun n _ => shiftZero zS n)) ∧
    -- (3) Sharp transfer criterion on Moore complexes Cone(q : S^k -> S^k): exists iff q | m
    (∀ (k : Nat) (q m : Int),
      (∃ tau : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → SphereObj k n,
        IsChainMap (coneAdd (sphereAdd k) (sphereAdd k)) (sphereAdd k)
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (sphereDiff k) tau ∧
        ChainHomotopic
          (coneAdd (sphereAdd k) (sphereAdd k))
          (coneAdd (sphereAdd k) (sphereAdd k))
          (coneNeg (sphereNeg k) (sphereNeg k))
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (fun n y => coneIncl (sphereZero k) n (tau n y))
          (fun n y => zsmul
            (coneZero (sphereZero k) (sphereZero k) n)
            (coneAdd (sphereAdd k) (sphereAdd k) n)
            (coneNeg (sphereNeg k) (sphereNeg k) n) m y)) ↔
      (q ∣ m)) := by
  sorry

end OMA.S_mo_242929
