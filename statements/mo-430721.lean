import Mathlib.Init

/-!
# Verma Modules and Borel-Weil (mo-430721)

We formalize the precise algebraic and representation-theoretic relationship between the
Verma module construction (induction from the positive Borel subalgebra `b^+`) and the
Borel-Weil construction (holomorphic/polynomial global sections of `G x_{B^-} k_lambda`
for the negative Borel subgroup `B^-`), together with the exact explanation for the
Borel subalgebra/subgroup flip, for `sl_2(Q)` and `SL_2(Q)`:

1. **Verma induction from `b^+`**: For every dominant integral weight `n : Nat`, there exists
   an `sl_2`-module `V` with a `b^+`-highest-weight generator `v0` satisfying the universal
   property `Hom_{sl_2}(V, W) ≃ BPlusHWVec W n`, together with a unique maximal proper
   submodule `ker pi` whose quotient `L = V / ker pi` is irreducible.
2. **Borel-Weil coinduction from `B^-`**: For every `n : Nat`, there exists an `sl_2`-module
   `BW` whose elements are in bijection with all polynomial `B^-`-equivariant global sections
   `F : SL_2(Q) -> Q` satisfying `F(g * b^-(t, u)) = t^(-n) * F(g)`, and evaluation at the
   identity `I in SL_2(Q)` is a nonzero `b^-`-equivariant functional of weight `n`.
3. **Exact bridge & contragredient duality**: `L` is isomorphic as an `sl_2`-module to `BW`;
   there is a Shapovalov `sl_2`-homomorphism `Shap : V -> V^tau` into the Chevalley
   `tau`-twisted dual with `ker Shap = ker pi`, and an injective `sl_2`-homomorphism
   `BW -> V^tau` having the same image as `Shap`; moreover, for every `sl_2`-module `W`,
   `b^-`-equivariant projections `W -> Q_n` correspond bijectively to `b^+`-highest-weight
   vectors of weight `n` in `W^tau`.
4. **Sharp Borel-flip obstruction**: For every `n >= 1`, every polynomial `B^+`-equivariant
   section `F : SL_2(Q) -> Q` satisfying `F(g * b^+(t, u)) = t^(-n) * F(g)` vanishes
   identically on `SL_2(Q)`, whereas `B^-` admits nonzero sections.
-/

namespace OMA.S_mo_430721

/-! ## Rational Vector Spaces and `sl_2`-Modules -/

structure QVec where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Rat → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_zero : ∀ r, smul r zero = zero
  zero_smul : ∀ x, smul 0 x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)

structure QLinMap (V W : QVec) where
  fn : V.Carrier → W.Carrier
  map_zero : fn V.zero = W.zero
  map_add : ∀ x y, fn (V.add x y) = W.add (fn x) (fn y)
  map_smul : ∀ r x, fn (V.smul r x) = W.smul r (fn x)

abbrev qVecRat : QVec where
  Carrier := Rat
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_left_neg := Rat.neg_add_cancel
  add_comm := Rat.add_comm
  smul_zero := Rat.mul_zero
  zero_smul := Rat.zero_mul
  one_smul := Rat.one_mul
  mul_smul := Rat.mul_assoc
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul

structure Sl2Mod where
  V : QVec
  actE : QLinMap V V
  actH : QLinMap V V
  actF : QLinMap V V
  bracket_HE : ∀ v, V.add (actH.fn (actE.fn v)) (V.neg (actE.fn (actH.fn v))) =
    V.smul 2 (actE.fn v)
  bracket_HF : ∀ v, V.add (actH.fn (actF.fn v)) (V.neg (actF.fn (actH.fn v))) =
    V.smul (-2) (actF.fn v)
  bracket_EF : ∀ v, V.add (actE.fn (actF.fn v)) (V.neg (actF.fn (actE.fn v))) =
    actH.fn v

structure Sl2Hom (M N : Sl2Mod) where
  toLin : QLinMap M.V N.V
  commE : ∀ v, toLin.fn (M.actE.fn v) = N.actE.fn (toLin.fn v)
  commH : ∀ v, toLin.fn (M.actH.fn v) = N.actH.fn (toLin.fn v)
  commF : ∀ v, toLin.fn (M.actF.fn v) = N.actF.fn (toLin.fn v)

structure Sl2Submod (M : Sl2Mod) where
  P : M.V.Carrier → Prop
  zero_mem : P M.V.zero
  add_mem : ∀ x y, P x → P y → P (M.V.add x y)
  smul_mem : ∀ r x, P x → P (M.V.smul r x)
  actE_mem : ∀ x, P x → P (M.actE.fn x)
  actH_mem : ∀ x, P x → P (M.actH.fn x)
  actF_mem : ∀ x, P x → P (M.actF.fn x)

def IsProperSubmod {M : Sl2Mod} (S : Sl2Submod M) : Prop :=
  ∃ x : M.V.Carrier, ¬ S.P x

def IsIrreducible (M : Sl2Mod) : Prop :=
  (∃ v : M.V.Carrier, v ≠ M.V.zero) ∧
  ∀ (S : Sl2Submod M) (v : M.V.Carrier), S.P v → v ≠ M.V.zero → ∀ x : M.V.Carrier, S.P x

/-- Positive-Borel `b^+`-highest-weight vector of weight `n`: `H v = n v`, `E v = 0`. -/
structure BPlusHWVec (M : Sl2Mod) (n : Nat) where
  vec : M.V.Carrier
  wtH : M.actH.fn vec = M.V.smul (n : Rat) vec
  annE : M.actE.fn vec = M.V.zero

/-- Negative-Borel `b^-`-equivariant linear functional of weight `n`:
    `phi(H v) = n * phi(v)` and `phi(F v) = 0`. -/
structure BMinusProj (M : Sl2Mod) (n : Nat) where
  func : QLinMap M.V qVecRat
  wtH : ∀ v, func.fn (M.actH.fn v) = (n : Rat) * func.fn v
  annF : ∀ v, func.fn (M.actF.fn v) = 0

/-! ## Chevalley `tau`-Twisted Contragredient Dual -/

def dualQVec (V : QVec) : QVec where
  Carrier := QLinMap V qVecRat
  zero :=
    { fn := fun _ => (0 : Rat)
      map_zero := rfl
      map_add := fun _ _ => (Rat.zero_add (0 : Rat)).symm
      map_smul := fun r _ => (Rat.mul_zero r).symm }
  add f g :=
    { fn := fun v => f.fn v + g.fn v
      map_zero := by rw [f.map_zero, g.map_zero]; exact Rat.zero_add 0
      map_add := fun x y => by
        rw [f.map_add, g.map_add]
        show (f.fn x + f.fn y) + (g.fn x + g.fn y) = (f.fn x + g.fn x) + (f.fn y + g.fn y)
        rw [Rat.add_assoc, ← Rat.add_assoc (f.fn y) (g.fn x) (g.fn y),
          Rat.add_comm (f.fn y) (g.fn x), Rat.add_assoc (g.fn x), ← Rat.add_assoc]
      map_smul := fun r x => by
        rw [f.map_smul, g.map_smul]
        exact (Rat.mul_add r (f.fn x) (g.fn x)).symm }
  neg f :=
    { fn := fun v => -f.fn v
      map_zero := by rw [f.map_zero]; exact Rat.neg_zero
      map_add := fun x y => by
        rw [f.map_add]
        exact Rat.neg_add
      map_smul := fun r x => by
        rw [f.map_smul]
        exact (Rat.mul_neg r (f.fn x)).symm }
  smul r f :=
    { fn := fun v => r * f.fn v
      map_zero := by rw [f.map_zero]; exact Rat.mul_zero r
      map_add := fun x y => by
        rw [f.map_add]
        exact Rat.mul_add r (f.fn x) (f.fn y)
      map_smul := fun s x => by
        rw [f.map_smul]
        show r * (s * f.fn x) = s * (r * f.fn x)
        rw [← Rat.mul_assoc, Rat.mul_comm r s, Rat.mul_assoc] }
  add_assoc f g h := by
    cases f; cases g; cases h; congr 1; funext x; exact Rat.add_assoc _ _ _
  zero_add f := by
    cases f; congr 1; funext x; exact Rat.zero_add _
  add_zero f := by
    cases f; congr 1; funext x; exact Rat.add_zero _
  add_left_neg f := by
    cases f; congr 1; funext x; exact Rat.neg_add_cancel _
  add_comm f g := by
    cases f; cases g; congr 1; funext x; exact Rat.add_comm _ _
  smul_zero r := by
    congr 1; funext x; exact Rat.mul_zero r
  zero_smul f := by
    cases f; congr 1; funext x; exact Rat.zero_mul _
  one_smul f := by
    cases f; congr 1; funext x; exact Rat.one_mul _
  mul_smul r s f := by
    cases f; congr 1; funext x; exact Rat.mul_assoc r s _
  smul_add r f g := by
    cases f; cases g; congr 1; funext x; exact Rat.mul_add r _ _
  add_smul r s f := by
    cases f; congr 1; funext x; exact Rat.add_mul r s _

def precompDual {V : QVec} (T : QLinMap V V) : QLinMap (dualQVec V) (dualQVec V) where
  fn f :=
    ({ fn := fun v => f.fn (T.fn v)
       map_zero := by rw [T.map_zero, f.map_zero]
       map_add := fun x y => by rw [T.map_add, f.map_add]
       map_smul := fun r x => by rw [T.map_smul, f.map_smul] } : QLinMap V qVecRat)
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Chevalley `tau`-twisted dual `M^tau`: `(H f)(v) = f(H v)`, `(E f)(v) = f(F v)`,
    `(F f)(v) = f(E v)`. -/
def tauDual (M : Sl2Mod) : Sl2Mod where
  V := dualQVec M.V
  actE := precompDual M.actF
  actH := precompDual M.actH
  actF := precompDual M.actE
  bracket_HE f := by
    have hmap_neg : ∀ x, f.fn (M.V.neg x) = -f.fn x := by
      intro x
      have h1 : f.fn (M.V.add (M.V.neg x) x) = (0 : Rat) := by rw [M.V.add_left_neg, f.map_zero]
      rw [f.map_add] at h1
      have h2 := congrArg (· + (-f.fn x)) h1
      dsimp only at h2
      rw [Rat.add_assoc, Rat.add_comm (f.fn x) (-f.fn x), Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h2
      exact h2
    have hfun : (fun v => f.fn (M.actF.fn (M.actH.fn v)) + -f.fn (M.actH.fn (M.actF.fn v))) =
        (fun v => (2 : Rat) * f.fn (M.actF.fn v)) := by
      funext v
      have hbr := congrArg f.fn (M.bracket_HF v)
      rw [f.map_add, hmap_neg, f.map_smul] at hbr
      have hneg := congrArg (- ·) hbr
      dsimp only at hneg
      rw [Rat.neg_add, Rat.neg_neg, Rat.add_comm] at hneg
      have h2 : -((-2 : Rat) * f.fn (M.actF.fn v)) = (2 : Rat) * f.fn (M.actF.fn v) := by
        rw [Rat.neg_mul, Rat.neg_neg]
      exact hneg.trans h2
    cases f
    dsimp only [dualQVec, precompDual]
    congr 1
  bracket_HF f := by
    have hmap_neg : ∀ x, f.fn (M.V.neg x) = -f.fn x := by
      intro x
      have h1 : f.fn (M.V.add (M.V.neg x) x) = (0 : Rat) := by rw [M.V.add_left_neg, f.map_zero]
      rw [f.map_add] at h1
      have h2 := congrArg (· + (-f.fn x)) h1
      dsimp only at h2
      rw [Rat.add_assoc, Rat.add_comm (f.fn x) (-f.fn x), Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h2
      exact h2
    have hfun : (fun v => f.fn (M.actE.fn (M.actH.fn v)) + -f.fn (M.actH.fn (M.actE.fn v))) =
        (fun v => (-2 : Rat) * f.fn (M.actE.fn v)) := by
      funext v
      have hbr := congrArg f.fn (M.bracket_HE v)
      rw [f.map_add, hmap_neg, f.map_smul] at hbr
      have hneg := congrArg (- ·) hbr
      dsimp only at hneg
      rw [Rat.neg_add, Rat.neg_neg, Rat.add_comm] at hneg
      have h2 : -((2 : Rat) * f.fn (M.actE.fn v)) = (-2 : Rat) * f.fn (M.actE.fn v) := by
        rw [Rat.neg_mul]
      exact hneg.trans h2
    cases f
    dsimp only [dualQVec, precompDual]
    congr 1
  bracket_EF f := by
    have hmap_neg : ∀ x, f.fn (M.V.neg x) = -f.fn x := by
      intro x
      have h1 : f.fn (M.V.add (M.V.neg x) x) = (0 : Rat) := by rw [M.V.add_left_neg, f.map_zero]
      rw [f.map_add] at h1
      have h2 := congrArg (· + (-f.fn x)) h1
      dsimp only at h2
      rw [Rat.add_assoc, Rat.add_comm (f.fn x) (-f.fn x), Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h2
      exact h2
    have hfun : (fun v => f.fn (M.actE.fn (M.actF.fn v)) + -f.fn (M.actF.fn (M.actE.fn v))) =
        (fun v => f.fn (M.actH.fn v)) := by
      funext v
      have hbr := congrArg f.fn (M.bracket_EF v)
      rw [f.map_add, hmap_neg] at hbr
      exact hbr
    cases f
    dsimp only [dualQVec, precompDual]
    congr 1

/-! ## Algebraic Group `SL_2(Q)`, Borel Subgroups `B^-`, `B^+`, and Polynomial Sections -/

structure SL2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  det_eq : a * d - b * c = 1

def SL2.one : SL2 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_eq := by
    rw [Rat.mul_one, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

def SL2.mul (g h : SL2) : SL2 where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_eq := by
    have hg := g.det_eq
    have hh := h.det_eq
    have hid : (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
        (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
        (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by
      simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul, Rat.mul_neg, Rat.neg_mul,
        Rat.neg_add, Rat.neg_neg]
      have h1 : g.a * h.a * (g.c * h.b) = g.a * h.b * (g.c * h.a) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.a g.c h.b, Rat.mul_comm h.a g.c,
          Rat.mul_assoc g.c h.a h.b, Rat.mul_comm h.a h.b, ← Rat.mul_assoc g.c h.b h.a,
          Rat.mul_comm g.c h.b, Rat.mul_assoc h.b g.c h.a]
      have h2 : g.b * h.c * (g.d * h.d) = g.b * h.d * (g.d * h.c) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.c g.d h.d, Rat.mul_comm h.c g.d,
          Rat.mul_assoc g.d h.c h.d, Rat.mul_comm h.c h.d, ← Rat.mul_assoc g.d h.d h.c,
          Rat.mul_comm g.d h.d, Rat.mul_assoc h.d g.d h.c]
      have h3 : g.a * h.a * (g.d * h.d) = g.a * g.d * (h.a * h.d) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.a g.d h.d, Rat.mul_comm h.a g.d,
          Rat.mul_assoc g.d h.a h.d]
      have h4 : g.b * h.c * (g.c * h.b) = g.b * g.c * (h.b * h.c) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.c g.c h.b, Rat.mul_comm h.c g.c,
          Rat.mul_assoc g.c h.c h.b, Rat.mul_comm h.c h.b]
      have h5 : g.a * h.b * (g.d * h.c) = g.a * g.d * (h.b * h.c) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.b g.d h.c, Rat.mul_comm h.b g.d,
          Rat.mul_assoc g.d h.b h.c]
      have h6 : g.b * h.d * (g.c * h.a) = g.b * g.c * (h.a * h.d) := by
        rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc h.d g.c h.a, Rat.mul_comm h.d g.c,
          Rat.mul_assoc g.c h.d h.a, Rat.mul_comm h.d h.a]
      rw [h1, h2, h3, h4, h5, h6]
      let p1 := g.a * h.b * (g.c * h.a)
      let p2 := g.b * h.d * (g.d * h.c)
      let x1 := g.a * g.d * (h.a * h.d)
      let x2 := g.b * g.c * (h.b * h.c)
      let y1 := g.a * g.d * (h.b * h.c)
      let y2 := g.b * g.c * (h.a * h.d)
      have hc1 : (p1 + x2) + (x1 + p2) + (-(p1) + -(y2) + (-(y1) + -(p2))) =
          ((p1 + -p1) + (p2 + -p2)) + ((x1 + -y2) + (-y1 + x2)) := by
        ac_rfl
      rw [hc1, Rat.add_comm p1 (-p1), Rat.neg_add_cancel, Rat.add_comm p2 (-p2), Rat.neg_add_cancel,
        Rat.zero_add, Rat.zero_add]
    rw [hid, hg, hh, Rat.mul_one]

def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => r * ratPow r k

def bMinus (t : Rat) (ht : t ≠ 0) (u : Rat) : SL2 where
  a := t
  b := 0
  c := u
  d := t⁻¹
  det_eq := by
    rw [Rat.mul_inv_cancel t ht, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

def bPlus (t : Rat) (ht : t ≠ 0) (u : Rat) : SL2 where
  a := t
  b := u
  c := 0
  d := t⁻¹
  det_eq := by
    rw [Rat.mul_inv_cancel t ht, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

/-- A 4-variable polynomial over `Q`, represented as a list of monomials `(i, j, k, l, coeff)`. -/
abbrev Poly4 := List (Nat × Nat × Nat × Nat × Rat)

def evalPoly4 (P : Poly4) (a b c d : Rat) : Rat :=
  P.foldr (fun m acc => m.2.2.2.2 * ratPow a m.1 * ratPow b m.2.1 * ratPow c m.2.2.1 * ratPow d m.2.2.2.1 + acc) 0

/-- Polynomial global section of `SL_2 x_{B^-} Q_{chi_n}`:
    `F(g * b^-(t, u)) = t^(-n) * F(g)`. -/
def IsBorelWeilSectionMinus (n : Nat) (F : SL2 → Rat) : Prop :=
  (∃ P : Poly4, ∀ g : SL2, F g = evalPoly4 P g.a g.b g.c g.d) ∧
  (∀ (g : SL2) (t : Rat) (ht : t ≠ 0) (u : Rat),
    F (SL2.mul g (bMinus t ht u)) = (ratPow t n)⁻¹ * F g)

/-- Wrong-Borel polynomial global section of `SL_2 x_{B^+} Q_{chi_n}`:
    `F(g * b^+(t, u)) = t^(-n) * F(g)`. -/
def IsBorelWeilSectionPlus (n : Nat) (F : SL2 → Rat) : Prop :=
  (∃ P : Poly4, ∀ g : SL2, F g = evalPoly4 P g.a g.b g.c g.d) ∧
  (∀ (g : SL2) (t : Rat) (ht : t ≠ 0) (u : Rat),
    F (SL2.mul g (bPlus t ht u)) = (ratPow t n)⁻¹ * F g)

/-! ## Main Theorem -/

theorem main :
    ∀ n : Nat,
      ∃ (V L BW : Sl2Mod)
        (v0 : BPlusHWVec V n)
        (pi : Sl2Hom V L)
        (evalSec : BW.V.Carrier → (SL2 → Rat)),
        -- Part 1: Verma universal property (`b^+`-induction) and maximal submodule / irreducible quotient
        (∀ (W : Sl2Mod) (w : BPlusHWVec W n),
          ∃ f : Sl2Hom V W, f.toLin.fn v0.vec = w.vec ∧
            ∀ g : Sl2Hom V W, g.toLin.fn v0.vec = w.vec → g = f) ∧
        (∀ y : L.V.Carrier, ∃ x : V.V.Carrier, pi.toLin.fn x = y) ∧
        (∃ x : V.V.Carrier, pi.toLin.fn x ≠ L.V.zero) ∧
        (∀ S : Sl2Submod V, IsProperSubmod S → ∀ x, S.P x → pi.toLin.fn x = L.V.zero) ∧
        IsIrreducible L ∧
        -- Part 2: Full characterization of Borel-Weil sections on `SL_2 / B^-` and `b^-`-projection
        (∀ x : BW.V.Carrier, IsBorelWeilSectionMinus n (evalSec x)) ∧
        (∀ F : SL2 → Rat, IsBorelWeilSectionMinus n F →
          ∃ x : BW.V.Carrier, evalSec x = F ∧ ∀ y : BW.V.Carrier, evalSec y = F → y = x) ∧
        (∃ evI : BMinusProj BW n,
          (∀ x : BW.V.Carrier, evI.func.fn x = evalSec x SL2.one) ∧
          (∃ x : BW.V.Carrier, evI.func.fn x ≠ 0)) ∧
        -- Part 3: Exact bridge `L ≃ BW ↪ V^tau`, Shapovalov factorization, and Borel-flip duality
        (∃ (iso : Sl2Hom L BW) (inv : Sl2Hom BW L),
          (∀ y, inv.toLin.fn (iso.toLin.fn y) = y) ∧
          (∀ z, iso.toLin.fn (inv.toLin.fn z) = z)) ∧
        (∃ (shap : Sl2Hom V (tauDual V)) (iota : Sl2Hom BW (tauDual V)),
          (∀ x, shap.toLin.fn x = (tauDual V).V.zero ↔ pi.toLin.fn x = L.V.zero) ∧
          (∀ z1 z2, iota.toLin.fn z1 = iota.toLin.fn z2 → z1 = z2) ∧
          (∀ phi : (tauDual V).V.Carrier,
            (∃ z : BW.V.Carrier, iota.toLin.fn z = phi) ↔
            (∃ x : V.V.Carrier, shap.toLin.fn x = phi))) ∧
        (∀ W : Sl2Mod,
          ∃ (toHW : BMinusProj W n → BPlusHWVec (tauDual W) n)
            (ofHW : BPlusHWVec (tauDual W) n → BMinusProj W n),
            (∀ p, ofHW (toHW p) = p) ∧ (∀ w, toHW (ofHW w) = w)) ∧
        -- Part 4: Sharp wrong-Borel obstruction for `B^+` when `n >= 1`
        (1 ≤ n → ∀ F : SL2 → Rat, IsBorelWeilSectionPlus n F → ∀ g : SL2, F g = 0) := by
  sorry

end OMA.S_mo_430721
