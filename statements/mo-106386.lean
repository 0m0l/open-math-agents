import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-106386: Can the Bockstein spectral sequence be used to compute cohomology rings?

For a finite group `G` and a prime `p`, the mod-`p` Bockstein spectral sequence
`E₁ⁿ = Hⁿ(G, 𝔽_p) ⇒ 0` (`n > 0`) recovers the additive structure of `H*(G, ℤ)` (Weibel Cor. 5.9.12:
each `ℤ/pʳ`-summand in degree `n` corresponds to a nonzero class in `d_r(E_r^{n-1}) ⊆ E_rⁿ`).
Does knowing the mod-`p` cohomology rings `H*(G, 𝔽_p)` and all Bockstein differentials `d_r`
determine the integral cohomology ring `H*(G, ℤ)`?

The answer is **NO** in general (due to multiplicative extension problems at `r ≥ 2`), while the
answer is **YES** when the torsion has exponent `p` (`E₂^{>0} = 0`):
1. **Multiplicative extension obstruction (negative answer for every `p ≥ 2`)**: We construct two
   graded-commutative rings `A₀(p)` and `A₁(p)` with identical graded abelian groups (`ℤ` in degree
   0, `ℤ/p²ℤ` in degrees 2 and 4, `0` elsewhere), where `u² = 0` in `A₀(p)` and `u² = p · v ≠ 0`
   in `A₁(p)`. Both have exact exponent `p²` (not `p`), share the exact same mod-`p` cohomology
   ring `E₁` and Bockstein spectral sequence `(E_r, d_r)` for all `r ≥ 1` (`d₁ = 0`, `d₂` exact in
   all positive degrees, so `E₃^{>0} = 0`), with both `ρ₀ : A₀ → E₁` and `ρ₁ : A₁ → E₁` equal to
   the canonical mod-`p` reduction, yet **no graded ring isomorphism** exists between `A₀(p)` and
   `A₁(p)`.
2. **Sharp positive boundary (exponent-`p` rigidity)**: For any `p ≥ 2` and any `c : Fin p`, there
   is a concrete exponent-`p` graded-commutative ring `B` with `u² = c · v`, where `c ≠ 0` is
   faithfully detected by `u² ≠ 0` without vanishing mod `p`.
3. **Concrete contrast at `p = 2`**: Instantiating `A₁(2)` (`u² = 2v ≠ 0` vanishing mod 2) alongside
   the exponent-2 ring `B_exp(2)` (`u² = v ≠ 0` surviving mod 2).
-/

namespace OMA.S_mo_106386

/-! ## Graded-commutative rings, homomorphisms, and isomorphisms -/

def iterAdd {α : Type} (zero : α) (add : α → α → α) : Nat → α → α
  | 0, _ => zero
  | k + 1, x => add (iterAdd zero add k x) x

structure GradedCommRing where
  Comp : Nat → Type
  zero : ∀ n, Comp n
  add : ∀ {n}, Comp n → Comp n → Comp n
  neg : ∀ {n}, Comp n → Comp n
  one : Comp 0
  mul : ∀ {m n}, Comp m → Comp n → Comp (m + n)
  add_assoc : ∀ {n} (x y z : Comp n), add (add x y) z = add x (add y z)
  add_comm : ∀ {n} (x y : Comp n), add x y = add y x
  zero_add : ∀ {n} (x : Comp n), add (zero n) x = x
  add_left_neg : ∀ {n} (x : Comp n), add (neg x) x = zero n
  left_distrib : ∀ {m n} (x : Comp m) (y z : Comp n),
    mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ {m n} (x y : Comp m) (z : Comp n),
    mul (add x y) z = add (mul x z) (mul y z)
  one_mul : ∀ {n} (x : Comp n),
    cast (congrArg Comp (Nat.zero_add n)) (mul one x) = x
  mul_one : ∀ {n} (x : Comp n),
    cast (congrArg Comp (Nat.add_zero n)) (mul x one) = x
  mul_assoc : ∀ {k m n} (x : Comp k) (y : Comp m) (z : Comp n),
    cast (congrArg Comp (Nat.add_assoc k m n)) (mul (mul x y) z) = mul x (mul y z)
  mul_comm : ∀ {m n} (x : Comp m) (y : Comp n),
    cast (congrArg Comp (Nat.add_comm m n)) (mul x y) =
      if (m * n) % 2 = 0 then mul y x else neg (mul y x)

structure GradedRingHom (A B : GradedCommRing) where
  toFun : ∀ n, A.Comp n → B.Comp n
  map_zero : ∀ n, toFun n (A.zero n) = B.zero n
  map_add : ∀ {n} (x y : A.Comp n), toFun n (A.add x y) = B.add (toFun n x) (toFun n y)
  map_one : toFun 0 A.one = B.one
  map_mul : ∀ {m n} (x : A.Comp m) (y : A.Comp n),
    toFun (m + n) (A.mul x y) = B.mul (toFun m x) (toFun n y)

structure GradedRingIso (A B : GradedCommRing) where
  toEquiv : ∀ n, A.Comp n ≃ B.Comp n
  map_zero : ∀ n, toEquiv n (A.zero n) = B.zero n
  map_add : ∀ {n} (x y : A.Comp n), toEquiv n (A.add x y) = B.add (toEquiv n x) (toEquiv n y)
  map_one : toEquiv 0 A.one = B.one
  map_mul : ∀ {m n} (x : A.Comp m) (y : A.Comp n),
    toEquiv (m + n) (A.mul x y) = B.mul (toEquiv m x) (toEquiv n y)

def HasPosExponent (p : Nat) (A : GradedCommRing) : Prop :=
  ∀ n : Nat, 0 < n → ∀ x : A.Comp n, iterAdd (A.zero n) A.add p x = A.zero n

/-! ## Differential graded-commutative algebras and Bockstein spectral sequences -/

structure BocksteinPage where
  ring : GradedCommRing
  diff : ∀ n, ring.Comp n → ring.Comp (n + 1)
  diff_zero : ∀ n, diff n (ring.zero n) = ring.zero (n + 1)
  diff_add : ∀ {n} (x y : ring.Comp n),
    diff n (ring.add x y) = ring.add (diff n x) (diff n y)
  diff_sq : ∀ {n} (x : ring.Comp n), diff (n + 1) (diff n x) = ring.zero (n + 1 + 1)
  leibniz : ∀ {m n} (x : ring.Comp m) (y : ring.Comp n),
    diff (m + n) (ring.mul x y) =
      ring.add
        (cast (congrArg ring.Comp (Nat.succ_add m n)) (ring.mul (diff m x) y))
        (if m % 2 = 0 then ring.mul x (diff n y) else ring.neg (ring.mul x (diff n y)))

def IsExactPos (P : BocksteinPage) : Prop :=
  ∀ n : Nat, ∀ x : P.ring.Comp (n + 1),
    P.diff (n + 1) x = P.ring.zero (n + 2) → ∃ y : P.ring.Comp n, P.diff n y = x

/-! ## Modular arithmetic on `Fin m` and `Int` -/

def fZero (m : Nat) (hm : 0 < m) : Fin m := ⟨0, hm⟩

def fOne (m : Nat) (hm : 2 ≤ m) : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩

def fAdd {m : Nat} (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def fNeg {m : Nat} (a : Fin m) : Fin m :=
  ⟨(m - a.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def fMul {m : Nat} (a b : Fin m) : Fin m :=
  ⟨(a.val * b.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def fScale {m : Nat} (hm : 0 < m) (k : Int) (a : Fin m) : Fin m :=
  let r : Nat := (k % (m : Int)).toNat
  ⟨(r * a.val) % m, Nat.mod_lt _ hm⟩

/-! ## Concrete rings `A₀(p)` and `A₁(p)` with `ℤ/p²ℤ` in degrees 2 and 4 -/

def EvenComp (m : Nat) : Nat → Type
  | 0 => Int
  | 2 => Fin m
  | 4 => Fin m
  | _ => PUnit

def evenZero (m : Nat) (hm : 0 < m) : ∀ n, EvenComp m n
  | 0 => (0 : Int)
  | 2 => fZero m hm
  | 4 => fZero m hm
  | 1 => PUnit.unit
  | 3 => PUnit.unit
  | _ + 5 => PUnit.unit

def evenAdd (m : Nat) : ∀ {n}, EvenComp m n → EvenComp m n → EvenComp m n
  | 0, x, y => Int.add x y
  | 2, x, y => fAdd x y
  | 4, x, y => fAdd x y
  | 1, _, _ => PUnit.unit
  | 3, _, _ => PUnit.unit
  | _ + 5, _, _ => PUnit.unit

def evenNeg (m : Nat) : ∀ {n}, EvenComp m n → EvenComp m n
  | 0, x => Int.neg x
  | 2, x => fNeg x
  | 4, x => fNeg x
  | 1, _ => PUnit.unit
  | 3, _ => PUnit.unit
  | _ + 5, _ => PUnit.unit

/-- Multiplication on `EvenComp m` parameterized by `c : Fin m` (`u² = c · v`). -/
def evenMul (m : Nat) (hm : 0 < m) (c : Fin m) :
    ∀ {k l}, EvenComp m k → EvenComp m l → EvenComp m (k + l)
  | 0, 0, x, y => Int.mul x y
  | 0, 2, x, y => fScale hm (x : Int) y
  | 0, 4, x, y => fScale hm (x : Int) y
  | 2, 0, x, y => fScale hm (y : Int) x
  | 4, 0, x, y => fScale hm (y : Int) x
  | 2, 2, x, y => fMul c (fMul x y)
  | k, l, _, _ => evenZero m hm (k + l)

/-- Predicate asserting that `A` is the concrete graded-commutative ring on `EvenComp m` with `u² = c·v`. -/
def IsEvenRingModel (m : Nat) (hm : 0 < m) (c : Fin m) (A : GradedCommRing) : Prop :=
  ∃ e : ∀ n, A.Comp n ≃ EvenComp m n,
    e 0 A.one = (1 : Int) ∧
    (∀ n, e n (A.zero n) = evenZero m hm n) ∧
    (∀ n (x y : A.Comp n), e n (A.add x y) = evenAdd m (e n x) (e n y)) ∧
    (∀ k l (x : A.Comp k) (y : A.Comp l),
      e (k + l) (A.mul x y) = evenMul m hm c (e k x) (e l y))

/-! ## Concrete mod-`p` Bockstein spectral sequence `(E_r^*(p), d_r)` for `ℤ/p²ℤ` in degrees 2 and 4 -/

/-- Components of the mod-`p` cohomology `E₁ⁿ = (Aⁿ/pAⁿ) ⊕ A^{n+1}[p]`: `𝔽_p` in degrees 0..4, `0` above. -/
def BssComp (p : Nat) : Nat → Type
  | 0 => Fin p
  | 1 => Fin p
  | 2 => Fin p
  | 3 => Fin p
  | 4 => Fin p
  | _ + 5 => PUnit

def bssZero (p : Nat) (hp : 0 < p) : ∀ n, BssComp p n
  | 0 => fZero p hp
  | 1 => fZero p hp
  | 2 => fZero p hp
  | 3 => fZero p hp
  | 4 => fZero p hp
  | _ + 5 => PUnit.unit

def bssAdd (p : Nat) : ∀ {n}, BssComp p n → BssComp p n → BssComp p n
  | 0, x, y => fAdd x y
  | 1, x, y => fAdd x y
  | 2, x, y => fAdd x y
  | 3, x, y => fAdd x y
  | 4, x, y => fAdd x y
  | _ + 5, _, _ => PUnit.unit

/-- Mod-`p` cohomology multiplication: `1` in degree 0 acts as identity, all positive-degree products vanish. -/
def bssMul (p : Nat) (hp : 0 < p) :
    ∀ {m n}, BssComp p m → BssComp p n → BssComp p (m + n)
  | 0, 0, x, y => fMul x y
  | 0, 1, x, y => fMul x y
  | 0, 2, x, y => fMul x y
  | 0, 3, x, y => fMul x y
  | 0, 4, x, y => fMul x y
  | 1, 0, x, y => fMul x y
  | 2, 0, x, y => fMul x y
  | 3, 0, x, y => fMul x y
  | 4, 0, x, y => fMul x y
  | m, n, _, _ => bssZero p hp (m + n)

/-- Page-2 Bockstein differential `d₂`: `d₂(ũ) = ū` (`1 → 2`), `d₂(ṽ) = v̄` (`3 → 4`), zero elsewhere. -/
def bssDiff2 (p : Nat) (hp : 0 < p) : ∀ n, BssComp p n → BssComp p (n + 1)
  | 0, _ => fZero p hp
  | 1, x => x
  | 2, _ => fZero p hp
  | 3, x => x
  | 4, _ => PUnit.unit
  | _ + 5, _ => PUnit.unit

/-- Canonical mod-`p` reduction map `EvenComp (p*p) n → BssComp p n`. -/
def modPReduction (p : Nat) (hp : 0 < p) : ∀ n, EvenComp (p * p) n → BssComp p n
  | 0, k =>
      let kz : Int := k
      ⟨(kz % (p : Int)).toNat, by
        have hge : (0 : Int) ≤ kz % (p : Int) := Int.emod_nonneg kz (by omega)
        have hlt : kz % (p : Int) < (p : Int) := Int.emod_lt_of_pos kz (by omega)
        omega⟩
  | 2, x => ⟨x.val % p, Nat.mod_lt _ hp⟩
  | 4, x => ⟨x.val % p, Nat.mod_lt _ hp⟩
  | 1, _ => fZero p hp
  | 3, _ => fZero p hp
  | _ + 5, _ => PUnit.unit

/-- Predicate asserting that `P` is the concrete Bockstein DGA page on `BssComp p` with differential `d`. -/
def IsBssPageModel (p : Nat) (hp : 0 < p) (d : ∀ n, BssComp p n → BssComp p (n + 1))
    (P : BocksteinPage) : Prop :=
  ∃ e : ∀ n, P.ring.Comp n ≃ BssComp p n,
    (∀ n, e n (P.ring.zero n) = bssZero p hp n) ∧
    (∀ n (x y : P.ring.Comp n), e n (P.ring.add x y) = bssAdd p (e n x) (e n y)) ∧
    (∀ m n (x : P.ring.Comp m) (y : P.ring.Comp n),
      e (m + n) (P.ring.mul x y) = bssMul p hp (e m x) (e n y)) ∧
    (∀ n (x : P.ring.Comp n), e (n + 1) (P.diff n x) = d n (e n x))

/-! ## Main Theorem -/

/--
Complete resolution of `mo-106386` (*Can the Bockstein spectral sequence be used to compute
cohomology rings?*):
1. **Negative answer in general (multiplicative extension obstruction for every `p ≥ 2`)**:
   There exist two graded-commutative rings `A₀` and `A₁` (modeling `ℤ` in degree 0 and `ℤ/p²ℤ`
   in degrees 2 and 4, with `u² = 0` in `A₀` and `u² = p · v ≠ 0` in `A₁`) and a Bockstein
   spectral sequence `E₁, E₂` (`d₁ = 0`, `E₂.ring = E₁.ring`, `d₂` exact in all positive degrees,
   so `E₃^{>0} = 0`) such that both `ρ₀ : A₀ → E₁` and `ρ₁ : A₁ → E₁` equal the canonical mod-`p`
   reduction (giving identical mod-`p` cohomology rings and identical Bockstein spectral sequences
   at all pages `r ≥ 1`), yet **no graded ring isomorphism** exists between `A₀` and `A₁`.
2. **Sharp positive boundary (exponent-`p` rigidity)**:
   For any `p ≥ 2` and `c : Fin p`, there exists an exponent-`p` graded-commutative ring `B` on
   `EvenComp p` with `u² = c · v`, where `c ≠ 0` is faithfully reflected by `u² ≠ 0`.
3. **Concrete `p = 2` contrast**:
   Comparing `A₁(2)` (`ℤ/4ℤ`, `u² = 2v ≠ 0` vanishing mod 2) with `B_exp(2)` (`ℤ/2ℤ`, `u² = v ≠ 0`).
-/
theorem main :
    -- Part 1: Multiplicative extension counterexample for EVERY p ≥ 2
    (∀ (p : Nat) (hp : 2 ≤ p),
      let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
      let hpp : 0 < p * p := Nat.mul_pos hp0 hp0
      let hplt : p < p * p := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp0)
        (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right p hp)
      ∃ (A₀ A₁ : GradedCommRing) (E₁ E₂ : BocksteinPage)
        (ρ₀ : GradedRingHom A₀ E₁.ring) (ρ₁ : GradedRingHom A₁ E₁.ring)
        (e₀ : ∀ n, A₀.Comp n ≃ EvenComp (p * p) n)
        (e₁ : ∀ n, A₁.Comp n ≃ EvenComp (p * p) n)
        (eE : ∀ n, E₁.ring.Comp n ≃ BssComp p n),
        e₀ 0 A₀.one = (1 : Int) ∧
        (∀ n, e₀ n (A₀.zero n) = evenZero (p * p) hpp n) ∧
        (∀ n (x y : A₀.Comp n), e₀ n (A₀.add x y) = evenAdd (p * p) (e₀ n x) (e₀ n y)) ∧
        (∀ k l (x : A₀.Comp k) (y : A₀.Comp l),
          e₀ (k + l) (A₀.mul x y) = evenMul (p * p) hpp (fZero (p * p) hpp) (e₀ k x) (e₀ l y)) ∧
        e₁ 0 A₁.one = (1 : Int) ∧
        (∀ n, e₁ n (A₁.zero n) = evenZero (p * p) hpp n) ∧
        (∀ n (x y : A₁.Comp n), e₁ n (A₁.add x y) = evenAdd (p * p) (e₁ n x) (e₁ n y)) ∧
        (∀ k l (x : A₁.Comp k) (y : A₁.Comp l),
          e₁ (k + l) (A₁.mul x y) = evenMul (p * p) hpp ⟨p, hplt⟩ (e₁ k x) (e₁ l y)) ∧
        HasPosExponent (p * p) A₀ ∧ ¬ HasPosExponent p A₀ ∧
        HasPosExponent (p * p) A₁ ∧ ¬ HasPosExponent p A₁ ∧
        E₂.ring = E₁.ring ∧
        (∀ n, eE n (E₁.ring.zero n) = bssZero p hp0 n) ∧
        (∀ n (x y : E₁.ring.Comp n), eE n (E₁.ring.add x y) = bssAdd p (eE n x) (eE n y)) ∧
        (∀ m n (x : E₁.ring.Comp m) (y : E₁.ring.Comp n),
          eE (m + n) (E₁.ring.mul x y) = bssMul p hp0 (eE m x) (eE n y)) ∧
        (∀ n (x : E₁.ring.Comp n), eE (n + 1) (E₁.diff n x) = bssZero p hp0 (n + 1)) ∧
        IsBssPageModel p hp0 (bssDiff2 p hp0) E₂ ∧
        IsExactPos E₂ ∧
        (∀ n (x : A₀.Comp n), eE n (ρ₀.toFun n x) = modPReduction p hp0 n (e₀ n x)) ∧
        (∀ n (y : A₁.Comp n), eE n (ρ₁.toFun n y) = modPReduction p hp0 n (e₁ n y)) ∧
        (∀ n (z : EvenComp (p * p) n), ρ₀.toFun n ((e₀ n).symm z) = ρ₁.toFun n ((e₁ n).symm z)) ∧
        (∀ x : A₀.Comp 2, A₀.mul x x = A₀.zero 4) ∧
        (∃ u : A₁.Comp 2, A₁.mul u u ≠ A₁.zero 4 ∧ ρ₁.toFun 4 (A₁.mul u u) = E₁.ring.zero 4) ∧
        (GradedRingIso A₀ A₁ → False)) ∧
    -- Part 2: Sharp positive boundary — exponent-p rings have faithful positive-degree squaring
    (∀ (p : Nat) (hp : 2 ≤ p) (c : Fin p),
      let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
      ∃ (B : GradedCommRing),
        IsEvenRingModel p hp0 c B ∧
        HasPosExponent p B ∧
        (c ≠ fZero p hp0 → ∃ u : B.Comp 2, B.mul u u ≠ B.zero 4) ∧
        (c = fZero p hp0 → ∀ u : B.Comp 2, B.mul u u = B.zero 4)) ∧
    -- Part 3: Concrete p = 2 contrast between A₁(2) (u² = 2v ≠ 0, vanishes mod 2) and B_exp(2) (u² = v ≠ 0)
    (∃ (A₁ Bexp : GradedCommRing) (E₁ : BocksteinPage) (ρ₁ : GradedRingHom A₁ E₁.ring),
      IsEvenRingModel 4 (by decide) ⟨2, by decide⟩ A₁ ∧
      IsEvenRingModel 2 (by decide) ⟨1, by decide⟩ Bexp ∧
      HasPosExponent 2 Bexp ∧
      ¬ HasPosExponent 2 A₁ ∧
      (∃ u : A₁.Comp 2, A₁.mul u u ≠ A₁.zero 4 ∧ ρ₁.toFun 4 (A₁.mul u u) = E₁.ring.zero 4) ∧
      (∃ u : Bexp.Comp 2, Bexp.mul u u ≠ Bexp.zero 4)) := by
  sorry

end OMA.S_mo_106386
