import Mathlib.Init

/-!
# On q-Demazure Operators (mo-109225)

First-principles formalization of the classical Demazure operator `D_i` and the
Demazure-Lusztig `q`-Demazure operator `T_i^(q) = (1 - q) D_i + q s_i` on the
group ring `R[Lambda_n]` of the type `A_{n-1}` weight lattice `Lambda_n = Fin n -> Int`
over an arbitrary commutative ring `R`.

We establish:
1. Exact numerator identities:
   `(1 - e^(-alpha_i)) * D_i(f) = f - e^(-alpha_i) * s_i(f)` and
   `(1 - e^(-alpha_i)) * T_i^(q)(f) = (1 - q) * f + (q - e^(-alpha_i)) * s_i(f)`.
2. Specializations `T_i^(0) = D_i` and `T_i^(1) = s_i`.
3. Classical Demazure laws: `s_i`-invariance of the image, idempotence `D_i^2 = D_i`,
   reflection identity `D_i(s_i(f)) = f + s_i(f) - D_i(f)`, and preservation of
   `s_i`-invariant elements.
4. Iwahori-Hecke quadratic relation: `(T_i^(q))^2 = (1 - q) * T_i^(q) + q * id`.
5. Far commutativity (`i + 2 <= j`) for both `D_i` and `T_i^(q)`.
6. Type-A braid relation (`j = i + 1`) for both `D_i` and `T_i^(q)`.
7. `S_3`-invariance of the longest-word Demazure operator `D_i D_{i+1} D_i`.
-/

namespace OMA.S_mo_109225

/-- A commutative ring with unit, defined from first principles. -/
structure CRing where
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

/-- Weight lattice `Lambda_n = Fin n -> Int` for type `A_{n-1}`. -/
abbrev Weight (n : Nat) : Type := Fin n → Int

/-- Zero weight in `Lambda_n`. -/
def weightZero (n : Nat) : Weight n := fun _ => 0

/-- Pointwise addition of weights. -/
def weightAdd {n : Nat} (u v : Weight n) : Weight n := fun k => u k + v k

/-- Pointwise negation of a weight. -/
def weightNeg {n : Nat} (u : Weight n) : Weight n := fun k => -u k

/-- Simple root `alpha_i = e_i - e_{i+1}` for `i + 1 < n`. -/
def simpleRoot {n : Nat} (i : Nat) (_hi : i + 1 < n) : Weight n :=
  fun k => if k.val = i then 1 else if k.val = i + 1 then -1 else 0

/-- Simple reflection `s_i` swapping coordinates `i` and `i + 1`. -/
def simpleRefl {n : Nat} (i : Nat) (hi : i + 1 < n) (w : Weight n) : Weight n :=
  fun k =>
    if k.val = i then w ⟨i + 1, hi⟩
    else if k.val = i + 1 then w ⟨i, Nat.lt_of_succ_lt hi⟩
    else w k

/-- Decidable boolean equality on `Weight n`. -/
def weightEq {n : Nat} (u v : Weight n) : Bool :=
  let rec go (k : Nat) (hk : k ≤ n) : Bool :=
    match k with
    | 0 => true
    | m + 1 => decide (u ⟨m, hk⟩ = v ⟨m, hk⟩) && go m (Nat.le_of_succ_le hk)
  go n (Nat.le_refl n)

/-- Formal finite `R`-linear combinations of basis exponentials `e^lambda` in `R[Lambda_n]`. -/
abbrev GroupRing (n : Nat) (R : CRing) : Type := List (Weight n × R.Carrier)

/-- Coefficient of `e^mu` in an element of `R[Lambda_n]`. -/
def coeff {n : Nat} {R : CRing} (f : GroupRing n R) (mu : Weight n) : R.Carrier :=
  match f with
  | [] => R.zero
  | (w, c) :: rest =>
    if weightEq w mu then R.add c (coeff rest mu) else coeff rest mu

/-- Extensional equality in `R[Lambda_n]` via equality of all weight coefficients. -/
def EqGR {n : Nat} {R : CRing} (f g : GroupRing n R) : Prop :=
  ∀ mu : Weight n, coeff f mu = coeff g mu

/-- Monomial `c * e^w`. -/
def monomial {n : Nat} {R : CRing} (w : Weight n) (c : R.Carrier) : GroupRing n R :=
  [(w, c)]

/-- Basis exponential `e^w = 1 * e^w`. -/
def basisExp {n : Nat} {R : CRing} (w : Weight n) : GroupRing n R :=
  monomial w R.one

/-- Addition in `R[Lambda_n]`. -/
def addGR {n : Nat} {R : CRing} (f g : GroupRing n R) : GroupRing n R :=
  f ++ g

/-- Scalar multiplication by `c : R` in `R[Lambda_n]`. -/
def smulGR {n : Nat} {R : CRing} (c : R.Carrier) (f : GroupRing n R) : GroupRing n R :=
  f.map (fun p => (p.1, R.mul c p.2))

/-- Negation in `R[Lambda_n]`. -/
def negGR {n : Nat} {R : CRing} (f : GroupRing n R) : GroupRing n R :=
  f.map (fun p => (p.1, R.neg p.2))

/-- Multiplication in `R[Lambda_n]` induced by `e^u * e^v = e^(u + v)`. -/
def mulGR {n : Nat} {R : CRing} (f g : GroupRing n R) : GroupRing n R :=
  f.flatMap (fun p => g.map (fun q => (weightAdd p.1 q.1, R.mul p.2 q.2)))

/-- Action of the simple reflection `s_i` on `R[Lambda_n]`. -/
def reflGR {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) : GroupRing n R :=
  f.map (fun p => (simpleRefl i hi p.1, p.2))

/-- Geometric progression `sum_{j = 0}^{len - 1} c * e^(start + j * step)`. -/
def geomSum {n : Nat} {R : CRing} (start step : Weight n) (c : R.Carrier) :
    Nat → GroupRing n R
  | 0 => []
  | m + 1 => (start, c) :: geomSum (weightAdd start step) step c m

/-- Classical Demazure operator `D_i` on a single basis exponential `e^lam`:
    `(e^lam - e^(s_i(lam) - alpha_i)) / (1 - e^(-alpha_i))`. -/
def demazureBasis {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (lam : Weight n) : GroupRing n R :=
  let a := simpleRoot i hi
  let k : Int := lam ⟨i, Nat.lt_of_succ_lt hi⟩ - lam ⟨i + 1, hi⟩
  if 0 ≤ k then
    geomSum lam (weightNeg a) R.one (Int.toNat k + 1)
  else if k = -1 then
    []
  else
    geomSum (weightAdd lam a) a (R.neg R.one) (Int.toNat (-k - 1))

/-- Classical Demazure operator `D_i : R[Lambda_n] -> R[Lambda_n]`. -/
def demazure {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) : GroupRing n R :=
  f.flatMap (fun p => smulGR p.2 (demazureBasis i hi p.1))

/-- Demazure-Lusztig `q`-Demazure operator `T_i^(q) = (1 - q) D_i + q s_i`. -/
def qDemazure {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat) (hi : i + 1 < n)
    (f : GroupRing n R) : GroupRing n R :=
  addGR
    (smulGR (R.add R.one (R.neg q)) (demazure i hi f))
    (smulGR q (reflGR i hi f))

/-- The denominator element `1 - e^(-alpha_i)` in `R[Lambda_n]`. -/
def oneMinusExpNegAlpha {n : Nat} {R : CRing} (i : Nat) (hi : i + 1 < n) : GroupRing n R :=
  addGR (basisExp (weightZero n)) (negGR (basisExp (weightNeg (simpleRoot i hi))))

/-- The element `q - e^(-alpha_i)` in `R[Lambda_n]`. -/
def qMinusExpNegAlpha {n : Nat} {R : CRing} (q : R.Carrier) (i : Nat) (hi : i + 1 < n) :
    GroupRing n R :=
  addGR (monomial (weightZero n) q) (negGR (basisExp (weightNeg (simpleRoot i hi))))

theorem main :
    ∀ (R : CRing) (q : R.Carrier) (n : Nat),
    (∀ (i : Nat) (hi : i + 1 < n) (f : GroupRing n R),
      EqGR (mulGR (oneMinusExpNegAlpha i hi) (demazure i hi f))
           (addGR f (negGR (mulGR (basisExp (weightNeg (simpleRoot i hi))) (reflGR i hi f))))) ∧
    (∀ (i : Nat) (hi : i + 1 < n) (f : GroupRing n R),
      EqGR (mulGR (oneMinusExpNegAlpha i hi) (qDemazure q i hi f))
           (addGR (smulGR (R.add R.one (R.neg q)) f)
                  (mulGR (qMinusExpNegAlpha q i hi) (reflGR i hi f)))) ∧
    (∀ (i : Nat) (hi : i + 1 < n) (f : GroupRing n R),
      EqGR (qDemazure R.zero i hi f) (demazure i hi f) ∧
      EqGR (qDemazure R.one i hi f) (reflGR i hi f)) ∧
    (∀ (i : Nat) (hi : i + 1 < n) (f : GroupRing n R),
      EqGR (reflGR i hi (demazure i hi f)) (demazure i hi f) ∧
      EqGR (demazure i hi (demazure i hi f)) (demazure i hi f) ∧
      EqGR (demazure i hi (reflGR i hi f))
           (addGR (addGR f (reflGR i hi f)) (negGR (demazure i hi f))) ∧
      (EqGR (reflGR i hi f) f →
        EqGR (demazure i hi f) f ∧ EqGR (qDemazure q i hi f) f)) ∧
    (∀ (i : Nat) (hi : i + 1 < n) (f : GroupRing n R),
      EqGR (qDemazure q i hi (qDemazure q i hi f))
           (addGR (smulGR (R.add R.one (R.neg q)) (qDemazure q i hi f))
                  (smulGR q f))) ∧
    (∀ (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n) (_hfar : i + 2 ≤ j) (f : GroupRing n R),
      EqGR (demazure i hi (demazure j hj f)) (demazure j hj (demazure i hi f)) ∧
      EqGR (qDemazure q i hi (qDemazure q j hj f)) (qDemazure q j hj (qDemazure q i hi f))) ∧
    (∀ (i : Nat) (hi1 : i + 2 < n) (f : GroupRing n R),
      let hi : i + 1 < n := Nat.lt_of_succ_lt hi1
      EqGR (demazure i hi (demazure (i + 1) hi1 (demazure i hi f)))
           (demazure (i + 1) hi1 (demazure i hi (demazure (i + 1) hi1 f))) ∧
      EqGR (qDemazure q i hi (qDemazure q (i + 1) hi1 (qDemazure q i hi f)))
           (qDemazure q (i + 1) hi1 (qDemazure q i hi (qDemazure q (i + 1) hi1 f))) ∧
      EqGR (reflGR i hi (demazure i hi (demazure (i + 1) hi1 (demazure i hi f))))
           (demazure i hi (demazure (i + 1) hi1 (demazure i hi f))) ∧
      EqGR (reflGR (i + 1) hi1 (demazure i hi (demazure (i + 1) hi1 (demazure i hi f))))
           (demazure i hi (demazure (i + 1) hi1 (demazure i hi f)))) := by
  sorry

end OMA.S_mo_109225
