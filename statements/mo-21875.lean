import Mathlib.Logic.Equiv.Defs

/-!
# Multiplication of Extreme Weight Vectors in Tensor Products of Representations (mo-21875)

Let `g` be a semisimple Lie algebra with Cartan subalgebra `h`, Weyl group `W`, weight lattice `P`,
and strictly pointed positive root cone `Q^+` (`Q^+ ∩ (-Q^+) = {0}`). For dominant weights
`lambda, nu` and any Weyl group element `w ∈ W`, let `e_{w lambda} ∈ V(lambda)` and
`e_{w nu} ∈ V(nu)` be extreme weight vectors (non-zero vectors of weight `w lambda`, `w nu`
annihilated by the `w`-rotated positive nilradical `w(n^+)`).

We formalize both claims of `mo-21875` (Joseph 1993; Lunts-Rosenberg 1999):
1. **Claim 1 (Tensor Product Extreme Vector)**: Under the Lie algebra tensor product action
   `x · (u ⊗ v) = (x · u) ⊗ v + u ⊗ (x · v)`, the tensor `e_{w lambda} ⊗ e_{w nu}` is an
   extreme weight vector of weight `w(lambda + nu)` (annihilated by `w(n^+)` and of `h`-weight
   `w(lambda + nu)`).
2. **Claim 2 (Exact Weight-Space Multiplicity 1 & Invertible Scalar Proportionality)**:
   Because every weight of `V(lambda)` lies in `w lambda - w(Q^+)` and every weight of `V(nu)`
   lies in `w nu - w(Q^+)`, strict pointedness of `Q^+` forces
   `mu + eta = w(lambda + nu) ↔ mu = w lambda ∧ eta = w nu`. Consequently:
   - the formal character product `chi_lambda * chi_nu` has exact coefficient `1` at `w(lambda + nu)`
     and vanishes strictly above `w(lambda + nu)` (the Weyl character formula mechanism);
   - the extreme weight space `(V(lambda) ⊗ V(nu))_{w(lambda + nu)}` is 1-dimensional, spanned by
     `e_{w lambda} ⊗ e_{w nu}`;
   - for any non-zero weight-preserving embedding `iota : V(lambda + nu) → V(lambda) ⊗ V(nu)` of
     the Cartan component, there exists a unique invertible scalar `c ∈ k^×` such that
     `e_{w lambda} ⊗ e_{w nu} = c · iota(e_{w(lambda + nu)})`.
3. **Concrete `sl_2` Positive & Negative Witnesses over `F_5`**:
   On `V(1) ⊗ V(1) ≅ V(2) ⊕ V(0)` for `sl_2(F_5)`, both `w = id` (`e_+ ⊗ e_+`) and `w = s`
   (`e_- ⊗ e_-`) realize the 1-dimensional extreme weight spaces and Cartan embedding, while
   (i) mixing distinct Weyl elements (`e_+ ⊗ e_-`) fails to be an extreme vector (not annihilated
   by `E` or `F`), and (ii) the non-extreme weight `0` space has dimension 2 (not 1).
-/

namespace OMA.S_mo_21875

/-- A minimal self-contained field interface (completely constructive). -/
structure KField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A `k`-vector space over `k : KField`. -/
structure KVec (k : KField) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul k.one a = a
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)

/-- An abstract weight lattice `P` with a strictly pointed positive root cone `Q^+`
and an additive Weyl group action `W` on `P`. -/
structure WeightLatticeData where
  P : Type
  zero : P
  add : P → P → P
  neg : P → P
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  InPosCone : P → Prop
  pos_zero : InPosCone zero
  pos_add : ∀ a b, InPosCone a → InPosCone b → InPosCone (add a b)
  pos_pointed : ∀ a b, InPosCone a → InPosCone b → add a b = zero → a = zero ∧ b = zero
  W : Type
  wAct : W → P → P
  wInv : W → W
  wAct_add : ∀ w a b, wAct w (add a b) = add (wAct w a) (wAct w b)
  wAct_neg : ∀ w a, wAct w (neg a) = neg (wAct w a)
  wAct_zero : ∀ w, wAct w zero = zero
  wAct_inv_left : ∀ w a, wAct (wInv w) (wAct w a) = a
  wAct_inv_right : ∀ w a, wAct w (wAct (wInv w) a) = a

/-- The `w`-rotated dominance order `mu <=_w eta` iff `w^{-1}(eta - mu) ∈ Q^+`. -/
def LeW (L : WeightLatticeData) (w : L.W) (mu eta : L.P) : Prop :=
  L.InPosCone (L.wAct (L.wInv w) (L.add eta (L.neg mu)))

/-- An abstract Lie-algebra weight representation over `k` with Cartan action `hAct`
(indexed by `HIdx`) and `w`-rotated positive root vectors `nAct w` (indexed by `NIdx`). -/
structure LieWeightRep (k : KField) (L : WeightLatticeData) (HIdx NIdx : Type) where
  V : KVec k
  evalWt : L.P → HIdx → k.Carrier
  evalWt_add : ∀ mu eta h, evalWt (L.add mu eta) h = k.add (evalWt mu h) (evalWt eta h)
  hAct : HIdx → V.Carrier → V.Carrier
  nAct : L.W → NIdx → V.Carrier → V.Carrier

/-- A vector `v ∈ V` has `h`-weight `mu` and is annihilated by `w(n^+)`. -/
def IsExtremeVec {k : KField} {L : WeightLatticeData} {HIdx NIdx : Type}
    (M : LieWeightRep k L HIdx NIdx) (w : L.W) (mu : L.P) (v : M.V.Carrier) : Prop :=
  v ≠ M.V.zero ∧
  (∀ h, M.hAct h v = M.V.smul (M.evalWt mu h) v) ∧
  (∀ x, M.nAct w x v = M.V.zero)

/--
A bilinear tensor product `(T, tens)` of two Lie representations `M1, M2` satisfying the
Lie algebra Leibniz coproduct rule on both `h` and `w(n^+)`.
-/
structure LieTensorProduct {k : KField} {L : WeightLatticeData} {HIdx NIdx : Type}
    (M1 M2 : LieWeightRep k L HIdx NIdx) where
  T : LieWeightRep k L HIdx NIdx
  evalWt_eq1 : T.evalWt = M1.evalWt
  evalWt_eq2 : T.evalWt = M2.evalWt
  tens : M1.V.Carrier → M2.V.Carrier → T.V.Carrier
  tens_smul_left : ∀ r u v, tens (M1.V.smul r u) v = T.V.smul r (tens u v)
  tens_smul_right : ∀ r u v, tens u (M2.V.smul r v) = T.V.smul r (tens u v)
  tens_zero_left : ∀ v, tens M1.V.zero v = T.V.zero
  tens_zero_right : ∀ u, tens u M2.V.zero = T.V.zero
  hAct_tens : ∀ h u v,
    T.hAct h (tens u v) = T.V.add (tens (M1.hAct h u) v) (tens u (M2.hAct h v))
  nAct_tens : ∀ w x u v,
    T.nAct w x (tens u v) = T.V.add (tens (M1.nAct w x u) v) (tens u (M2.nAct w x v))
  tens_ne_zero : ∀ u v, u ≠ M1.V.zero → v ≠ M2.V.zero → tens u v ≠ T.V.zero

/--
A finite-support formal character `chi : P → Nat` bounded by `w lambda` with leading
multiplicity 1 at `w lambda`.
-/
structure ExtremeCharacter (L : WeightLatticeData) (w : L.W) (top : L.P) where
  mult : L.P → Nat
  supp_le : ∀ mu, mult mu ≠ 0 → LeW L w mu top
  top_mult : mult top = 1

/-- Convolution product of two characters given a finite list of weight pairs summing to `gamma`. -/
def charConvSum {L : WeightLatticeData} (c1 c2 : L.P → Nat) : List (L.P × L.P) → Nat
  | [] => 0
  | (mu, eta) :: rest => c1 mu * c2 eta + charConvSum c1 c2 rest

/--
1-dimensionality witness for an extreme weight space `W_top ⊆ T`: every element of `W_top`
is a scalar multiple of a fixed non-zero generator `gen`.
-/
def IsOneDimSpanned {k : KField} (V : KVec k) (InSpace : V.Carrier → Prop)
    (gen : V.Carrier) : Prop :=
  InSpace gen ∧ gen ≠ V.zero ∧ ∀ v, InSpace v → ∃ c : k.Carrier, v = V.smul c gen

/-- Concrete `sl_2` representation over `k` (linear operators `H, E, F` satisfying the
    Chevalley relations `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`). -/
structure Sl2Rep (k : KField) where
  V : KVec k
  H : V.Carrier → V.Carrier
  E : V.Carrier → V.Carrier
  F : V.Carrier → V.Carrier
  H_add : ∀ u v, H (V.add u v) = V.add (H u) (H v)
  H_smul : ∀ r v, H (V.smul r v) = V.smul r (H v)
  E_add : ∀ u v, E (V.add u v) = V.add (E u) (E v)
  E_smul : ∀ r v, E (V.smul r v) = V.smul r (E v)
  F_add : ∀ u v, F (V.add u v) = V.add (F u) (F v)
  F_smul : ∀ r v, F (V.smul r v) = V.smul r (F v)
  comm_HE : ∀ v, V.add (H (E v)) (V.neg (E (H v))) = V.smul (k.add k.one k.one) (E v)
  comm_HF : ∀ v, V.add (H (F v)) (V.neg (F (H v))) = V.smul (k.neg (k.add k.one k.one)) (F v)
  comm_EF : ∀ v, V.add (E (F v)) (V.neg (F (E v))) = H v

/-- Tensor product of two `sl_2` representations on `V1 ⊗ V2` (here on `k^2 ⊗ k^2 = k^4`). -/
def sl2IsHighest {k : KField} (M : Sl2Rep k) (wt : k.Carrier) (v : M.V.Carrier) : Prop :=
  v ≠ M.V.zero ∧ M.H v = M.V.smul wt v ∧ M.E v = M.V.zero

/-- Lowest weight (`s`-extreme) vector in an `sl_2` representation. -/
def sl2IsLowest {k : KField} (M : Sl2Rep k) (wt : k.Carrier) (v : M.V.Carrier) : Prop :=
  v ≠ M.V.zero ∧ M.H v = M.V.smul wt v ∧ M.F v = M.V.zero

/--
Main Theorem (`mo-21875`):
1. **Claim 1 (Extreme Weight Vector of Tensor Product)**: For any Lie algebra tensor product
   `TP` of `M1` and `M2`, any Weyl element `w ∈ W`, and any extreme vectors `e1` of weight
   `w lambda` and `e2` of weight `w nu`, the tensor `e1 ⊗ e2` is an extreme vector of weight
   `w(lambda + nu)`.
2. **Dominance-Cone Extremality & Character Convolution Multiplicity 1**:
   - If `mu <=_w w lambda` and `eta <=_w w nu` with `mu + eta = w(lambda + nu)`, then
     necessarily `mu = w lambda` and `eta = w nu`.
   - For any two extreme characters `chi1` (top `w lambda`) and `chi2` (top `w nu`) and any
     duplicate-free list `pairs` of pairs `(mu, eta)` summing to `w(lambda + nu)` that contains
     `(w lambda, w nu)`, the convolution multiplicity `charConvSum chi1.mult chi2.mult pairs = 1`.
3. **Claim 2 (Invertible Scalar Proportionality `e_{w lambda} ⊗ e_{w nu} = c · iota(e_{w(lambda+nu)})`)**:
   Whenever the extreme weight space `W_top` is 1-dimensional spanned by `e1 ⊗ e2`, for ANY
   non-zero vector `img ∈ W_top` (such as the image `iota(e_{w(lambda+nu)})` of the extreme
   vector under any Cartan component embedding `V(lambda + nu) ↪ V(lambda) ⊗ V(nu)`), there
   exists a unique invertible scalar `c ∈ k^×` (`c ≠ 0`) such that `e1 ⊗ e2 = c · img`.
4. **Concrete `sl_2(F_5)` Positive & Negative Witnesses**:
   There exist a concrete field `k` (`F_5`), `sl_2`-representations `V1` (the standard 2-dim
   module `V(1)`), `V2` (`V(2)`), and `T` (`V(1) ⊗ V(1)`), extreme vectors `e_+` (weight `+1`)
   and `e_-` (weight `-1`) in `V(1)`, a tensor product `tens`, and a Cartan embedding
   `iota : V(2) → V(1) ⊗ V(1)` such that:
   - *(Positive)* `tens e_+ e_+` is highest-weight (`+2`), `tens e_- e_-` is lowest-weight (`-2`),
     both match `iota` on the extreme vectors of `V(2)`, and both extreme weight spaces in
     `V(1) ⊗ V(1)` are 1-dimensional;
   - *(Negative 1: mixing distinct Weyl elements fails)* `tens e_+ e_-` has weight `0`, is
     annihilated by NEITHER `E` nor `F` (`E(e_+ ⊗ e_-) ≠ 0` and `F(e_+ ⊗ e_-) ≠ 0`);
   - *(Negative 2: non-extreme weight space is NOT 1-dimensional)* the weight-`0` space of
     `V(1) ⊗ V(1)` contains two linearly independent vectors `tens e_+ e_-` and `tens e_- e_+`
     (neither is a scalar multiple of the other).
-/
theorem main :
    -- Part 1: Claim 1 (e_{w lambda} ⊗ e_{w nu} is an extreme vector of weight w(lambda + nu))
    (∀ (k : KField) (L : WeightLatticeData) (HIdx NIdx : Type)
      (M1 M2 : LieWeightRep k L HIdx NIdx) (TP : LieTensorProduct M1 M2)
      (w : L.W) (lam nu : L.P) (e1 : M1.V.Carrier) (e2 : M2.V.Carrier),
      IsExtremeVec M1 w (L.wAct w lam) e1 →
      IsExtremeVec M2 w (L.wAct w nu) e2 →
      IsExtremeVec TP.T w (L.wAct w (L.add lam nu)) (TP.tens e1 e2)) ∧
    -- Part 2: Dominance extremality & Weyl character convolution multiplicity 1
    (∀ (L : WeightLatticeData) (w : L.W) (lam nu mu eta : L.P),
      LeW L w mu (L.wAct w lam) →
      LeW L w eta (L.wAct w nu) →
      L.add mu eta = L.wAct w (L.add lam nu) →
      mu = L.wAct w lam ∧ eta = L.wAct w nu) ∧
    (∀ (L : WeightLatticeData) (w : L.W) (lam nu : L.P)
      (chi1 : ExtremeCharacter L w (L.wAct w lam))
      (chi2 : ExtremeCharacter L w (L.wAct w nu))
      (pairs : List (L.P × L.P)),
      (∀ p ∈ pairs, L.add p.1 p.2 = L.wAct w (L.add lam nu)) →
      pairs.Nodup →
      (L.wAct w lam, L.wAct w nu) ∈ pairs →
      charConvSum chi1.mult chi2.mult pairs = 1) ∧
    -- Part 3: Claim 2 (unique invertible scalar proportionality in 1-dim extreme weight space)
    (∀ (k : KField) (V : KVec k) (InSpace : V.Carrier → Prop) (gen img : V.Carrier),
      IsOneDimSpanned V InSpace gen →
      InSpace img →
      img ≠ V.zero →
      ∃ c : k.Carrier, c ≠ k.zero ∧ gen = V.smul c img ∧
        ∀ c' : k.Carrier, gen = V.smul c' img → c' = c) ∧
    -- Part 4: Concrete sl_2(F_5) positive and negative witnesses
    (∃ (k : KField) (V1 V2 T : Sl2Rep k)
      (tens : V1.V.Carrier → V1.V.Carrier → T.V.Carrier)
      (iota : V2.V.Carrier → T.V.Carrier)
      (ep em : V1.V.Carrier) (e2p e2m : V2.V.Carrier),
      (∀ u v, T.H (tens u v) = T.V.add (tens (V1.H u) v) (tens u (V1.H v))) ∧
      (∀ u v, T.E (tens u v) = T.V.add (tens (V1.E u) v) (tens u (V1.E v))) ∧
      (∀ u v, T.F (tens u v) = T.V.add (tens (V1.F u) v) (tens u (V1.F v))) ∧
      (∀ x y, iota x = iota y → x = y) ∧
      (∀ x, T.H (iota x) = iota (V2.H x)) ∧
      (∀ x, T.E (iota x) = iota (V2.E x)) ∧
      (∀ x, T.F (iota x) = iota (V2.F x)) ∧
      sl2IsHighest V1 k.one ep ∧
      sl2IsLowest V1 (k.neg k.one) em ∧
      sl2IsHighest V2 (k.add k.one k.one) e2p ∧
      sl2IsLowest V2 (k.neg (k.add k.one k.one)) e2m ∧
      sl2IsHighest T (k.add k.one k.one) (tens ep ep) ∧
      sl2IsLowest T (k.neg (k.add k.one k.one)) (tens em em) ∧
      tens ep ep = iota e2p ∧
      tens em em = iota e2m ∧
      IsOneDimSpanned T.V (fun v => T.H v = T.V.smul (k.add k.one k.one) v) (tens ep ep) ∧
      IsOneDimSpanned T.V (fun v => T.H v = T.V.smul (k.neg (k.add k.one k.one)) v) (tens em em) ∧
      T.H (tens ep em) = T.V.zero ∧
      T.E (tens ep em) ≠ T.V.zero ∧
      T.F (tens ep em) ≠ T.V.zero ∧
      T.H (tens em ep) = T.V.zero ∧
      (∀ c : k.Carrier, tens ep em ≠ T.V.smul c (tens em ep))) := by
  sorry

end OMA.S_mo_21875
