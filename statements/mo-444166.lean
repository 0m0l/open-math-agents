import Mathlib.Init

/-!
# Kunneth-type morphism in equivariant K-theory for non-proper X with decomposable diagonal

Source: https://mathoverflow.net/questions/444166

Let `G` be a reductive algebraic group acting on algebraic varieties `X` and `Y`, with
representation ring `R = R(G)` and Kunneth-type morphism
`kappa : K_G(X) otimes_R K_G(Y) -> K_G(X x Y)`.

This formalization addresses the question of whether `kappa` remains injective or surjective
when `X` is non-proper (with decomposable diagonal) and `Y` is proper:
1. Proper-`X` baseline (Chriss-Ginzburg): if `X` is proper and the diagonal `Delta_X` in
   `K_G(X x X)` is decomposable, then `kappa` is an isomorphism (with explicit two-sided
   `R`-linear inverse constructed via the proper pushforward `p_{2*} : K_G(X x Y) -> K_G(Y)`).
2. Non-proper `X`, proper `Y` (injectivity): using the proper pushforward
   `p_{1*} : K_G(X x Y) -> K_G(X)`, whenever `K_G(Y)` admits a dual basis for the Euler
   pairing `chi_G(Y, - * -)`, `kappa` admits an explicit `R`-linear left inverse and is
   therefore split injective (even without properness of `X`).
3. Non-proper `X` with decomposable diagonal, proper `Y` (failure of surjectivity):
   for `G = {1}`, `X = G_m = A^1 \ {0}` (non-proper, `K_0(X) = Z`, decomposable diagonal
   `[O_{Delta_X}] = 0`), and `Y` a proper nodal curve (`K_{-1}(Y) = Z != 0`), Bass's
   fundamental theorem yields a Kunneth morphism `Z otimes_Z K_0(Y) -> K_0(Y) (+) K_{-1}(Y)`
   that is injective yet not surjective.
4. Obstruction characterization: whenever `kappa` admits an `R`-linear left inverse `Phi`,
   `kappa` is surjective (hence an isomorphism) iff `ker(Phi) = {0}`.
-/

namespace OMA.S_mo_444166

/-- Abstract commutative ring modeling the representation ring `R(G)`. -/
structure CRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_zero : ∀ r, add r zero = r
  add_assoc : ∀ r s t, add (add r s) t = add r (add s t)
  add_comm : ∀ r s, add r s = add s r
  add_neg : ∀ r, add r (neg r) = zero
  one_mul : ∀ r, mul one r = r
  mul_assoc : ∀ r s t, mul (mul r s) t = mul r (mul s t)
  mul_comm : ∀ r s, mul r s = mul s r
  mul_add : ∀ r s t, mul r (add s t) = add (mul r s) (mul r t)

/-- Abstract `R`-module modeling equivariant K-groups `K_G(X)`, `K_G(Y)`, `K_G(X x Y)`. -/
structure ModData (R : CRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_neg : ∀ x, add x (neg x) = zero
  smul_zero : ∀ r, smul r zero = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- `R`-linear homomorphism between `R`-modules. -/
structure ModHom {R : CRingData} (M N : ModData R) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- `R`-bilinear map `M x N -> P` (modeling the external product `K_G(X) x K_G(Y) -> K_G(X x Y)`). -/
structure BilinMap {R : CRingData} (M N P : ModData R) where
  toFun : M.Carrier → N.Carrier → P.Carrier
  map_zero_left : ∀ y, toFun M.zero y = P.zero
  map_add_left : ∀ x₁ x₂ y, toFun (M.add x₁ x₂) y = P.add (toFun x₁ y) (toFun x₂ y)
  map_smul_left : ∀ r x y, toFun (M.smul r x) y = P.smul r (toFun x y)
  map_zero_right : ∀ x, toFun x N.zero = P.zero
  map_add_right : ∀ x y₁ y₂, toFun x (N.add y₁ y₂) = P.add (toFun x y₁) (toFun x y₂)
  map_smul_right : ∀ r x y, toFun x (N.smul r y) = P.smul r (toFun x y)

/-- Tensor product `M otimes_R N` characterized by its universal property for `R`-bilinear maps. -/
structure TensorProd {R : CRingData} (M N : ModData R) where
  toMod : ModData R
  tmul : BilinMap M N toMod
  lift : ∀ (P : ModData R), BilinMap M N P → ModHom toMod P
  lift_tmul : ∀ (P : ModData R) (b : BilinMap M N P) (x : M.Carrier) (y : N.Carrier),
    (lift P b).toFun (tmul.toFun x y) = b.toFun x y
  lift_unique : ∀ (P : ModData R) (f g : ModHom toMod P),
    (∀ x y, f.toFun (tmul.toFun x y) = g.toFun (tmul.toFun x y)) →
    ∀ t, f.toFun t = g.toFun t

/-- The canonical Kunneth morphism `K_G(X) otimes_R K_G(Y) -> K_G(X x Y)` induced by `extProd`. -/
def kunnethMap {R : CRingData} {M N P : ModData R}
    (T : TensorProd M N) (extProd : BilinMap M N P) : ModHom T.toMod P :=
  T.lift P extProd

/-- Finite sum in an `R`-module indexed by `Fin m`. -/
def finSum {R : CRingData} (M : ModData R) : {m : Nat} → (Fin m → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | m + 1, f => M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Proper-`X` equivariant K-theory data with a decomposable diagonal `Delta_X = sum_i a_i (x) b_i`:
    `pushSlice i` models `alpha |-> p_{2*}(p_1^*(b_i) * alpha)` and `eulerSlice i` models
    `u |-> chi_G(X, b_i * u)`, linked by the projection formula and diagonal identities. -/
structure ProperXDecompData {R : CRingData} (KX KY KXY : ModData R) where
  extProd : BilinMap KX KY KXY
  rank : Nat
  diagLeft : Fin rank → KX.Carrier
  pushSlice : Fin rank → ModHom KXY KY
  eulerSlice : Fin rank → KX.Carrier → R.Carrier
  proj_formula : ∀ (i : Fin rank) (u : KX.Carrier) (v : KY.Carrier),
    (pushSlice i).toFun (extProd.toFun u v) = KY.smul (eulerSlice i u) v
  diag_repro_XY : ∀ (α : KXY.Carrier),
    finSum KXY (fun i => extProd.toFun (diagLeft i) ((pushSlice i).toFun α)) = α
  diag_repro_X : ∀ (u : KX.Carrier),
    finSum KX (fun i => KX.smul (eulerSlice i u) (diagLeft i)) = u

/-- Proper-`Y` equivariant K-theory data (with `X` not required to be proper):
    `pushFirst j` models `alpha |-> p_{1*}(alpha * p_2^*(w_j))` and `eulerY j` models
    `v |-> chi_G(Y, v * w_j)`, assuming `{basisY j}` is a dual basis for the Euler pairing on `Y`. -/
structure ProperYDualBasisData {R : CRingData} (KX KY KXY : ModData R) where
  extProd : BilinMap KX KY KXY
  rank : Nat
  basisY : Fin rank → KY.Carrier
  pushFirst : Fin rank → ModHom KXY KX
  eulerY : Fin rank → KY.Carrier → R.Carrier
  proj_formula : ∀ (j : Fin rank) (u : KX.Carrier) (v : KY.Carrier),
    (pushFirst j).toFun (extProd.toFun u v) = KX.smul (eulerY j v) u
  dual_basis_Y : ∀ (v : KY.Carrier),
    finSum KY (fun j => KY.smul (eulerY j v) (basisY j)) = v

/-- The ring of integers `Z` modeling `R({1})`. -/
def intRing : CRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_zero := Int.add_zero
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  one_mul := Int.one_mul
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add

/-- `Z` as a `Z`-module, modeling `K_0(G_m)` and `K_0(G_m x G_m)`. -/
def intMod : ModData intRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_assoc := Int.add_assoc
  add_neg := Int.add_right_neg
  smul_zero := Int.mul_zero
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

/-- `Z x Z` as a `Z`-module, modeling `K_0(Y)` for a proper nodal curve `Y`. -/
def intPairMod : ModData intRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun (r : Int) a => (r * a.1, r * a.2)
  add_zero := fun ⟨a, b⟩ => Prod.ext (Int.add_zero a) (Int.add_zero b)
  zero_add := fun ⟨a, b⟩ => Prod.ext (Int.zero_add a) (Int.zero_add b)
  add_assoc := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ =>
    Prod.ext (Int.add_assoc a₁ a₂ a₃) (Int.add_assoc b₁ b₂ b₃)
  add_neg := fun ⟨a, b⟩ => Prod.ext (Int.add_right_neg a) (Int.add_right_neg b)
  smul_zero := fun (r : Int) => Prod.ext (Int.mul_zero r) (Int.mul_zero r)
  smul_add := fun (r : Int) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
    Prod.ext (Int.mul_add r a₁ a₂) (Int.mul_add r b₁ b₂)
  add_smul := fun (r s : Int) ⟨a, b⟩ => Prod.ext (Int.add_mul r s a) (Int.add_mul r s b)
  mul_smul := fun (r s : Int) ⟨a, b⟩ => Prod.ext (Int.mul_assoc r s a) (Int.mul_assoc r s b)
  one_smul := fun ⟨a, b⟩ => Prod.ext (Int.one_mul a) (Int.one_mul b)

/-- `Z x Z x Z` as a `Z`-module, modeling `K_0(G_m x Y) ~= K_0(Y) (+) K_{-1}(Y)`
    via Bass's fundamental theorem with nontrivial `K_{-1}(Y) = Z`. -/
def intTripleMod : ModData intRing where
  Carrier := Int × Int × Int
  zero := (0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2)
  smul := fun (r : Int) a => (r * a.1, r * a.2.1, r * a.2.2)
  add_zero := fun ⟨a, b, c⟩ =>
    Prod.ext (Int.add_zero a) (Prod.ext (Int.add_zero b) (Int.add_zero c))
  zero_add := fun ⟨a, b, c⟩ =>
    Prod.ext (Int.zero_add a) (Prod.ext (Int.zero_add b) (Int.zero_add c))
  add_assoc := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨a₃, b₃, c₃⟩ =>
    Prod.ext (Int.add_assoc a₁ a₂ a₃)
      (Prod.ext (Int.add_assoc b₁ b₂ b₃) (Int.add_assoc c₁ c₂ c₃))
  add_neg := fun ⟨a, b, c⟩ =>
    Prod.ext (Int.add_right_neg a) (Prod.ext (Int.add_right_neg b) (Int.add_right_neg c))
  smul_zero := fun (r : Int) =>
    Prod.ext (Int.mul_zero r) (Prod.ext (Int.mul_zero r) (Int.mul_zero r))
  smul_add := fun (r : Int) ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ =>
    Prod.ext (Int.mul_add r a₁ a₂)
      (Prod.ext (Int.mul_add r b₁ b₂) (Int.mul_add r c₁ c₂))
  add_smul := fun (r s : Int) ⟨a, b, c⟩ =>
    Prod.ext (Int.add_mul r s a)
      (Prod.ext (Int.add_mul r s b) (Int.add_mul r s c))
  mul_smul := fun (r s : Int) ⟨a, b, c⟩ =>
    Prod.ext (Int.mul_assoc r s a)
      (Prod.ext (Int.mul_assoc r s b) (Int.mul_assoc r s c))
  one_smul := fun ⟨a, b, c⟩ =>
    Prod.ext (Int.one_mul a) (Prod.ext (Int.one_mul b) (Int.one_mul c))

/-- External product `K_0(G_m) x K_0(Y) -> K_0(G_m x Y) ~= K_0(Y) (+) K_{-1}(Y)`
    sending `(n, (a, b))` to `(n*a, n*b, 0)` (zero in the `K_{-1}(Y)` summand). -/
def bassExtProd : BilinMap intMod intPairMod intTripleMod where
  toFun := fun (n : Int) (y : Int × Int) => (n * y.1, n * y.2, 0)
  map_zero_left := fun ⟨a, b⟩ =>
    Prod.ext (Int.zero_mul a) (Prod.ext (Int.zero_mul b) rfl)
  map_add_left := fun (n₁ n₂ : Int) ⟨a, b⟩ =>
    Prod.ext (Int.add_mul n₁ n₂ a) (Prod.ext (Int.add_mul n₁ n₂ b) rfl)
  map_smul_left := fun (r n : Int) ⟨a, b⟩ =>
    Prod.ext (Int.mul_assoc r n a) (Prod.ext (Int.mul_assoc r n b) (Int.mul_zero r).symm)
  map_zero_right := fun (n : Int) =>
    Prod.ext (Int.mul_zero n) (Prod.ext (Int.mul_zero n) rfl)
  map_add_right := fun (n : Int) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
    Prod.ext (Int.mul_add n a₁ a₂) (Prod.ext (Int.mul_add n b₁ b₂) rfl)
  map_smul_right := fun (r : Int) (n : Int) ⟨a, b⟩ =>
    Prod.ext
      ((Int.mul_assoc n r a).symm.trans ((congrArg (fun k => k * a) (Int.mul_comm n r)).trans
        (Int.mul_assoc r n a)))
      (Prod.ext
        ((Int.mul_assoc n r b).symm.trans ((congrArg (fun k => k * b) (Int.mul_comm n r)).trans
          (Int.mul_assoc r n b)))
        (Int.mul_zero r).symm)

theorem main :
    (∀ (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
      (D : ProperXDecompData KX KY KXY),
      ∃ Ψ : ModHom KXY T.toMod,
        (∀ t : T.toMod.Carrier, Ψ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
        (∀ α : KXY.Carrier, (kunnethMap T D.extProd).toFun (Ψ.toFun α) = α)) ∧
    (∀ (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
      (D : ProperYDualBasisData KX KY KXY),
      ∃ Φ : ModHom KXY T.toMod,
        (∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
        (∀ t₁ t₂ : T.toMod.Carrier,
          (kunnethMap T D.extProd).toFun t₁ = (kunnethMap T D.extProd).toFun t₂ → t₁ = t₂)) ∧
    (∃ T : TensorProd intMod intPairMod,
      (∀ t₁ t₂ : T.toMod.Carrier,
        (kunnethMap T bassExtProd).toFun t₁ = (kunnethMap T bassExtProd).toFun t₂ → t₁ = t₂) ∧
      (∃ α : intTripleMod.Carrier,
        ∀ t : T.toMod.Carrier, (kunnethMap T bassExtProd).toFun t ≠ α)) ∧
    (∀ (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
      (extProd : BilinMap KX KY KXY) (Φ : ModHom KXY T.toMod),
      (∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T extProd).toFun t) = t) →
      ((∀ α : KXY.Carrier, ∃ t : T.toMod.Carrier, (kunnethMap T extProd).toFun t = α) ↔
        (∀ α : KXY.Carrier, Φ.toFun α = T.toMod.zero → α = KXY.zero))) := by
  sorry

end OMA.S_mo_444166
