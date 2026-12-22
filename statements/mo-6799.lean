import Mathlib.Init

/-!
# MathOverflow 6799: Lifting sections of bundles

Problem statement (MathOverflow 6799):
Let `X` be a quasiprojective scheme with a closed embedding `X -> M` into a smooth scheme `M`
defined by an ideal sheaf `I`, let `E_X` be a locally free sheaf on `X` that is the restriction
of a sheaf `E_M` on `M`, and let `f : E_M -> I / I^2` be a surjective morphism. Locally `f`
always lifts to a morphism `E_M -> I`.
1. Is a global lift `E_M -> I` always possible on a fixed `M`?
2. What if we are allowed to modify `M` (or the ambient extension `E_M`), keeping `X` fixed,
   without assuming `X` is a local complete intersection (so `I / I^2` need not be locally free)?

Mathematical answer:
1. **Exact cohomological obstruction (Two-chart Cech criterion)**:
   From `0 -> I^2 -> I -> I / I^2 -> 0`, applying `Hom(E_M, -)` yields a boundary Cech 1-cocycle
   `delta(f) in H^1(M, Hom(E_M, I^2))`. Its cohomology class is independent of the choice of local
   lifts, and a global lift `E_M -> I` exists if and only if `delta(f)` is a Cech 1-coboundary.
2. **Negative answer for fixed `M` (Projective counterexample over every field `K`)**:
   Take `M = P^1_K = U_0 U U_1` (smooth projective), `X = {0}` with ideal `I = O(-1)`
   (`(t)` on `U_0 = Spec K[t]`, `(1)` on `U_1 = Spec K[t^{-1}]`), `I^2 = O(-2)`, and
   `E_M = O_{P^1}`. The surjective evaluation morphism `f : O_{P^1} ->> I / I^2 ~= k(0)`
   lifts locally on both `U_0` (`1 |-> t`) and `U_1` (`1 |-> 0`), yet admits NO global lift
   `O_{P^1} -> I` because `H^0(P^1, O(-1)) = 0` and its Cech 1-cocycle is strictly non-coboundary
   in `H^1(P^1, O(-2)) ~= K`.
3. **Positive resolutions keeping `X = {0}` fixed**:
   (a) Modifying `M = P^1_K` to the smooth open affine neighborhood `M' = A^1_K = U_0` kills
       the obstruction and yields an explicit global lift `p |-> t * p`;
   (b) Keeping BOTH `X = {0}` and `M = P^1_K` fixed and changing the ambient extension of
       `E_X ~= O_X` from `E_M = O_{P^1}` to `E'_M = O_{P^1}(-1)` yields an explicit global lift
       `id : O_{P^1}(-1) -> I`.
4. **Non-LCI singular affine witness over every field `K`**:
   For the non-LCI fat point `X = Spec K[x, y] / (x^2, xy, y^2) -> A^2_K`:
   - `X` is genuinely non-LCI: no two elements of `I = (x^2, xy, y^2)` generate `I / m*I ~= K^3`
     (proved constructively via the alternating 3x3 determinant over any field `K`);
   - Nevertheless, the surjective map `f : O_{A^2}^3 ->> I / I^2` sending
     `(p_1, p_2, p_3) |-> (p_1 x^2 + p_2 xy + p_3 y^2) mod I^2` admits an explicit global lift
     `O_{A^2}^3 -> I`.
-/

namespace OMA.S_mo_6799

/-! ## 1. Base Field and Two-Chart Cech Lifting Obstruction -/

/-- A commutative field with explicit multiplicative inverse. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- An additive group homomorphism. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Two-chart sheaf-Hom system modeling `0 -> Hom(E, I^2) -> Hom(E, I) -> Hom(E, I/I^2) -> 0`
    on a scheme `M = U_0 U U_1` with overlap `U_{01} = U_0 cap U_1`. -/
structure TwoChartHomSystem where
  homK₀ : AbGrp
  homK₁ : AbGrp
  homK₀₁ : AbGrp
  homI₀ : AbGrp
  homI₁ : AbGrp
  homI₀₁ : AbGrp
  homQ₀ : AbGrp
  homQ₁ : AbGrp
  homQ₀₁ : AbGrp
  resK₀ : AbHom homK₀ homK₀₁
  resK₁ : AbHom homK₁ homK₀₁
  resI₀ : AbHom homI₀ homI₀₁
  resI₁ : AbHom homI₁ homI₀₁
  resQ₀ : AbHom homQ₀ homQ₀₁
  resQ₁ : AbHom homQ₁ homQ₀₁
  ι₀ : AbHom homK₀ homI₀
  ι₁ : AbHom homK₁ homI₁
  ι₀₁ : AbHom homK₀₁ homI₀₁
  π₀ : AbHom homI₀ homQ₀
  π₁ : AbHom homI₁ homQ₁
  π₀₁ : AbHom homI₀₁ homQ₀₁
  ι₀_inj : ∀ x y, ι₀.toFun x = ι₀.toFun y → x = y
  ι₁_inj : ∀ x y, ι₁.toFun x = ι₁.toFun y → x = y
  ι₀₁_inj : ∀ x y, ι₀₁.toFun x = ι₀₁.toFun y → x = y
  π₀_ι₀ : ∀ x, π₀.toFun (ι₀.toFun x) = homQ₀.zero
  π₁_ι₁ : ∀ x, π₁.toFun (ι₁.toFun x) = homQ₁.zero
  π₀₁_ι₀₁ : ∀ x, π₀₁.toFun (ι₀₁.toFun x) = homQ₀₁.zero
  exact₀ : ∀ x, π₀.toFun x = homQ₀.zero → ∃ k, ι₀.toFun k = x
  exact₁ : ∀ x, π₁.toFun x = homQ₁.zero → ∃ k, ι₁.toFun k = x
  exact₀₁ : ∀ x, π₀₁.toFun x = homQ₀₁.zero → ∃ k, ι₀₁.toFun k = x
  resI₀_ι₀ : ∀ k, resI₀.toFun (ι₀.toFun k) = ι₀₁.toFun (resK₀.toFun k)
  resI₁_ι₁ : ∀ k, resI₁.toFun (ι₁.toFun k) = ι₀₁.toFun (resK₁.toFun k)
  resQ₀_π₀ : ∀ x, resQ₀.toFun (π₀.toFun x) = π₀₁.toFun (resI₀.toFun x)
  resQ₁_π₁ : ∀ x, resQ₁.toFun (π₁.toFun x) = π₀₁.toFun (resI₁.toFun x)

/-- A global morphism `f in Hom_M(E, I/I^2)` as a compatible pair `(f_0, f_1)`. -/
structure GlobalQ (S : TwoChartHomSystem) where
  f₀ : S.homQ₀.Carrier
  f₁ : S.homQ₁.Carrier
  compat : S.resQ₀.toFun f₀ = S.resQ₁.toFun f₁

/-- A global morphism `g in Hom_M(E, I)` as a compatible pair `(g_0, g_1)`. -/
structure GlobalI (S : TwoChartHomSystem) where
  g₀ : S.homI₀.Carrier
  g₁ : S.homI₁.Carrier
  compat : S.resI₀.toFun g₀ = S.resI₁.toFun g₁

/-- A pair of local lifts `(l_0, l_1)` of `f` on `U_0` and `U_1`. -/
structure LocalLift (S : TwoChartHomSystem) (f : GlobalQ S) where
  l₀ : S.homI₀.Carrier
  l₁ : S.homI₁.Carrier
  lift₀ : S.π₀.toFun l₀ = f.f₀
  lift₁ : S.π₁.toFun l₁ = f.f₁

/-- Predicate that a global morphism `g : E -> I` lifts `f : E -> I/I^2`. -/
def IsGlobalLift (S : TwoChartHomSystem) (f : GlobalQ S) (g : GlobalI S) : Prop :=
  S.π₀.toFun g.g₀ = f.f₀ ∧ S.π₁.toFun g.g₁ = f.f₁

/-- Predicate that `delta in Hom(E|_{U_01}, I^2|_{U_01})` is the Cech 1-cocycle of local lifts `l`. -/
def IsObstructionCocycle (S : TwoChartHomSystem) {f : GlobalQ S}
    (l : LocalLift S f) (δ : S.homK₀₁.Carrier) : Prop :=
  S.ι₀₁.toFun δ = S.homI₀₁.add (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.resI₁.toFun l.l₁))

/-- Predicate that `delta` is a Cech 1-coboundary `res_0(k_0) - res_1(k_1)`. -/
def IsCechCoboundary (S : TwoChartHomSystem) (δ : S.homK₀₁.Carrier) : Prop :=
  ∃ (k₀ : S.homK₀.Carrier) (k₁ : S.homK₁.Carrier),
    δ = S.homK₀₁.add (S.resK₀.toFun k₀) (S.homK₀₁.neg (S.resK₁.toFun k₁))

/-! ## 2. Concrete Projective Counterexample `X = {0} -> P^1_K` and Resolutions -/

/-- Exact univariate polynomials `K[t]` as finitely supported functions `Nat -> K`. -/
abbrev PolyFun (K : FieldData) : Type :=
  { p : Nat → K.Carrier // ∃ N : Nat, ∀ n : Nat, N ≤ n → p n = K.zero }

/-- Exact Laurent polynomials `K[t, t^{-1}]` as finitely supported functions `Int -> K`. -/
abbrev LaurFun (K : FieldData) : Type :=
  { p : Int → K.Carrier // ∃ N : Nat, ∀ n : Int, (N : Int) ≤ n ∨ n ≤ -(N : Int) → p n = K.zero }

/-- Zero polynomial in `K[t]`. -/
def polyZero (K : FieldData) : PolyFun K :=
  ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩

/-- Pointwise addition of polynomials in `K[t]`. -/
def polyAdd {K : FieldData} (p q : PolyFun K) : PolyFun K :=
  ⟨fun n => K.add (p.1 n) (q.1 n), by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    dsimp only
    rw [hNp n (Nat.le_trans (Nat.le_add_right Np Nq) hn),
        hNq n (Nat.le_trans (Nat.le_add_left Nq Np) hn),
        K.zero_add]⟩

/-- Pointwise negation of polynomials in `K[t]`. -/
def polyNeg {K : FieldData} (p : PolyFun K) : PolyFun K :=
  ⟨fun n => K.neg (p.1 n), by
    rcases p.2 with ⟨Np, hNp⟩
    refine ⟨Np, fun n hn => ?_⟩
    dsimp only
    rw [hNp n hn]
    have h := K.add_left_neg K.zero
    rw [K.add_comm, K.zero_add] at h
    exact h⟩

/-- Abelian group of polynomials `K[t]`. -/
def polyAbGrp (K : FieldData) : AbGrp where
  Carrier := PolyFun K
  zero := polyZero K
  add := polyAdd
  neg := polyNeg
  add_assoc a b c := Subtype.ext (funext fun n => K.add_assoc (a.1 n) (b.1 n) (c.1 n))
  zero_add a := Subtype.ext (funext fun n => K.zero_add (a.1 n))
  add_comm a b := Subtype.ext (funext fun n => K.add_comm (a.1 n) (b.1 n))
  add_left_neg a := Subtype.ext (funext fun n => K.add_left_neg (a.1 n))

/-- Zero Laurent polynomial in `K[t, t^{-1}]`. -/
def laurZero (K : FieldData) : LaurFun K :=
  ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩

/-- Pointwise addition of Laurent polynomials. -/
def laurAdd {K : FieldData} (p q : LaurFun K) : LaurFun K :=
  ⟨fun n => K.add (p.1 n) (q.1 n), by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    dsimp only
    have hp : p.1 n = K.zero := hNp n (by rcases hn with h | h <;> omega)
    have hq : q.1 n = K.zero := hNq n (by rcases hn with h | h <;> omega)
    rw [hp, hq, K.zero_add]⟩

/-- Pointwise negation of Laurent polynomials. -/
def laurNeg {K : FieldData} (p : LaurFun K) : LaurFun K :=
  ⟨fun n => K.neg (p.1 n), by
    rcases p.2 with ⟨Np, hNp⟩
    refine ⟨Np, fun n hn => ?_⟩
    dsimp only
    rw [hNp n hn]
    have h := K.add_left_neg K.zero
    rw [K.add_comm, K.zero_add] at h
    exact h⟩

/-- Abelian group of Laurent polynomials `K[t, t^{-1}]`. -/
def laurAbGrp (K : FieldData) : AbGrp where
  Carrier := LaurFun K
  zero := laurZero K
  add := laurAdd
  neg := laurNeg
  add_assoc a b c := Subtype.ext (funext fun n => K.add_assoc (a.1 n) (b.1 n) (c.1 n))
  zero_add a := Subtype.ext (funext fun n => K.zero_add (a.1 n))
  add_comm a b := Subtype.ext (funext fun n => K.add_comm (a.1 n) (b.1 n))
  add_left_neg a := Subtype.ext (funext fun n => K.add_left_neg (a.1 n))

/-- Additive group of `K`. -/
def fieldAbGrp (K : FieldData) : AbGrp where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_comm := K.add_comm
  add_left_neg := K.add_left_neg

/-- Trivial zero abelian group. -/
def unitAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- Restriction `K[t] -> K[t, t^{-1}]` (non-negative powers of `t`). -/
def resPos (K : FieldData) : AbHom (polyAbGrp K) (laurAbGrp K) where
  toFun p :=
    ⟨fun n => if 0 ≤ n then p.1 n.toNat else K.zero, by
      rcases p.2 with ⟨N, hN⟩
      refine ⟨N + 1, fun n hn => ?_⟩
      dsimp only
      rcases Decidable.em (0 ≤ n) with h0 | h0
      · rw [if_pos h0]
        apply hN
        rcases hn with h | h <;> omega
      · rw [if_neg h0]⟩
  map_add x y := Subtype.ext (funext fun n => by
    rcases Decidable.em (0 ≤ n) with h0 | h0
    · simp only [polyAbGrp, laurAbGrp, polyAdd, laurAdd, if_pos h0]
    · simp only [polyAbGrp, laurAbGrp, polyAdd, laurAdd, if_neg h0, K.zero_add])

/-- Restriction `K[t^{-1}] -> K[t, t^{-1}]` (non-positive powers of `t`). -/
def resNeg (K : FieldData) : AbHom (polyAbGrp K) (laurAbGrp K) where
  toFun q :=
    ⟨fun n => if n ≤ 0 then q.1 (-n).toNat else K.zero, by
      rcases q.2 with ⟨N, hN⟩
      refine ⟨N + 1, fun n hn => ?_⟩
      dsimp only
      rcases Decidable.em (n ≤ 0) with h0 | h0
      · rw [if_pos h0]
        apply hN
        rcases hn with h | h <;> omega
      · rw [if_neg h0]⟩
  map_add x y := Subtype.ext (funext fun n => by
    rcases Decidable.em (n ≤ 0) with h0 | h0
    · simp only [polyAbGrp, laurAbGrp, polyAdd, laurAdd, if_pos h0]
    · simp only [polyAbGrp, laurAbGrp, polyAdd, laurAdd, if_neg h0, K.zero_add])

/-- Ideal `(t) <= K[t]` on chart `U_0 = A^1_K`. -/
def idealTAbGrp (K : FieldData) : AbGrp where
  Carrier := { p : PolyFun K // p.1 0 = K.zero }
  zero := ⟨polyZero K, rfl⟩
  add a b := ⟨polyAdd a.1 b.1, by dsimp only [polyAdd]; rw [a.2, b.2, K.zero_add]⟩
  neg a := ⟨polyNeg a.1, by
    dsimp only [polyNeg]; rw [a.2]
    have h := K.add_left_neg K.zero; rw [K.add_comm, K.zero_add] at h; exact h⟩
  add_assoc a b c := Subtype.ext ((polyAbGrp K).add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext ((polyAbGrp K).zero_add a.1)
  add_comm a b := Subtype.ext ((polyAbGrp K).add_comm a.1 b.1)
  add_left_neg a := Subtype.ext ((polyAbGrp K).add_left_neg a.1)

/-- Ideal square `(t^2) <= K[t]` on chart `U_0 = A^1_K`. -/
def idealT2AbGrp (K : FieldData) : AbGrp where
  Carrier := { p : PolyFun K // p.1 0 = K.zero ∧ p.1 1 = K.zero }
  zero := ⟨polyZero K, ⟨rfl, rfl⟩⟩
  add a b := ⟨polyAdd a.1 b.1, ⟨by dsimp only [polyAdd]; rw [a.2.1, b.2.1, K.zero_add],
                                 by dsimp only [polyAdd]; rw [a.2.2, b.2.2, K.zero_add]⟩⟩
  neg a := ⟨polyNeg a.1, ⟨by
    dsimp only [polyNeg]; rw [a.2.1]
    have h := K.add_left_neg K.zero; rw [K.add_comm, K.zero_add] at h; exact h, by
    dsimp only [polyNeg]; rw [a.2.2]
    have h := K.add_left_neg K.zero; rw [K.add_comm, K.zero_add] at h; exact h⟩⟩
  add_assoc a b c := Subtype.ext ((polyAbGrp K).add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext ((polyAbGrp K).zero_add a.1)
  add_comm a b := Subtype.ext ((polyAbGrp K).add_comm a.1 b.1)
  add_left_neg a := Subtype.ext ((polyAbGrp K).add_left_neg a.1)

/-- Concrete `TwoChartHomSystem` for `E_M = O_{P^1}` and `0 -> O(-2) -> O(-1) -> k(0) -> 0`
    on `M = P^1_K = U_0 U U_1` with `X = {0}`. -/
def p1TrivialBundleSystem (K : FieldData) : TwoChartHomSystem where
  homK₀ := idealT2AbGrp K
  homK₁ := polyAbGrp K
  homK₀₁ := laurAbGrp K
  homI₀ := idealTAbGrp K
  homI₁ := polyAbGrp K
  homI₀₁ := laurAbGrp K
  homQ₀ := fieldAbGrp K
  homQ₁ := unitAbGrp
  homQ₀₁ := unitAbGrp
  resK₀ := ⟨fun p => (resPos K).toFun p.1, fun x y => (resPos K).map_add x.1 y.1⟩
  resK₁ := resNeg K
  resI₀ := ⟨fun p => (resPos K).toFun p.1, fun x y => (resPos K).map_add x.1 y.1⟩
  resI₁ := resNeg K
  resQ₀ := ⟨fun _ => (), fun _ _ => rfl⟩
  resQ₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  ι₀ := ⟨fun p => ⟨p.1, p.2.1⟩, fun _ _ => rfl⟩
  ι₁ := ⟨fun p => p, fun _ _ => rfl⟩
  ι₀₁ := ⟨fun p => p, fun _ _ => rfl⟩
  π₀ := ⟨fun p => p.1.1 1, fun _ _ => rfl⟩
  π₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  π₀₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  ι₀_inj _ _ h := Subtype.ext (congrArg (fun z : (idealTAbGrp K).Carrier => z.1) h)
  ι₁_inj _ _ h := h
  ι₀₁_inj _ _ h := h
  π₀_ι₀ x := x.2.2
  π₁_ι₁ _ := rfl
  π₀₁_ι₀₁ _ := rfl
  exact₀ x hx := ⟨⟨x.1, ⟨x.2, hx⟩⟩, Subtype.ext rfl⟩
  exact₁ x _ := ⟨x, rfl⟩
  exact₀₁ x _ := ⟨x, rfl⟩
  resI₀_ι₀ _ := rfl
  resI₁_ι₁ _ := rfl
  resQ₀_π₀ _ := rfl
  resQ₁_π₁ _ := rfl

/-- The canonical surjective morphism `f : O_{P^1} ->> I / I^2 ~= k(0)` sending `1 |-> t mod t^2`. -/
def p1EvalMorph (K : FieldData) : GlobalQ (p1TrivialBundleSystem K) where
  f₀ := K.one
  f₁ := ()
  compat := rfl

/-- Concrete `TwoChartHomSystem` on the SAME `M = P^1_K` and `X = {0}` when replacing `E_M = O_{P^1}`
    by `E'_M = O_{P^1}(-1)` (still restricting to `E_X ~= O_X`), so `Hom(E'_M, I) = O_{P^1}`
    and `Hom(E'_M, I^2) = O_{P^1}(-1)`. -/
def p1TwistedBundleSystem (K : FieldData) : TwoChartHomSystem where
  homK₀ := idealTAbGrp K
  homK₁ := polyAbGrp K
  homK₀₁ := laurAbGrp K
  homI₀ := polyAbGrp K
  homI₁ := polyAbGrp K
  homI₀₁ := laurAbGrp K
  homQ₀ := fieldAbGrp K
  homQ₁ := unitAbGrp
  homQ₀₁ := unitAbGrp
  resK₀ := ⟨fun p => (resPos K).toFun p.1, fun x y => (resPos K).map_add x.1 y.1⟩
  resK₁ := resNeg K
  resI₀ := resPos K
  resI₁ := resNeg K
  resQ₀ := ⟨fun _ => (), fun _ _ => rfl⟩
  resQ₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  ι₀ := ⟨fun p => p.1, fun _ _ => rfl⟩
  ι₁ := ⟨fun p => p, fun _ _ => rfl⟩
  ι₀₁ := ⟨fun p => p, fun _ _ => rfl⟩
  π₀ := ⟨fun p => p.1 0, fun _ _ => rfl⟩
  π₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  π₀₁ := ⟨fun _ => (), fun _ _ => rfl⟩
  ι₀_inj _ _ h := Subtype.ext h
  ι₁_inj _ _ h := h
  ι₀₁_inj _ _ h := h
  π₀_ι₀ x := x.2
  π₁_ι₁ _ := rfl
  π₀₁_ι₀₁ _ := rfl
  exact₀ x hx := ⟨⟨x, hx⟩, rfl⟩
  exact₁ x _ := ⟨x, rfl⟩
  exact₀₁ x _ := ⟨x, rfl⟩
  resI₀_ι₀ _ := rfl
  resI₁_ι₁ _ := rfl
  resQ₀_π₀ _ := rfl
  resQ₁_π₁ _ := rfl

/-- The corresponding surjective morphism `f' : O_{P^1}(-1) ->> I / I^2 ~= k(0)`. -/
def p1TwistedEvalMorph (K : FieldData) : GlobalQ (p1TwistedBundleSystem K) where
  f₀ := K.one
  f₁ := ()
  compat := rfl

/-! ## 3. Concrete Non-LCI Singular Witness: Fat Point `Spec K[x,y]/(x^2, xy, y^2) -> A^2_K` -/

/-- Exact bivariate polynomials `K[x, y]` as finitely supported functions `Nat -> Nat -> K`. -/
abbrev BivPoly (K : FieldData) : Type :=
  { p : Nat → Nat → K.Carrier // ∃ N : Nat, ∀ i j : Nat, N ≤ i + j → p i j = K.zero }

/-- Pointwise addition of bivariate polynomials. -/
def bivAdd {K : FieldData} (p q : BivPoly K) : BivPoly K :=
  ⟨fun i j => K.add (p.1 i j) (q.1 i j), by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun i j hij => ?_⟩
    dsimp only
    rw [hNp i j (Nat.le_trans (Nat.le_add_right Np Nq) hij),
        hNq i j (Nat.le_trans (Nat.le_add_left Nq Np) hij),
        K.zero_add]⟩

/-- Multiplication by `x^2` in `K[x, y]`. -/
def bivMulX2 {K : FieldData} (p : BivPoly K) : BivPoly K :=
  ⟨fun i j => match i with
     | 0 => K.zero
     | 1 => K.zero
     | k + 2 => p.1 k j, by
    rcases p.2 with ⟨N, hN⟩
    refine ⟨N + 2, fun i j hij => ?_⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => exact hN k j (by omega)⟩

/-- Multiplication by `x * y` in `K[x, y]`. -/
def bivMulXY {K : FieldData} (p : BivPoly K) : BivPoly K :=
  ⟨fun i j => match i, j with
     | 0, _ => K.zero
     | _, 0 => K.zero
     | k + 1, l + 1 => p.1 k l, by
    rcases p.2 with ⟨N, hN⟩
    refine ⟨N + 2, fun i j hij => ?_⟩
    match i, j with
    | 0, _ => rfl
    | _ + 1, 0 => rfl
    | k + 1, l + 1 => exact hN k l (by omega)⟩

/-- Multiplication by `y^2` in `K[x, y]`. -/
def bivMulY2 {K : FieldData} (p : BivPoly K) : BivPoly K :=
  ⟨fun i j => match j with
     | 0 => K.zero
     | 1 => K.zero
     | l + 2 => p.1 i l, by
    rcases p.2 with ⟨N, hN⟩
    refine ⟨N + 2, fun i j hij => ?_⟩
    match j with
    | 0 => rfl
    | 1 => rfl
    | l + 2 => exact hN i l (by omega)⟩

/-- Membership in the non-LCI fat-point ideal `I = (x^2, xy, y^2) <= K[x, y]` (total degree >= 2). -/
def InFatIdeal {K : FieldData} (p : BivPoly K) : Prop :=
  p.1 0 0 = K.zero ∧ p.1 1 0 = K.zero ∧ p.1 0 1 = K.zero

/-- The conormal module `I / I^2` of the fat point, represented by its exact degree-2 and degree-3
    homogeneous components `(a20, a11, a02, a30, a21, a12, a03) in K^7`. -/
structure FatConormal (K : FieldData) where
  c20 : K.Carrier
  c11 : K.Carrier
  c02 : K.Carrier
  c30 : K.Carrier
  c21 : K.Carrier
  c12 : K.Carrier
  c03 : K.Carrier

/-- Quotient projection `pi : I -> I / I^2` reading the exact degree-2 and degree-3 coefficients. -/
def fatProj {K : FieldData} (p : BivPoly K) : FatConormal K :=
  ⟨p.1 2 0, p.1 1 1, p.1 0 2, p.1 3 0, p.1 2 1, p.1 1 2, p.1 0 3⟩

/-- Global lift `f_tilde : K[x, y]^3 -> I` sending `(p_1, p_2, p_3) |-> p_1 x^2 + p_2 xy + p_3 y^2`. -/
def fatGlobalLift {K : FieldData} (p₁ p₂ p₃ : BivPoly K) : BivPoly K :=
  bivAdd (bivAdd (bivMulX2 p₁) (bivMulXY p₂)) (bivMulY2 p₃)

/-- Surjective map `f : K[x, y]^3 ->> I / I^2` into the conormal sheaf of the non-LCI fat point. -/
def fatConormalMap {K : FieldData} (p₁ p₂ p₃ : BivPoly K) : FatConormal K :=
  fatProj (fatGlobalLift p₁ p₂ p₃)

/-! ## 4. Main Theorem -/

/--
Complete first-principles formalization of MathOverflow 6799:

1. **Part 1 (General Two-Chart Cech Lifting Obstruction)**:
   For every two-chart sheaf-Hom system `S` modeling `0 -> Hom(E, I^2) -> Hom(E, I) -> Hom(E, I/I^2) -> 0`
   and every global morphism `f : E -> I/I^2` admitting local lifts `l = (l_0, l_1)`:
   - There exists a unique Cech 1-cocycle `delta in Hom(E|_{U_01}, I^2|_{U_01})` with
     `iota_01(delta) = res_0(l_0) - res_1(l_1)`;
   - Changing the choice of local lifts changes `delta` by a Cech 1-coboundary;
   - `f` admits a global lift `g : E -> I` if and only if `delta` is a Cech 1-coboundary.

2. **Part 2 (Negative Answer for Fixed `M`: Concrete Projective Counterexample on `P^1_K`)**:
   For every field `K`, on `M = P^1_K`, `X = {0}`, `I = O(-1)`, `E_M = O_{P^1}`:
   - The surjective morphism `p1EvalMorph K : O_{P^1} ->> I / I^2 ~= k(0)` admits explicit
     local lifts `l` on `U_0 = A^1_K` and `U_1 = A^1_K`;
   - Its Cech 1-cocycle `delta` is strictly NOT a Cech 1-coboundary;
   - Consequently, `p1EvalMorph K` admits NO global lift `O_{P^1} -> I` on `P^1_K`
     (in fact every global morphism `O_{P^1} -> O(-1)` is identically zero).

3. **Part 3 (Positive Resolutions Keeping `X = {0}` Fixed)**:
   For every field `K`:
   - (a) Modifying `M = P^1_K` to the smooth open affine subscheme `M' = A^1_K = U_0` yields
         an explicit global lift `l_0 in (t) <= K[t]` with `pi_0(l_0) = 1`;
   - (b) Keeping BOTH `X = {0}` and `M = P^1_K` fixed and changing the ambient extension of
         `E_X ~= O_X` to `E'_M = O_{P^1}(-1)` yields an explicit global lift
         `g : GlobalI (p1TwistedBundleSystem K)` of `p1TwistedEvalMorph K`.

4. **Part 4 (Non-LCI Singular Affine Witness `Spec K[x,y]/(x^2, xy, y^2) -> A^2_K`)**:
   For every field `K`:
   - Non-LCI obstruction: for ANY two polynomials `u, v in I = (x^2, xy, y^2)`, their degree-2
     parts CANNOT span `I / m*I ~= K^3` (there is no way every `w in K^3` is a `K`-linear
     combination of `(u_{20}, u_{11}, u_{02})` and `(v_{20}, v_{11}, v_{02})`);
   - Global affine lifting without LCI: `fatGlobalLift` maps `K[x, y]^3` into `I`, lifts
     `fatConormalMap` globally (`fatProj (fatGlobalLift p1 p2 p3) = fatConormalMap p1 p2 p3`),
     and `fatConormalMap : K[x, y]^3 -> I / I^2` is surjective onto `FatConormal K`.
-/
theorem main :
    -- Part 1: Exact Cech 1-cocycle obstruction criterion & independence of local lifts
    (∀ (S : TwoChartHomSystem) (f : GlobalQ S) (l : LocalLift S f),
      (∃ δ : S.homK₀₁.Carrier,
        IsObstructionCocycle S l δ ∧
        (∀ δ', IsObstructionCocycle S l δ' → δ' = δ)) ∧
      (∀ (l' : LocalLift S f) (δ δ' : S.homK₀₁.Carrier),
        IsObstructionCocycle S l δ → IsObstructionCocycle S l' δ' →
        IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ'))) ∧
      (∀ δ : S.homK₀₁.Carrier, IsObstructionCocycle S l δ →
        ((∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S δ))) ∧
    -- Part 2: Negative answer on fixed M = P^1_K, X = {0}, E_M = O_{P^1}
    (∀ K : FieldData,
      (∃ l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K),
        ∃ δ : (p1TrivialBundleSystem K).homK₀₁.Carrier,
          IsObstructionCocycle (p1TrivialBundleSystem K) l δ ∧
          ¬ IsCechCoboundary (p1TrivialBundleSystem K) δ) ∧
      (¬ ∃ g : GlobalI (p1TrivialBundleSystem K),
          IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g)) ∧
    -- Part 3: Positive resolutions keeping X = {0} fixed (shrinking M -> A^1_K or re-extending E_M)
    (∀ K : FieldData,
      (∃ l₀ : (p1TrivialBundleSystem K).homI₀.Carrier,
        (p1TrivialBundleSystem K).π₀.toFun l₀ = K.one) ∧
      (∃ g : GlobalI (p1TwistedBundleSystem K),
        IsGlobalLift (p1TwistedBundleSystem K) (p1TwistedEvalMorph K) g)) ∧
    -- Part 4: Concrete non-LCI singular affine witness Spec K[x,y]/(x^2, xy, y^2) -> A^2_K
    (∀ K : FieldData,
      (∀ u v : BivPoly K, InFatIdeal u → InFatIdeal v →
        ¬ ∀ (w₁ w₂ w₃ : K.Carrier),
            ∃ (a b : K.Carrier),
              K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)) = w₁ ∧
              K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)) = w₂ ∧
              K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)) = w₃) ∧
      (∀ p₁ p₂ p₃ : BivPoly K,
        InFatIdeal (fatGlobalLift p₁ p₂ p₃) ∧
        fatProj (fatGlobalLift p₁ p₂ p₃) = fatConormalMap p₁ p₂ p₃) ∧
      (∀ q : FatConormal K,
        ∃ p₁ p₂ p₃ : BivPoly K, fatConormalMap p₁ p₂ p₃ = q)) := by
  sorry

end OMA.S_mo_6799
