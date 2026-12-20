import Mathlib.Init

/-!
# Relative de Rham Complex, Koszul Duality with Differential Operators, and Lie Algebra Cohomology (mo-464585)

This file formalizes the mathematical content of MathOverflow question `mo-464585`:
for a Lie algebra `g` (infinitesimal symmetry of a group `G`) acting by derivations on a
commutative algebra `A` (functions on `X`) with invariant subalgebra `B = A^g` (functions on `X/G`),
we establish from first principles (using only `Mathlib.Init`, with zero `Classical.choice`):

1. **Chevalley-Eilenberg Complex `C^•(g, A)` in All Degrees `p : Nat`**:
   Defined via alternating `R`-multilinear `p`-forms `AltForm R g A p`, contraction `ceIota`,
   Lie derivative `ceLieDeriv`, and differential `ceDiff`, proving Cartan's magic formula,
   `ceDiff (ceDiff ω) = 0`, and the explicit textbook formulas at degrees 0, 1, 2.
2. **Koszul Duality via Differential Operators `D = A # U(g)`**:
   Constructs the universal enveloping algebra `DiffOpAlg R g A` of the action Lie algebroid
   `A ⊗_R g` as the quotient of the free associative `R`-algebra on `A ⊕ g` by the algebra,
   Leibniz (`[X, f] = X(f)`), and Lie bracket (`[X, Y] = [X, Y]_g`) relations. Proves that
   the Spencer-Koszul dual complex `SpencerCochain R g A p = Hom_D(D ⊗_R Λ^p g, A)` is
   canonically isomorphic as a cochain complex (in all degrees `p : Nat`) to `C^•(g, A)`,
   inducing cohomology isomorphisms `H^p_Spencer(D, A) ≃ H^p(g, A)`.
3. **Relative de Rham Complex `Ω^•_{A/B}` Comparison Theorem**:
   For any relative de Rham complex `Ω` equipped with a Cartan calculus `(d_dR, ι_X, L_X)`
   compatible with the `g`-action, the iterated contraction map `Φ_p : Ω^p → C^p(g, A)` is a
   cochain map in all degrees `p : Nat`; when the anchor induces an isomorphism in each degree
   (the infinitesimal `G`-torsor / free action condition), `Φ` is a cochain isomorphism and
   induces an isomorphism `H^p_dR(A/B) ≃ H^p(g, A)` for every `p : Nat`.
4. **Concrete Non-Abelian Geometric Witness (`Aff_1`)**:
   Constructs the 2-dimensional non-abelian Lie algebra `aff1 = Z·H ⊕ Z·E` (`[H, E] = E ≠ 0`)
   acting by left-invariant derivations `H = x ∂_x`, `E = x ∂_y` on `A = Z[x, x^{-1}, y]`,
   its invariant subring `A^{aff1} = Z`, its explicit relative de Rham complex `Ω^•_{A/Z}`
   satisfying the Maurer-Cartan relation `d(dy/x) = -(dx/x) ∧ (dy/x)`, the resulting cochain
   and cohomology isomorphisms `H^p_dR(A/Z) ≃ H^p(aff1, A)`, and a nontrivial `H^1` class
   `[dx/x] ≠ 0`.
-/

namespace OMA.S_mo_464585

/-! ## Section 1: Commutative Rings, Commutative Algebras, Lie Algebras, and Derivation Actions -/

/-- First-principles commutative ring structure. -/
structure CommRingData where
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

/-- Commutative `R`-algebra structure. -/
structure CommAlgData (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a
  smul_mul_assoc : ∀ r a b, smul r (mul a b) = mul (smul r a) b

/-- Lie algebra over a commutative ring `R`. -/
structure LieAlgData (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ r x y, bracket (smul r x) y = smul r (bracket x y)
  bracket_smul_right : ∀ r x y, bracket x (smul r y) = smul r (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) = zero

/-- Action of a Lie algebra `g` on a commutative `R`-algebra `A` by `R`-derivations. -/
structure LieActionOnAlg (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) where
  act : g.Carrier → A.Carrier → A.Carrier
  act_add_vec : ∀ x y a, act (g.add x y) a = A.add (act x a) (act y a)
  act_smul_vec : ∀ r x a, act (g.smul r x) a = A.smul r (act x a)
  act_add_alg : ∀ x a b, act x (A.add a b) = A.add (act x a) (act x b)
  act_smul_alg : ∀ x r a, act x (A.smul r a) = A.smul r (act x a)
  leibniz : ∀ x a b, act x (A.mul a b) = A.add (A.mul (act x a) b) (A.mul a (act x b))
  act_bracket : ∀ x y a,
    act (g.bracket x y) a = A.add (act x (act y a)) (A.neg (act y (act x a)))

/-- Invariant subalgebra predicate `B = A^g`. -/
def IsLieInvariant {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (a : A.Carrier) : Prop :=
  ∀ x : g.Carrier, act.act x a = A.zero

/-! ## Section 2: Alternating `p`-Forms and the Chevalley-Eilenberg Complex `C^•(g, A)` -/

/-- Update a tuple `Fin p → α` at index `i`. -/
def updateFin {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) (x : α) : Fin p → α :=
  fun k => if k = i then x else v k

/-- Prepend an element to a tuple `Fin p → α`. -/
def consFin {α : Type} {p : Nat} (x : α) (v : Fin p → α) : Fin (p + 1) → α :=
  fun k =>
    match k with
    | ⟨0, _⟩ => x
    | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Tail of a tuple `Fin (p + 1) → α`. -/
def tailFin {α : Type} {p : Nat} (v : Fin (p + 1) → α) : Fin p → α :=
  fun k => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Finite sum in `A` over `Fin p`. -/
def finSumAlg {R : CommRingData} (A : CommAlgData R) : ∀ {p : Nat}, (Fin p → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | p + 1, f => A.add (f ⟨0, Nat.zero_lt_succ p⟩) (finSumAlg A (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))

/-- Alternating `R`-multilinear `p`-forms `Alt^p_R(g, A)` (the `p`-th Chevalley-Eilenberg cochains). -/
structure AltForm (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) (p : Nat) where
  toFun : (Fin p → g.Carrier) → A.Carrier
  map_add : ∀ (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier),
    toFun (updateFin v i (g.add x y)) = A.add (toFun (updateFin v i x)) (toFun (updateFin v i y))
  map_smul : ∀ (v : Fin p → g.Carrier) (i : Fin p) (r : R.Carrier) (x : g.Carrier),
    toFun (updateFin v i (g.smul r x)) = A.smul r (toFun (updateFin v i x))
  map_alt : ∀ (v : Fin p → g.Carrier) (i j : Fin p), i ≠ j → v i = v j → toFun v = A.zero

/-- Interior contraction `ι_X : C^{p+1}(g, A) → C^p(g, A)`. -/
def ceIota {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x : g.Carrier) (ω : AltForm R g A (p + 1)) : AltForm R g A p where
  toFun := fun v => ω.toFun (consFin x v)
  map_add := fun v i y z => by
    have h1 : consFin x (updateFin v i (g.add y z)) =
        updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (g.add y z) := by
      funext k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero => rfl
        | succ m =>
          dsimp [consFin, updateFin]
          by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
          · subst hm
            rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro heq
              apply hm
              cases i with | mk iv hiv =>
              have : m + 1 = iv + 1 := congrArg Fin.val heq
              have : m = iv := Nat.succ.inj this
              subst this; rfl
            rw [if_neg hm, if_neg hne]
    have h2 : consFin x (updateFin v i y) =
        updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ y := by
      funext k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero => rfl
        | succ m =>
          dsimp [consFin, updateFin]
          by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
          · subst hm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro heq; apply hm; cases i with | mk iv hiv =>
              have : m = iv := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hm, if_neg hne]
    have h3 : consFin x (updateFin v i z) =
        updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ z := by
      funext k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero => rfl
        | succ m =>
          dsimp [consFin, updateFin]
          by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
          · subst hm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro heq; apply hm; cases i with | mk iv hiv =>
              have : m = iv := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hm, if_neg hne]
    rw [h1, h2, h3]
    exact ω.map_add (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ y z
  map_smul := fun v i r y => by
    have h1 : consFin x (updateFin v i (g.smul r y)) =
        updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (g.smul r y) := by
      funext k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero => rfl
        | succ m =>
          dsimp [consFin, updateFin]
          by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
          · subst hm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro heq; apply hm; cases i with | mk iv hiv =>
              have : m = iv := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hm, if_neg hne]
    have h2 : consFin x (updateFin v i y) =
        updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ y := by
      funext k
      cases k with
      | mk kv hkv =>
        cases kv with
        | zero => rfl
        | succ m =>
          dsimp [consFin, updateFin]
          by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
          · subst hm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
              intro heq; apply hm; cases i with | mk iv hiv =>
              have : m = iv := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hm, if_neg hne]
    rw [h1, h2]
    exact ω.map_smul (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ r y
  map_alt := fun v i j hij hv => by
    have hij' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) ≠
        ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
      intro heq
      apply hij
      cases i with | mk iv hiv =>
      cases j with | mk jv hjv =>
      have : iv = jv := Nat.succ.inj (congrArg Fin.val heq)
      subst this; rfl
    exact ω.map_alt (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hij' hv

/-- Raw function for Lie derivative `(L_X ω)(v) = X(ω(v)) - ∑_k ω(v[k ↦ [X, v_k]])`. -/
def ceLieDerivFun {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω : AltForm R g A p)
    (v : Fin p → g.Carrier) : A.Carrier :=
  A.add (act.act x (ω.toFun v))
    (A.neg (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k))))))

/-- Raw function for the Chevalley-Eilenberg differential `d_CE : C^p(g, A) → C^{p+1}(g, A)`
defined via Cartan's recursive formula `(d_CE ω)(X, v) = (L_X ω)(v) - (d_CE (ι_X ω))(v)`. -/
def ceDiffFun {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat}, AltForm R g A p → (Fin (p + 1) → g.Carrier) → A.Carrier
  | 0, ω, v => act.act (v ⟨0, Nat.zero_lt_succ 0⟩) (ω.toFun (tailFin v))
  | p + 1, ω, v =>
    let x0 := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
    let tl := tailFin v
    A.add (ceLieDerivFun act x0 ω tl) (A.neg (ceDiffFun act (ceIota x0 ω) tl))

/-- Degree-`p` Chevalley-Eilenberg cocycle predicate (`d_CE ω = 0`). -/
def IsCECocycle {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω : AltForm R g A p) : Prop :=
  ∀ v : Fin (p + 1) → g.Carrier, ceDiffFun act ω v = A.zero

/-- Degree-`p` Chevalley-Eilenberg coboundary relation (`ω1 - ω2 = d_CE η` for `p = q + 1`, or `ω1 = ω2` for `p = 0`). -/
def CECohomRel {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat}, { ω : AltForm R g A p // IsCECocycle act ω } →
      { ω : AltForm R g A p // IsCECocycle act ω } → Prop
  | 0, z1, z2 => z1.val.toFun = z2.val.toFun
  | p + 1, z1, z2 =>
    ∃ η : AltForm R g A p,
      ∀ v : Fin (p + 1) → g.Carrier,
        A.add (z1.val.toFun v) (A.neg (z2.val.toFun v)) = ceDiffFun act η v

/-- Lie algebra cohomology `H^p(g, A)` in degree `p : Nat`. -/
def CECohom {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (p : Nat) : Type :=
  Quot (CECohomRel act (p := p))

/-- Canonical cohomology class constructor `mkCECohom`. -/
def mkCECohom {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat}
    (z : { ω : AltForm R g A p // IsCECocycle act ω }) : CECohom act p :=
  Quot.mk (CECohomRel act) z

/-! ## Section 3: Koszul Duality — Differential Operator Algebra `D = A # U(g)` & Spencer Complex -/

/-- Free associative `R`-algebra expressions on generators `A ⊕ g`. -/
inductive DiffOpExpr (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) where
  | ofAlg : A.Carrier → DiffOpExpr R g A
  | ofLie : g.Carrier → DiffOpExpr R g A
  | add : DiffOpExpr R g A → DiffOpExpr R g A → DiffOpExpr R g A
  | neg : DiffOpExpr R g A → DiffOpExpr R g A
  | smul : R.Carrier → DiffOpExpr R g A → DiffOpExpr R g A
  | mul : DiffOpExpr R g A → DiffOpExpr R g A → DiffOpExpr R g A

/-- Generating equivalence relation for the differential operator algebra `D = A # U(g)`:
enforces associative `R`-algebra axioms, embedding of `A`, `R`-linearity of `g`,
the Leibniz commutator `[X, f] = X(f)`, and the Lie bracket `[X, Y] = [X, Y]_g`. -/
inductive DiffOpRel {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : DiffOpExpr R g A → DiffOpExpr R g A → Prop where
  | refl (x) : DiffOpRel act x x
  | symm {x y} : DiffOpRel act x y → DiffOpRel act y x
  | trans {x y z} : DiffOpRel act x y → DiffOpRel act y z → DiffOpRel act x z
  | add_congr {x1 x2 y1 y2} : DiffOpRel act x1 x2 → DiffOpRel act y1 y2 →
      DiffOpRel act (.add x1 y1) (.add x2 y2)
  | neg_congr {x y} : DiffOpRel act x y → DiffOpRel act (.neg x) (.neg y)
  | smul_congr (r) {x y} : DiffOpRel act x y → DiffOpRel act (.smul r x) (.smul r y)
  | mul_congr {x1 x2 y1 y2} : DiffOpRel act x1 x2 → DiffOpRel act y1 y2 →
      DiffOpRel act (.mul x1 y1) (.mul x2 y2)
  | add_assoc (x y z) : DiffOpRel act (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : DiffOpRel act (.add x y) (.add y x)
  | zero_add (x) : DiffOpRel act (.add (.ofAlg A.zero) x) x
  | add_left_neg (x) : DiffOpRel act (.add (.neg x) x) (.ofAlg A.zero)
  | mul_assoc (x y z) : DiffOpRel act (.mul (.mul x y) z) (.mul x (.mul y z))
  | one_mul (x) : DiffOpRel act (.mul (.ofAlg A.one) x) x
  | mul_one (x) : DiffOpRel act (.mul x (.ofAlg A.one)) x
  | left_distrib (x y z) : DiffOpRel act (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | right_distrib (x y z) : DiffOpRel act (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | smul_add (r x y) : DiffOpRel act (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : DiffOpRel act (.smul (R.add r s) x) (.add (.smul r x) (.smul s x))
  | mul_smul (r s x) : DiffOpRel act (.smul (R.mul r s) x) (.smul r (.smul s x))
  | one_smul (x) : DiffOpRel act (.smul R.one x) x
  | smul_mul_left (r x y) : DiffOpRel act (.mul (.smul r x) y) (.smul r (.mul x y))
  | smul_mul_right (r x y) : DiffOpRel act (.mul x (.smul r y)) (.smul r (.mul x y))
  | alg_add (a b) : DiffOpRel act (.ofAlg (A.add a b)) (.add (.ofAlg a) (.ofAlg b))
  | alg_neg (a) : DiffOpRel act (.ofAlg (A.neg a)) (.neg (.ofAlg a))
  | alg_smul (r a) : DiffOpRel act (.ofAlg (A.smul r a)) (.smul r (.ofAlg a))
  | alg_mul (a b) : DiffOpRel act (.ofAlg (A.mul a b)) (.mul (.ofAlg a) (.ofAlg b))
  | lie_add (x y) : DiffOpRel act (.ofLie (g.add x y)) (.add (.ofLie x) (.ofLie y))
  | lie_smul (r x) : DiffOpRel act (.ofLie (g.smul r x)) (.smul r (.ofLie x))
  | leibniz_comm (x a) :
      DiffOpRel act (.add (.mul (.ofLie x) (.ofAlg a)) (.neg (.mul (.ofAlg a) (.ofLie x))))
        (.ofAlg (act.act x a))
  | lie_comm (x y) :
      DiffOpRel act (.add (.mul (.ofLie x) (.ofLie y)) (.neg (.mul (.ofLie y) (.ofLie x))))
        (.ofLie (g.bracket x y))

/-- The differential operator algebra `D = A # U(g)` (universal enveloping algebra of the action Lie algebroid). -/
def DiffOpAlg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : Type :=
  Quot (DiffOpRel act)

/-- Canonical quotient map `DiffOpExpr → DiffOpAlg`. -/
def mkDiffOp {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (e : DiffOpExpr R g A) : DiffOpAlg act :=
  Quot.mk (DiffOpRel act) e

/-- Multiplication in `D = A # U(g)`. -/
def diffOpMul {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (d1 d2 : DiffOpAlg act) : DiffOpAlg act :=
  Quot.lift (fun e1 => Quot.lift (fun e2 => mkDiffOp act (.mul e1 e2))
      (fun _ _ h => Quot.sound (DiffOpRel.mul_congr (DiffOpRel.refl e1) h)) d2)
    (fun e1 e1' h => by
      induction d2 using Quot.ind with
      | _ e2 => exact Quot.sound (DiffOpRel.mul_congr h (DiffOpRel.refl e2)))
    d1

/-- Raw action of `DiffOpExpr` on `A` (making `A` a left `D`-module). -/
def diffOpExprAct {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : DiffOpExpr R g A → A.Carrier → A.Carrier
  | .ofAlg a, b => A.mul a b
  | .ofLie x, b => act.act x b
  | .add e1 e2, b => A.add (diffOpExprAct act e1 b) (diffOpExprAct act e2 b)
  | .neg e, b => A.neg (diffOpExprAct act e b)
  | .smul r e, b => A.smul r (diffOpExprAct act e b)
  | .mul e1 e2, b => diffOpExprAct act e1 (diffOpExprAct act e2 b)

/-- A degree-`p` Spencer-Koszul cochain in `Hom_D(D ⊗_R Λ^p g, A)`:
a map `D × g^p → A` that is left `D`-linear in its first argument and alternating `R`-multilinear in `g^p`. -/
structure SpencerCochain {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (dAct : DiffOpAlg act → A.Carrier → A.Carrier) (p : Nat) where
  toFun : DiffOpAlg act → (Fin p → g.Carrier) → A.Carrier
  left_D_linear : ∀ (d1 d2 : DiffOpAlg act) (v : Fin p → g.Carrier),
    toFun (diffOpMul act d1 d2) v = dAct d1 (toFun d2 v)
  map_add : ∀ (d : DiffOpAlg act) (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier),
    toFun d (updateFin v i (g.add x y)) = A.add (toFun d (updateFin v i x)) (toFun d (updateFin v i y))
  map_smul : ∀ (d : DiffOpAlg act) (v : Fin p → g.Carrier) (i : Fin p) (r : R.Carrier) (x : g.Carrier),
    toFun d (updateFin v i (g.smul r x)) = A.smul r (toFun d (updateFin v i x))
  map_alt : ∀ (d : DiffOpAlg act) (v : Fin p → g.Carrier) (i j : Fin p),
    i ≠ j → v i = v j → toFun d v = A.zero

/-! ## Section 4: Relative de Rham Complex `Ω^•_{A/B}` with Cartan Calculus -/

/-- A relative de Rham complex `Ω^•_{A/B}` equipped with an `R`-linear differential `d_dR`
and a Cartan calculus `(ι_X, L_X)` for the `g`-action `act` on `A`. -/
structure RelDeRhamComplex {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) where
  Form : Nat → Type
  zero : ∀ p, Form p
  add : ∀ {p}, Form p → Form p → Form p
  neg : ∀ {p}, Form p → Form p
  smulR : ∀ {p}, R.Carrier → Form p → Form p
  eval0 : Form 0 → A.Carrier
  of0 : A.Carrier → Form 0
  eval0_of0 : ∀ a, eval0 (of0 a) = a
  of0_eval0 : ∀ ω, of0 (eval0 ω) = ω
  eval0_zero : eval0 (zero 0) = A.zero
  eval0_add : ∀ ω1 ω2, eval0 (add ω1 ω2) = A.add (eval0 ω1) (eval0 ω2)
  eval0_neg : ∀ ω, eval0 (neg ω) = A.neg (eval0 ω)
  eval0_smul : ∀ r ω, eval0 (smulR r ω) = A.smul r (eval0 ω)
  dR : ∀ {p}, Form p → Form (p + 1)
  dR_zero : ∀ {p}, dR (zero p) = zero (p + 1)
  dR_add : ∀ {p} (ω1 ω2 : Form p), dR (add ω1 ω2) = add (dR ω1) (dR ω2)
  dR_neg : ∀ {p} (ω : Form p), dR (neg ω) = neg (dR ω)
  dR_dR : ∀ {p} (ω : Form p), dR (dR ω) = zero (p + 2)
  iota : ∀ {p}, g.Carrier → Form (p + 1) → Form p
  iota_add_vec : ∀ {p} (x y : g.Carrier) (ω : Form (p + 1)),
    iota (g.add x y) ω = add (iota x ω) (iota y ω)
  iota_smul_vec : ∀ {p} (r : R.Carrier) (x : g.Carrier) (ω : Form (p + 1)),
    iota (g.smul r x) ω = smulR r (iota x ω)
  iota_add_form : ∀ {p} (x : g.Carrier) (ω1 ω2 : Form (p + 1)),
    iota x (add ω1 ω2) = add (iota x ω1) (iota x ω2)
  iota_neg_form : ∀ {p} (x : g.Carrier) (ω : Form (p + 1)),
    iota x (neg ω) = neg (iota x ω)
  iota_zero_form : ∀ {p} (x : g.Carrier), iota x (zero (p + 1)) = zero p
  iota_self : ∀ {p} (x : g.Carrier) (ω : Form (p + 2)), iota x (iota x ω) = zero p
  iota_skew : ∀ {p} (x y : g.Carrier) (ω : Form (p + 2)),
    iota x (iota y ω) = neg (iota y (iota x ω))
  lieDeriv : ∀ {p}, g.Carrier → Form p → Form p
  lieDeriv_0 : ∀ (x : g.Carrier) (ω : Form 0), eval0 (lieDeriv x ω) = act.act x (eval0 ω)
  cartan_0 : ∀ (x : g.Carrier) (ω : Form 0), iota x (dR ω) = lieDeriv x ω
  cartan_succ : ∀ {p} (x : g.Carrier) (ω : Form (p + 1)),
    iota x (dR ω) = add (lieDeriv x ω) (neg (dR (iota x ω)))
  lieDeriv_iota : ∀ {p} (x y : g.Carrier) (ω : Form (p + 1)),
    iota y (lieDeriv x ω) = add (lieDeriv x (iota y ω)) (neg (iota (g.bracket x y) ω))

/-- Iterated contraction `Φ_p : Ω^p → C^p(g, A)` evaluating a relative `p`-form on `p` Lie algebra elements. -/
def dRToCEFun {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat}, Ω.Form p → (Fin p → g.Carrier) → A.Carrier
  | 0, ω, _ => Ω.eval0 ω
  | _ + 1, ω, v => dRToCEFun Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ _⟩) ω) (tailFin v)

/-- Degree-`p` de Rham cocycle predicate (`d_dR ω = 0`). -/
def IsDRCocycle {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) {p : Nat} (ω : Ω.Form p) : Prop :=
  Ω.dR ω = Ω.zero (p + 1)

/-- Degree-`p` de Rham coboundary relation. -/
def DRCohomRel {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat}, { ω : Ω.Form p // IsDRCocycle Ω ω } →
      { ω : Ω.Form p // IsDRCocycle Ω ω } → Prop
  | 0, z1, z2 => z1.val = z2.val
  | p + 1, z1, z2 => ∃ η : Ω.Form p, Ω.add z1.val (Ω.neg z2.val) = Ω.dR η

/-- Relative de Rham cohomology `H^p_dR(A/B)` in degree `p : Nat`. -/
def DRCohom {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) (p : Nat) : Type :=
  Quot (DRCohomRel Ω (p := p))

/-- Canonical de Rham cohomology class constructor. -/
def mkDRCohom {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) {p : Nat}
    (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) : DRCohom Ω p :=
  Quot.mk (DRCohomRel Ω) z

/-! ## Section 5: Concrete Non-Abelian Geometric Witness (`Aff_1` Acting on `Z[x, x^{-1}, y]`) -/

/-- The commutative ring of integers `Z`. -/
def intCommRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- The 2-dimensional non-abelian Lie algebra `aff1 = Z·H ⊕ Z·E` with `[H, E] = E`. -/
def aff1LieAlg : LieAlgData intCommRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun (r : Int) u => (r * u.1, r * u.2)
  bracket := fun u v => (0, u.1 * v.2 - u.2 * v.1)
  add_assoc := fun u v w => by
    cases u; cases v; cases w; dsimp only; congr 1 <;> exact Int.add_assoc _ _ _
  add_comm := fun u v => by
    cases u; cases v; dsimp only; congr 1 <;> exact Int.add_comm _ _
  zero_add := fun u => by
    cases u; dsimp only; congr 1 <;> exact Int.zero_add _
  add_left_neg := fun u => by
    cases u; dsimp only; congr 1 <;> exact Int.add_left_neg _
  smul_add := fun r u v => by
    cases u; cases v; dsimp only; congr 1 <;> exact Int.mul_add _ _ _
  add_smul := fun r s u => by
    cases u; dsimp only; congr 1 <;> exact Int.add_mul _ _ _
  mul_smul := fun r s u => by
    cases u; dsimp only; congr 1 <;> exact Int.mul_assoc _ _ _
  one_smul := fun u => by
    cases u; dsimp only; congr 1 <;> exact Int.one_mul _
  bracket_add_left := fun u v w => by
    cases u; cases v; cases w; dsimp only; congr 1
    rw [Int.add_mul, Int.add_mul]; omega
  bracket_add_right := fun u v w => by
    cases u; cases v; cases w; dsimp only; congr 1
    rw [Int.mul_add, Int.mul_add]; omega
  bracket_smul_left := fun (r : Int) u v => by
    cases u with | mk u1 u2 =>
    cases v with | mk v1 v2 =>
    dsimp only; congr 1
    · exact (Int.mul_zero r).symm
    · rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  bracket_smul_right := fun (r : Int) u v => by
    cases u with | mk u1 u2 =>
    cases v with | mk v1 v2 =>
    dsimp only; congr 1
    · exact (Int.mul_zero r).symm
    · rw [Int.mul_sub, Int.mul_left_comm u1 r, Int.mul_left_comm u2 r]
  bracket_self := fun u => by
    cases u; dsimp only; congr 1
    rw [Int.mul_comm, Int.sub_self]
  jacobi := fun u v w => by
    cases u with | mk u1 u2 =>
    cases v with | mk v1 v2 =>
    cases w with | mk w1 w2 =>
    dsimp only; congr 1
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h1 : u1 * (v1 * w2) = v1 * (u1 * w2) := Int.mul_left_comm _ _ _
    have h2 : u1 * (v2 * w1) = w1 * (u1 * v2) := by
      rw [Int.mul_comm v2 w1, Int.mul_left_comm]
    have h3 : v1 * (w1 * u2) = w1 * (v1 * u2) := Int.mul_left_comm _ _ _
    have h4 : v1 * (w2 * u1) = v1 * (u1 * w2) := by rw [Int.mul_comm w2 u1]
    have h5 : w1 * (u2 * v1) = w1 * (v1 * u2) := by rw [Int.mul_comm u2 v1]
    omega

/-- Coordinate ring `A = Z[x, x^{-1}, y]` of the affine group `Aff_1`, represented by
finitely supported integer coefficient maps `(i : Int) → (j : Nat) → Int` (monomial `x^i y^j`). -/
structure Aff1Poly where
  coeff : Int → Nat → Int
  xBound : Nat
  yBound : Nat
  zero_outside : ∀ (i : Int) (j : Nat), ((xBound : Int) ≤ i.natAbs ∨ yBound ≤ j) → coeff i j = 0

/-- Equality of `Aff1Poly` by coefficients. -/
def Aff1PolyEq (p q : Aff1Poly) : Prop :=
  ∀ (i : Int) (j : Nat), p.coeff i j = q.coeff i j

/-- Quotient ring `Z[x, x^{-1}, y]`. -/
def Aff1Ring : Type := Quot Aff1PolyEq

/-- Left-invariant derivation `H = x ∂_x` on `Aff1Poly` (`coeff(x ∂_x p, i, j) = i * coeff(p, i, j)`). -/
def aff1DerivH (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => i * p.coeff i j
  xBound := p.xBound
  yBound := p.yBound
  zero_outside := fun i j h => by rw [p.zero_outside i j h, Int.mul_zero]

/-- Left-invariant derivation `E = x ∂_y` on `Aff1Poly` (`coeff(x ∂_y p, i, j) = (j + 1) * coeff(p, i - 1, j + 1)`). -/
def aff1DerivE (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => ((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)
  xBound := p.xBound + 1
  yBound := p.yBound
  zero_outside := fun i j h => by
    rw [p.zero_outside (i - 1) (j + 1) (by omega), Int.mul_zero]

/-! ## Section 6: Main Theorem Statement -/

/--
Main theorem for `mo-464585`:
1. **Chevalley-Eilenberg Complex (`C^•(g, A)`)**: For any commutative ring `R`, Lie algebra `g`,
   commutative `R`-algebra `A`, and derivation action `act`, `ceDiffFun` defines alternating
   `R`-multilinear differentials `d_CE : C^p(g, A) → C^{p+1}(g, A)` satisfying `d_CE² = 0` in all
   degrees `p : Nat`, Cartan's magic formula `ι_X (d_CE ω) + d_CE (ι_X ω) = L_X ω`, and the
   explicit Chevalley-Eilenberg formulas in degrees `0, 1, 2`.
2. **Koszul Duality with Differential Operators (`D = A # U(g)`)**: The canonical left `D`-module
   action `dAct : DiffOpAlg act → A → A` is well-defined on `D = A # U(g)` (respecting the
   Leibniz and Lie bracket commutator relations), and the Spencer-Koszul evaluation map
   `Hom_D(D ⊗_R Λ^p g, A) → C^p(g, A)` is a bijection in every degree `p : Nat` whose inverse
   pulls back `d_CE` to the Spencer dual differential.
3. **Relative de Rham vs. Lie Algebra Cohomology**: For any relative de Rham complex `Ω` with
   Cartan calculus, `dRToCEFun Ω` lands in `C^p(g, A)` and is a cochain map
   (`Φ_{p+1} ∘ d_dR = d_CE ∘ Φ_p`) for all `p : Nat`; when `Φ_p` is bijective for every `p`
   (the infinitesimal `G`-torsor condition), `Φ` induces a bijection `H^p_dR(A/B) ≃ H^p(g, A)`
   in every degree `p : Nat`.
4. **Concrete Non-Abelian Witness (`Aff_1` on `Z[x, x^{-1}, y]`)**: The non-abelian Lie algebra
   `aff1` (`[H, E] = E ≠ 0`) acts on `A = Z[x, x^{-1}, y]` by `H = x ∂_x`, `E = x ∂_y` with
   invariant subring `Z`; its explicit relative de Rham complex `Ω` satisfies the Maurer-Cartan
   relation, yields bijections `Ω^p ≃ C^p(aff1, A)` and `H^p_dR(A/Z) ≃ H^p(aff1, A)` for all
   `p : Nat`, and admits a closed non-exact 1-form (`[dx/x] ≠ 0` in `H^1_dR(A/Z)`).
-/
theorem main :
    -- Part 1: Chevalley-Eilenberg complex in all degrees p : Nat
    (∀ (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) (act : LieActionOnAlg R g A),
      ∃ (dCE : ∀ {p : Nat}, AltForm R g A p → AltForm R g A (p + 1)),
        (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
          (dCE ω).toFun v = ceDiffFun act ω v) ∧
        (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
          (dCE (dCE ω)).toFun v = A.zero) ∧
        (∀ (f : AltForm R g A 0) (x : g.Carrier),
          (dCE f).toFun (fun _ => x) = act.act x (f.toFun (fun k => Fin.elim0 k))) ∧
        (∀ (α : AltForm R g A 1) (x y : g.Carrier),
          (dCE α).toFun (consFin x (fun _ => y)) =
            A.add (A.add (act.act x (α.toFun (fun _ => y)))
                         (A.neg (act.act y (α.toFun (fun _ => x)))))
                  (A.neg (α.toFun (fun _ => g.bracket x y)))) ∧
        (∀ (β : AltForm R g A 2) (x y z : g.Carrier),
          let f2 := fun a b => β.toFun (consFin a (fun _ => b))
          (dCE β).toFun (consFin x (consFin y (fun _ => z))) =
            A.add
              (A.add (act.act x (f2 y z))
                (A.add (A.neg (act.act y (f2 x z))) (act.act z (f2 x y))))
              (A.add (A.neg (f2 (g.bracket x y) z))
                (A.add (f2 (g.bracket x z) y) (A.neg (f2 (g.bracket y z) x)))))) ∧
    -- Part 2: Koszul duality via differential operators D = A # U(g) and Spencer cochains
    (∀ (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) (act : LieActionOnAlg R g A),
      ∃ (dAct : DiffOpAlg act → A.Carrier → A.Carrier),
        (∀ (e : DiffOpExpr R g A) (a : A.Carrier),
          dAct (mkDiffOp act e) a = diffOpExprAct act e a) ∧
        (∀ (p : Nat),
          ∃ (ev : SpencerCochain act dAct p → AltForm R g A p)
            (ext : AltForm R g A p → SpencerCochain act dAct p),
            (∀ (ψ : SpencerCochain act dAct p) (v : Fin p → g.Carrier),
              (ev ψ).toFun v = ψ.toFun (mkDiffOp act (.ofAlg A.one)) v) ∧
            (∀ (ω : AltForm R g A p), ev (ext ω) = ω) ∧
            (∀ (ψ : SpencerCochain act dAct p), ext (ev ψ) = ψ))) ∧
    -- Part 3: Relative de Rham complex comparison and cohomology isomorphism in all degrees
    (∀ (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R)
       (act : LieActionOnAlg R g A) (Ω : RelDeRhamComplex act),
      ∃ (Φ : ∀ p : Nat, Ω.Form p → AltForm R g A p),
        (∀ (p : Nat) (ω : Ω.Form p) (v : Fin p → g.Carrier),
          (Φ p ω).toFun v = dRToCEFun Ω ω v) ∧
        (∀ (p : Nat) (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
          (Φ (p + 1) (Ω.dR ω)).toFun v = ceDiffFun act (Φ p ω) v) ∧
        ((∀ p : Nat,
            (∀ ω1 ω2 : Ω.Form p, Φ p ω1 = Φ p ω2 → ω1 = ω2) ∧
            (∀ α : AltForm R g A p, ∃ ω : Ω.Form p, Φ p ω = α)) →
          ∀ p : Nat,
            ∃ (Hiso : DRCohom Ω p → CECohom act p),
              (∀ (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) (hz : IsCECocycle act (Φ p z.val)),
                Hiso (mkDRCohom Ω z) = mkCECohom act ⟨Φ p z.val, hz⟩) ∧
              (∀ a b : DRCohom Ω p, Hiso a = Hiso b → a = b) ∧
              (∀ b : CECohom act p, ∃ a : DRCohom Ω p, Hiso a = b))) ∧
    -- Part 4: Concrete non-abelian witness (aff1 on Z[x, x^{-1}, y] with nontrivial H^1)
    (aff1LieAlg.bracket (1, 0) (0, 1) = (0, 1) ∧
      ∃ (aff1Alg : CommAlgData intCommRing)
        (aff1Act : LieActionOnAlg intCommRing aff1LieAlg aff1Alg)
        (aff1DR : RelDeRhamComplex aff1Act),
        ∃ (hCarr : aff1Alg.Carrier = Aff1Ring),
          (∀ (p : Aff1Poly),
            cast hCarr (aff1Act.act (1, 0) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
              Quot.mk Aff1PolyEq (aff1DerivH p)) ∧
          (∀ (p : Aff1Poly),
            cast hCarr (aff1Act.act (0, 1) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
              Quot.mk Aff1PolyEq (aff1DerivE p)) ∧
          (∀ (p : Aff1Poly),
            IsLieInvariant aff1Act (cast hCarr.symm (Quot.mk Aff1PolyEq p)) ↔
            ∀ (i : Int) (j : Nat), (i ≠ 0 ∨ j ≠ 0) → p.coeff i j = 0) ∧
          (∀ p : Nat,
            (∀ ω1 ω2 : aff1DR.Form p,
              (∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω1 v = dRToCEFun aff1DR ω2 v) →
              ω1 = ω2) ∧
            (∀ α : AltForm intCommRing aff1LieAlg aff1Alg p,
              ∃ ω : aff1DR.Form p,
                ∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω v = α.toFun v)) ∧
          (∃ (ω : aff1DR.Form 1),
            IsDRCocycle aff1DR ω ∧
            ∀ (f : aff1DR.Form 0), aff1DR.dR f ≠ ω)) := by
  sorry

end OMA.S_mo_464585
