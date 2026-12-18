import Mathlib.Init

/-!
# MathOverflow 410652: Relation between pushforward by diagonal morphism and higher direct image functors

Source: https://mathoverflow.net/questions/410652
Title: Relation between push forward by diagonal morphism and higher direct image functors

For a morphism `f : X -> Y` of schemes with diagonal `Delta_f : X -> X x_Y X`, locally on an
affine base `Y = Spec(R)` with a 2-open affine covering `X = U_0 u U_1`, the pullback of the
product open `U_0 x_Y U_1` along `Delta_f` is `U_0 n U_1`, so the diagonal pushforward sections
`((Delta_f)_* F)(U_0 x_Y U_1)` coincide with `F(U_0 n U_1)`.

This file formalizes from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
1. The canonical 4-term Mayer-Vietoris / Cech-diagonal exact sequence
     `0 -> f_* F -> F(U_0) (+) F(U_1) -> ((Delta_f)_* F)(U_0 x_Y U_1) -> H^1_Cech(U, F) -> 0`
   for any `TwoCoverGluing` over any commutative ring `R`, together with the direct
   finite-generation (coherence) equivalence between `((Delta_f)_* F)(U_0 x_Y U_1)` and
   `R^1 f_* F` whenever `F(U_0)` and `F(U_1)` are finitely generated `R`-modules.
2. The quasi-compact quasi-separated (qcqs) generalization via a general `MayerVietorisSystem`:
   when `U_0, U_1` are acyclic (`H^q(U_0 u_disj U_1) = 0` for all `q >= 1`), the connecting
   homomorphism yields an `R`-module isomorphism `H^q(U_0 n U_1) ~= H^{q+1}(X)` for every
   `q >= 1` (i.e., `R^q (Delta_f)_* F ~= R^{q+1} f_* F`, preserving finite generation).
3. Concrete non-separated witness (affine line with doubled origin `A^1_double -> A^1` over `Z[t]`):
   `M_0 = M_1 = Z[t]` are finitely generated, while both `((Delta_f)_* O_X)(U_0 x_Y U_1) = Z[t, t^-1]`
   and `R^1 f_* O_X(Y) = Z[t, t^-1] / Z[t]` fail to be finitely generated over `Z[t]`.
4. Concrete qcqs non-separated witness (affine plane with doubled origin `A^2_double -> A^2`
   over `Z[x, y]`): by Hartogs' lemma `H^0(A^2 \ {0}, O) ~= Z[x, y]`, so both
   `((Delta_f)_* O_X)(U_0 x_Y U_1)` and `R^1 f_* O_X(Y) = 0` are finitely generated over `Z[x, y]`,
   while the non-separatedness obstruction shifts to degree 1 in
   `R^1 (Delta_f)_* O_X(U_0 x_Y U_1) ~= R^2 f_* O_X(Y) = H^1(A^2 \ {0}, O)`, which is NOT
   finitely generated over `Z[x, y]`.
-/

namespace OMA.S_mo_410652

/-! ## Section 1: Commutative Rings, Modules, Exactness, and Finite Generation -/

/-- A commutative ring with 1 from first principles. -/
structure CommRingData : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure ModData (R : CommRingData) : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  add_neg : ∀ x : Carrier, add x (neg x) = zero
  smul_add : ∀ (r : R.Carrier) (x y : Carrier), smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ (r s : R.Carrier) (x : Carrier), smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ (r s : R.Carrier) (x : Carrier), smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x : Carrier, smul R.one x = x

/-- An `R`-module homomorphism `M -> N`. -/
structure ModHom {R : CommRingData} (M N : ModData R) : Type where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y : M.Carrier, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ (r : R.Carrier) (x : M.Carrier), toFun (M.smul r x) = N.smul r (toFun x)

/-- Finite `R`-linear combination `sum_{i < n} c_i * g_i` in a module `M`. -/
def finLinComb (R : CommRingData) (M : ModData R) :
    (n : Nat) → (Fin n → R.Carrier) → (Fin n → M.Carrier) → M.Carrier
  | 0, _, _ => M.zero
  | n + 1, c, g =>
    M.add (M.smul (c ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩))
      (finLinComb R M n (fun i => c i.succ) (fun i => g i.succ))

/-- Finite generation predicate for an `R`-module `M`. -/
def ModData.IsFG (R : CommRingData) (M : ModData R) : Prop :=
  ∃ (n : Nat) (g : Fin n → M.Carrier),
    ∀ m : M.Carrier, ∃ c : Fin n → R.Carrier, m = finLinComb R M n c g

/-! ## Section 2: 2-Open Cover Gluing, Diagonal Pushforward, and Cech `H^1` -/

/-- Gluing data of a quasi-coherent sheaf `F` on a 2-open cover `X = U_0 u U_1` over `Y = Spec(R)`.
Here `M0 = F(U_0)`, `M1 = F(U_1)`, and `M01 = F(U_0 n U_1) = ((Delta_f)_* F)(U_0 x_Y U_1)` with
restriction homomorphisms `rho0 : M0 -> M01` and `rho1 : M1 -> M01`. -/
structure TwoCoverGluing (R : CommRingData) : Type 1 where
  M0 : ModData R
  M1 : ModData R
  M01 : ModData R
  rho0 : ModHom M0 M01
  rho1 : ModHom M1 M01

/-- Cech 0-differential `delta^0 : M0 (+) M1 -> M01`, `(m0, m1) |-> rho0(m0) - rho1(m1)`. -/
def cechDiff0 {R : CommRingData} (G : TwoCoverGluing R) (p : G.M0.Carrier × G.M1.Carrier) :
    G.M01.Carrier :=
  G.M01.add (G.rho0.toFun p.1) (G.M01.neg (G.rho1.toFun p.2))

/-- Global sections `f_* F = {(m0, m1) in M0 x M1 | rho0(m0) = rho1(m1)}`. -/
def GlobalSections {R : CommRingData} (G : TwoCoverGluing R) : Type :=
  { p : G.M0.Carrier × G.M1.Carrier // G.rho0.toFun p.1 = G.rho1.toFun p.2 }

/-- Canonical `R`-module structure on global sections `f_* F`. -/
def globalSectionsMod {R : CommRingData} (G : TwoCoverGluing R) : ModData R where
  Carrier := GlobalSections G
  zero := ⟨(G.M0.zero, G.M1.zero), by
    have hz : ∀ (M N : ModData R) (φ : ModHom M N), φ.toFun M.zero = N.zero := fun M N φ => by
      have h1 : N.add (φ.toFun M.zero) (φ.toFun M.zero) = N.add (φ.toFun M.zero) N.zero := by
        rw [← φ.map_add, M.zero_add, N.add_comm (φ.toFun M.zero) N.zero, N.zero_add]
      have h2 := congrArg (fun t => N.add t (N.neg (φ.toFun M.zero))) h1
      rw [N.add_comm (N.add _ _), ← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add,
          N.add_comm (N.add _ _), ← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add] at h2
      exact h2
    rw [hz G.M0 G.M01 G.rho0, hz G.M1 G.M01 G.rho1]⟩
  add x y := ⟨(G.M0.add x.1.1 y.1.1, G.M1.add x.1.2 y.1.2), by
    rw [G.rho0.map_add, G.rho1.map_add, x.2, y.2]⟩
  neg x := ⟨(G.M0.neg x.1.1, G.M1.neg x.1.2), by
    have hneg : ∀ (M N : ModData R) (φ : ModHom M N) (m : M.Carrier),
        φ.toFun (M.neg m) = N.neg (φ.toFun m) := fun M N φ m => by
      have hz : φ.toFun M.zero = N.zero := by
        have h1 : N.add (φ.toFun M.zero) (φ.toFun M.zero) = N.add (φ.toFun M.zero) N.zero := by
          rw [← φ.map_add, M.zero_add, N.add_comm (φ.toFun M.zero) N.zero, N.zero_add]
        have h2 := congrArg (fun t => N.add t (N.neg (φ.toFun M.zero))) h1
        rw [N.add_comm (N.add _ _), ← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add,
            N.add_comm (N.add _ _), ← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add] at h2
        exact h2
      have h1 : N.add (φ.toFun m) (φ.toFun (M.neg m)) = N.zero := by
        rw [← φ.map_add, M.add_neg, hz]
      have h2 := congrArg (fun t => N.add (N.neg (φ.toFun m)) t) h1
      rw [← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add,
          N.add_comm (N.neg _), N.zero_add] at h2
      exact h2
    rw [hneg G.M0 G.M01 G.rho0, hneg G.M1 G.M01 G.rho1, x.2]⟩
  smul r x := ⟨(G.M0.smul r x.1.1, G.M1.smul r x.1.2), by
    rw [G.rho0.map_smul, G.rho1.map_smul, x.2]⟩
  add_assoc x y z := Subtype.ext (Prod.ext (G.M0.add_assoc x.1.1 y.1.1 z.1.1) (G.M1.add_assoc x.1.2 y.1.2 z.1.2))
  add_comm x y := Subtype.ext (Prod.ext (G.M0.add_comm x.1.1 y.1.1) (G.M1.add_comm x.1.2 y.1.2))
  zero_add x := Subtype.ext (Prod.ext (G.M0.zero_add x.1.1) (G.M1.zero_add x.1.2))
  add_neg x := Subtype.ext (Prod.ext (G.M0.add_neg x.1.1) (G.M1.add_neg x.1.2))
  smul_add r x y := Subtype.ext (Prod.ext (G.M0.smul_add r x.1.1 y.1.1) (G.M1.smul_add r x.1.2 y.1.2))
  add_smul r s x := Subtype.ext (Prod.ext (G.M0.add_smul r s x.1.1) (G.M1.add_smul r s x.1.2))
  mul_smul r s x := Subtype.ext (Prod.ext (G.M0.mul_smul r s x.1.1) (G.M1.mul_smul r s x.1.2))
  one_smul x := Subtype.ext (Prod.ext (G.M0.one_smul x.1.1) (G.M1.one_smul x.1.2))

/-- Congruence relation on `M01` modulo `im(delta^0)`. -/
def cechH1Rel {R : CommRingData} (G : TwoCoverGluing R) (x y : G.M01.Carrier) : Prop :=
  ∃ p : G.M0.Carrier × G.M1.Carrier, G.M01.add x (G.M01.neg y) = cechDiff0 G p

/-- First Cech cohomology `H^1_Cech(U, F) = M01 / im(delta^0)` as a quotient type. -/
def CechH1 {R : CommRingData} (G : TwoCoverGluing R) : Type :=
  Quot (cechH1Rel G)

/-- Quotient projection `M01 -> H^1_Cech(U, F)`. -/
def cechH1Proj {R : CommRingData} (G : TwoCoverGluing R) (x : G.M01.Carrier) : CechH1 G :=
  Quot.mk (cechH1Rel G) x

/-- Canonical `R`-module structure on `H^1_Cech(U, F) = M01 / im(delta^0)`. -/
def cechH1Mod {R : CommRingData} (G : TwoCoverGluing R) : ModData R :=
  let hneg_add : ∀ x y : G.M01.Carrier,
      G.M01.neg (G.M01.add x y) = G.M01.add (G.M01.neg x) (G.M01.neg y) := fun x y => by
    have h : G.M01.add (G.M01.add x y) (G.M01.add (G.M01.neg x) (G.M01.neg y)) = G.M01.zero := by
      rw [G.M01.add_assoc, ← G.M01.add_assoc y, G.M01.add_comm y (G.M01.neg x),
          G.M01.add_assoc (G.M01.neg x), G.M01.add_neg,
          G.M01.add_comm (G.M01.neg x) G.M01.zero, G.M01.zero_add, G.M01.add_neg]
    have h2 := congrArg (fun t => G.M01.add (G.M01.neg (G.M01.add x y)) t) h
    rw [← G.M01.add_assoc, G.M01.add_comm (G.M01.neg (G.M01.add x y)) (G.M01.add x y),
        G.M01.add_neg, G.M01.zero_add,
        G.M01.add_comm (G.M01.neg (G.M01.add x y)) G.M01.zero, G.M01.zero_add] at h2
    exact h2.symm
  { Carrier := CechH1 G
    zero := cechH1Proj G G.M01.zero
    add :=
      Quot.lift
        (fun x => Quot.lift
          (fun y => cechH1Proj G (G.M01.add x y))
          (fun y1 y2 ⟨p, hp⟩ => Quot.sound ⟨p, by
            rw [hneg_add x y2, G.M01.add_assoc, ← G.M01.add_assoc y1,
                G.M01.add_comm y1 (G.M01.neg x), G.M01.add_assoc (G.M01.neg x),
                ← G.M01.add_assoc x (G.M01.neg x), G.M01.add_neg, G.M01.zero_add, hp]⟩))
        (fun x1 x2 ⟨p, hp⟩ => funext fun q => Quot.inductionOn q fun y => Quot.sound ⟨p, by
          rw [hneg_add x2 y, G.M01.add_assoc, ← G.M01.add_assoc y,
              G.M01.add_comm y (G.M01.neg x2), G.M01.add_assoc (G.M01.neg x2),
              G.M01.add_neg, G.M01.add_comm (G.M01.neg x2) G.M01.zero, G.M01.zero_add, hp]⟩)
    neg :=
      Quot.lift (fun x => cechH1Proj G (G.M01.neg x))
        (fun x1 x2 ⟨p, hp⟩ => Quot.sound ⟨(G.M0.neg p.1, G.M1.neg p.2), by
          have hdiff_add : ∀ a b : G.M0.Carrier × G.M1.Carrier,
              cechDiff0 G (G.M0.add a.1 b.1, G.M1.add a.2 b.2) =
              G.M01.add (cechDiff0 G a) (cechDiff0 G b) := fun a b => by
            dsimp only [cechDiff0]
            rw [G.rho0.map_add, G.rho1.map_add, hneg_add,
                G.M01.add_assoc, ← G.M01.add_assoc (G.rho0.toFun b.1),
                G.M01.add_comm (G.rho0.toFun b.1) (G.M01.neg (G.rho1.toFun a.2)),
                G.M01.add_assoc (G.M01.neg (G.rho1.toFun a.2)), ← G.M01.add_assoc]
          have h0 : cechDiff0 G (G.M0.zero, G.M1.zero) = G.M01.zero := by
            have hz : ∀ (M : ModData R) (φ : ModHom M G.M01), φ.toFun M.zero = G.M01.zero := fun M φ => by
              have h1 : G.M01.add (φ.toFun M.zero) (φ.toFun M.zero) = G.M01.add (φ.toFun M.zero) G.M01.zero := by
                rw [← φ.map_add, M.zero_add, G.M01.add_comm (φ.toFun M.zero), G.M01.zero_add]
              have h2 := congrArg (fun t => G.M01.add t (G.M01.neg (φ.toFun M.zero))) h1
              rw [G.M01.add_comm (G.M01.add _ _), ← G.M01.add_assoc, G.M01.add_comm (G.M01.neg _),
                  G.M01.add_neg, G.M01.zero_add, G.M01.add_comm (G.M01.add _ _), ← G.M01.add_assoc,
                  G.M01.add_comm (G.M01.neg _), G.M01.add_neg, G.M01.zero_add] at h2
              exact h2
            dsimp only [cechDiff0]
            rw [hz G.M0 G.rho0, hz G.M1 G.rho1, G.M01.zero_add]
            have hnz := G.M01.add_neg G.M01.zero; rw [G.M01.zero_add] at hnz; exact hnz
          have hsum : G.M01.add (cechDiff0 G p) (cechDiff0 G (G.M0.neg p.1, G.M1.neg p.2)) = G.M01.zero := by
            rw [← hdiff_add, G.M0.add_neg, G.M1.add_neg, h0]
          have h2 := congrArg (fun t => G.M01.add (G.M01.neg (cechDiff0 G p)) t) hsum
          rw [← G.M01.add_assoc, G.M01.add_comm (G.M01.neg (cechDiff0 G p)), G.M01.add_neg,
              G.M01.zero_add, G.M01.add_comm (G.M01.neg (cechDiff0 G p)) G.M01.zero,
              G.M01.zero_add] at h2
          rw [← hneg_add x1 (G.M01.neg x2), hp, h2]⟩)
    smul := fun r =>
      Quot.lift (fun x => cechH1Proj G (G.M01.smul r x))
        (fun x1 x2 ⟨p, hp⟩ => Quot.sound ⟨(G.M0.smul r p.1, G.M1.smul r p.2), by
          have hsmul_neg : ∀ m : G.M01.Carrier, G.M01.smul r (G.M01.neg m) = G.M01.neg (G.M01.smul r m) := fun m => by
            have h0 : G.M01.smul r G.M01.zero = G.M01.zero := by
              have h1 : G.M01.add (G.M01.smul r G.M01.zero) (G.M01.smul r G.M01.zero) =
                        G.M01.add (G.M01.smul r G.M01.zero) G.M01.zero := by
                rw [← G.M01.smul_add, G.M01.zero_add, G.M01.add_comm (G.M01.smul r G.M01.zero), G.M01.zero_add]
              have h2 := congrArg (fun t => G.M01.add t (G.M01.neg (G.M01.smul r G.M01.zero))) h1
              rw [G.M01.add_comm (G.M01.add _ _), ← G.M01.add_assoc, G.M01.add_comm (G.M01.neg _),
                  G.M01.add_neg, G.M01.zero_add, G.M01.add_comm (G.M01.add _ _), ← G.M01.add_assoc,
                  G.M01.add_comm (G.M01.neg _), G.M01.add_neg, G.M01.zero_add] at h2
              exact h2
            have h1 : G.M01.add (G.M01.smul r m) (G.M01.smul r (G.M01.neg m)) = G.M01.zero := by
              rw [← G.M01.smul_add, G.M01.add_neg, h0]
            have h2 := congrArg (fun t => G.M01.add (G.M01.neg (G.M01.smul r m)) t) h1
            rw [← G.M01.add_assoc, G.M01.add_comm (G.M01.neg _), G.M01.add_neg, G.M01.zero_add,
                G.M01.add_comm (G.M01.neg _), G.M01.zero_add] at h2
            exact h2
          rw [← hsmul_neg x2, ← G.M01.smul_add, hp]
          dsimp only [cechDiff0]
          rw [G.rho0.map_smul, G.rho1.map_smul, G.M01.smul_add, hsmul_neg]⟩)
    add_assoc := fun a b c =>
      Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
        congrArg (cechH1Proj G) (G.M01.add_assoc x y z)
    add_comm := fun a b =>
      Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        congrArg (cechH1Proj G) (G.M01.add_comm x y)
    zero_add := fun a =>
      Quot.inductionOn a fun x => congrArg (cechH1Proj G) (G.M01.zero_add x)
    add_neg := fun a =>
      Quot.inductionOn a fun x => congrArg (cechH1Proj G) (G.M01.add_neg x)
    smul_add := fun r a b =>
      Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        congrArg (cechH1Proj G) (G.M01.smul_add r x y)
    add_smul := fun r s a =>
      Quot.inductionOn a fun x => congrArg (cechH1Proj G) (G.M01.add_smul r s x)
    mul_smul := fun r s a =>
      Quot.inductionOn a fun x => congrArg (cechH1Proj G) (G.M01.mul_smul r s x)
    one_smul := fun a =>
      Quot.inductionOn a fun x => congrArg (cechH1Proj G) (G.M01.one_smul x) }

/-! ## Section 3: qcqs Mayer-Vietoris Long Exact Sequence (`R^q (Delta_f)_* ~= R^{q+1} f_*`) -/

/-- A Mayer-Vietoris long exact sequence of `R`-modules for a 2-open cover `X = U_0 u U_1`:
`total q = H^q(X, F)`, `cover q = H^q(U_0, F) (+) H^q(U_1, F)`, and
`inter q = H^q(U_0 n U_1, F) = (R^q (Delta_f)_* F)(U_0 x_Y U_1)`. -/
structure MayerVietorisSystem (R : CommRingData) : Type 1 where
  total : Nat → ModData R
  cover : Nat → ModData R
  inter : Nat → ModData R
  jMap : ∀ q : Nat, ModHom (total q) (cover q)
  rMap : ∀ q : Nat, ModHom (cover q) (inter q)
  delta : ∀ q : Nat, ModHom (inter q) (total (q + 1))
  exact_inter : ∀ (q : Nat) (x : (inter q).Carrier),
    (delta q).toFun x = (total (q + 1)).zero ↔ ∃ y : (cover q).Carrier, (rMap q).toFun y = x
  exact_total : ∀ (q : Nat) (z : (total (q + 1)).Carrier),
    (jMap (q + 1)).toFun z = (cover (q + 1)).zero ↔ ∃ x : (inter q).Carrier, (delta q).toFun x = z

/-! ## Section 4: Concrete Witness 1 — Affine Line with Doubled Origin (`Z[t]`, `Z[t, t^-1]`) -/

/-- Finite sum of `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def finSumNat (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => finSumNat k f + f k

/-- Coefficient of `t^k` in a monomial list `L : List (Nat x Int)`. -/
def poly1Coeff : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (a, c) :: rest, k => (if a = k then c else 0) + poly1Coeff rest k

/-- Equivalence of monomial lists by identical coefficients. -/
def poly1Rel (L1 L2 : List (Nat × Int)) : Prop :=
  ∀ k : Nat, poly1Coeff L1 k = poly1Coeff L2 k

/-- Polynomial ring `Z[t]` as a quotient of monomial lists. -/
def Poly1 : Type := Quot poly1Rel

/-- Strict upper degree bound of a monomial list. -/
def poly1Bound : List (Nat × Int) → Nat
  | [] => 0
  | (a, _) :: rest => max (a + 1) (poly1Bound rest)

/-- Raw convolution of a monomial list `L` against an integer function `g : Int -> Int`. -/
def poly1ActRaw (L : List (Nat × Int)) (g : Int → Int) (k : Int) : Int :=
  match L with
  | [] => 0
  | (a, c) :: rest => c * g (k - (a : Int)) + poly1ActRaw rest g k

/-- Raw polynomial multiplication on monomial lists. -/
def poly1MulRaw : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], _ => []
  | (a, c) :: rest, L2 =>
    L2.map (fun p => (a + p.1, c * p.2)) ++ poly1MulRaw rest L2

/-- The polynomial ring `Z[t]` as a `CommRingData`. -/
def poly1Ring : CommRingData :=
  let hsum0 : ∀ (n : Nat) (f : Nat → Int), (∀ i < n, f i = 0) → finSumNat n f = 0 := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ k ih =>
      dsimp only [finSumNat]
      rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]; rfl
  let hsum_add : ∀ (n : Nat) (f g : Nat → Int),
      finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih]; omega
  let hsum_delta : ∀ (n a : Nat) (v : Int), a < n →
      finSumNat n (fun i => if a = i then v else 0) = v := by
    intro n a v ha
    induction n with
    | zero => omega
    | succ k ih =>
      dsimp only [finSumNat]
      exact if heq : a = k then by
        subst heq
        have h0 := hsum0 a (fun i => if a = i then v else 0) (fun i hi => by
          have hne : a ≠ i := by omega
          exact if_neg hne)
        rw [h0, if_pos rfl, Int.zero_add]
      else by
        rw [if_neg heq, Int.add_zero]
        exact ih (by omega)
  let hact_eq : ∀ (L : List (Nat × Int)) (g : Int → Int) (k : Int) (M : Nat),
      poly1Bound L ≤ M →
      poly1ActRaw L g k = finSumNat M (fun a => poly1Coeff L a * g (k - (a : Int))) := by
    intro L g k M hM
    induction L with
    | nil =>
      dsimp only [poly1ActRaw]
      symm
      exact hsum0 M _ (fun _ _ => by dsimp only [poly1Coeff]; omega)
    | cons hd tl ih =>
      rcases hd with ⟨a, c⟩
      dsimp only [poly1Bound] at hM
      have ha : a < M := by omega
      dsimp only [poly1ActRaw]
      rw [ih (by omega)]
      have hsplit : finSumNat M (fun i => poly1Coeff ((a, c) :: tl) i * g (k - (i : Int))) =
          finSumNat M (fun i => (if a = i then c * g (k - (a : Int)) else 0) +
                                poly1Coeff tl i * g (k - (i : Int))) := by
        congr 1; funext i
        dsimp only [poly1Coeff]
        rw [Int.add_mul]
        exact if h : a = i then by subst h; rw [if_pos rfl, if_pos rfl]
        else by rw [if_neg h, if_neg h, Int.zero_mul]
      rw [hsplit, hsum_add, hsum_delta M a (c * g (k - (a : Int))) ha]
  let happ : ∀ (L1 L2 : List (Nat × Int)) (k : Nat),
      poly1Coeff (L1 ++ L2) k = poly1Coeff L1 k + poly1Coeff L2 k := by
    intro L1 L2 k
    induction L1 with
    | nil => dsimp only [List.nil_append, poly1Coeff]; omega
    | cons hd tl ih => rcases hd with ⟨a, c⟩; dsimp only [List.cons_append, poly1Coeff]; rw [ih]; omega
  let hmul_raw : ∀ (L1 L2 : List (Nat × Int)) (k : Nat),
      poly1Coeff (poly1MulRaw L1 L2) k =
      poly1ActRaw L1 (fun j => if j < 0 then 0 else poly1Coeff L2 j.toNat) (k : Int) := by
    intro L1 L2 k
    induction L1 with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, c⟩
      dsimp only [poly1MulRaw, poly1ActRaw]
      rw [happ, ih]
      have hmap : ∀ (M : List (Nat × Int)),
          poly1Coeff (M.map (fun p => (a + p.1, c * p.2))) k =
          c * (if (k : Int) - (a : Int) < 0 then 0 else poly1Coeff M ((k : Int) - (a : Int)).toNat) := by
        intro M
        induction M with
        | nil =>
          dsimp only [List.map, poly1Coeff]
          exact if h : (k : Int) - (a : Int) < 0 then by rw [if_pos h, Int.mul_zero]
          else by rw [if_neg h, Int.mul_zero]
        | cons m ms ihm =>
          rcases m with ⟨b, d⟩
          dsimp only [List.map, poly1Coeff]
          rw [ihm]
          exact if hlt : (k : Int) - (a : Int) < 0 then by
            have hne : a + b ≠ k := by omega
            rw [if_pos hlt, if_pos hlt, if_neg hne, Int.zero_add, Int.mul_zero]
          else by
            rw [if_neg hlt, if_neg hlt, Int.mul_add]
            have hiff : (a + b = k) ↔ (b = ((k : Int) - (a : Int)).toNat) := by omega
            exact if hab : a + b = k then by
              rw [if_pos hab, if_pos (hiff.mp hab)]
            else by
              have hb : b ≠ ((k : Int) - (a : Int)).toNat := fun h => hab (hiff.mpr h)
              rw [if_neg hab, if_neg hb, Int.mul_zero]
      rw [hmap L2]
  let hneg_map : ∀ (M : List (Nat × Int)) (k : Nat),
      poly1Coeff (M.map (fun p => (p.1, -p.2))) k = - poly1Coeff M k := by
    intro M k
    induction M with
    | nil => rfl
    | cons m ms ihm =>
      rcases m with ⟨a, c⟩
      dsimp only [List.map, poly1Coeff]; rw [ihm]
      exact if h : a = k then by rw [if_pos h, if_pos h]; omega
      else by rw [if_neg h, if_neg h]; omega
  { Carrier := Poly1
    zero := Quot.mk poly1Rel []
    one := Quot.mk poly1Rel [(0, 1)]
    add :=
      Quot.lift
        (fun L1 => Quot.lift (fun L2 => Quot.mk poly1Rel (L1 ++ L2))
          (fun A B hAB => Quot.sound fun k => by rw [happ, happ, hAB k]))
        (fun A B hAB => funext fun q => Quot.inductionOn q fun L2 => Quot.sound fun k => by
          rw [happ, happ, hAB k])
    neg :=
      Quot.lift (fun L => Quot.mk poly1Rel (L.map (fun p => (p.1, -p.2))))
        (fun A B hAB => Quot.sound fun k => by rw [hneg_map, hneg_map, hAB k])
    mul :=
      Quot.lift
        (fun L1 => Quot.lift (fun L2 => Quot.mk poly1Rel (poly1MulRaw L1 L2))
          (fun A B hAB => Quot.sound fun k => by
            rw [hmul_raw, hmul_raw,
                hact_eq L1 _ (k : Int) (poly1Bound L1) (Nat.le_refl _),
                hact_eq L1 _ (k : Int) (poly1Bound L1) (Nat.le_refl _)]
            congr 1; funext a
            exact if h : (k : Int) - (a : Int) < 0 then by rw [if_pos h, if_pos h]
            else by rw [if_neg h, if_neg h, hAB]))
        (fun A B hAB => funext fun q => Quot.inductionOn q fun L2 => Quot.sound fun k => by
          let M := max (poly1Bound A) (poly1Bound B)
          rw [hmul_raw, hmul_raw,
              hact_eq A _ (k : Int) M (Nat.le_max_left _ _),
              hact_eq B _ (k : Int) M (Nat.le_max_right _ _)]
          congr 1; funext a; rw [hAB a])
    add_assoc := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun k => by rw [happ, happ, happ, happ]; omega
    add_comm := fun a b =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B =>
        Quot.sound fun k => by rw [happ, happ]; omega
    zero_add := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun k => by
        rw [happ]; dsimp only [poly1Coeff]; omega
    add_neg := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun k => by
        rw [happ, hneg_map]; dsimp only [poly1Coeff]; omega
    mul_assoc := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun k => by
          induction A with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨r, cr⟩
            dsimp only [poly1MulRaw]
            have hdist : ∀ (U V : List (Nat × Int)),
                poly1Coeff (poly1MulRaw (U ++ V) C) k =
                poly1Coeff (poly1MulRaw U C) k + poly1Coeff (poly1MulRaw V C) k := by
              intro U V; induction U with
              | nil => dsimp only [List.nil_append, poly1MulRaw, poly1Coeff]; omega
              | cons u us ihu =>
                dsimp only [List.cons_append, poly1MulRaw]
                rw [happ, happ, ihu]; omega
            rw [hdist, happ, ih]
            congr 1
            have hshift : ∀ (Y : List (Nat × Int)),
                poly1Coeff (poly1MulRaw (Y.map (fun p => (r + p.1, cr * p.2))) C) k =
                poly1Coeff ((poly1MulRaw Y C).map (fun p => (r + p.1, cr * p.2))) k := by
              intro Y; induction Y with
              | nil => rfl
              | cons y ys ihy =>
                rcases y with ⟨s, cs⟩
                dsimp only [List.map, poly1MulRaw]
                rw [List.map_append, happ, happ, ihy]
                congr 1
                have hmap2 : ∀ (Z : List (Nat × Int)),
                    poly1Coeff (Z.map (fun p => (r + s + p.1, cr * cs * p.2))) k =
                    poly1Coeff ((Z.map (fun p => (s + p.1, cs * p.2))).map (fun p => (r + p.1, cr * p.2))) k := by
                  intro Z; induction Z with
                  | nil => rfl
                  | cons z zs ihz =>
                    rcases z with ⟨t, ct⟩
                    dsimp only [List.map, poly1Coeff]
                    rw [ihz, Nat.add_assoc, Int.mul_assoc]
                exact hmap2 C
            exact hshift B
    mul_comm := fun a b =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B =>
        Quot.sound fun k => by
          induction A with
          | nil =>
            dsimp only [poly1MulRaw, poly1Coeff]
            induction B with
            | nil => rfl
            | cons b bs ihb => dsimp only [poly1MulRaw, List.map, List.nil_append]; exact ihb
          | cons hd tl ih =>
            rcases hd with ⟨r, cr⟩
            dsimp only [poly1MulRaw]
            rw [happ, ih]
            have hright : ∀ (Y : List (Nat × Int)),
                poly1Coeff (poly1MulRaw Y ((r, cr) :: tl)) k =
                poly1Coeff (Y.map (fun p => (r + p.1, cr * p.2))) k + poly1Coeff (poly1MulRaw Y tl) k := by
              intro Y; induction Y with
              | nil => dsimp only [poly1MulRaw, List.map, poly1Coeff]; omega
              | cons y ys ihy =>
                rcases y with ⟨s, cs⟩
                dsimp only [poly1MulRaw, List.map, List.cons_append, poly1Coeff]
                rw [happ, happ, ihy, Nat.add_comm s r, Int.mul_comm cs cr]; omega
            rw [hright B]
    one_mul := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun k => by
        dsimp only [poly1MulRaw]; rw [List.append_nil]
        induction A with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨r, cr⟩
          dsimp only [List.map, poly1Coeff]; rw [ih, Nat.zero_add, Int.one_mul]
    left_distrib := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun k => by
          induction A with
          | nil => dsimp only [poly1MulRaw, List.nil_append]
          | cons hd tl ih =>
            rcases hd with ⟨r, cr⟩
            dsimp only [poly1MulRaw]
            rw [List.map_append, happ, happ, happ, happ, happ, ih, happ]; omega }

/-- Laurent polynomial `f : Z[t, t^-1]` as a finitely supported function `Int -> Int`. -/
def Laurent1 : Type :=
  { f : Int → Int // ∃ N : Nat, ∀ k : Int, N ≤ k.natAbs → f k = 0 }

/-- `Z[t]`-module structure on `Z[t, t^-1]`. -/
def laurent1Mod : ModData poly1Ring :=
  let hsum0 : ∀ (n : Nat) (f : Nat → Int), (∀ i < n, f i = 0) → finSumNat n f = 0 := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]; rfl
  let hsum_add : ∀ (n : Nat) (f g : Nat → Int),
      finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih]; omega
  let hsum_delta : ∀ (n a : Nat) (v : Int), a < n →
      finSumNat n (fun i => if a = i then v else 0) = v := by
    intro n a v ha
    induction n with
    | zero => omega
    | succ k ih =>
      dsimp only [finSumNat]
      exact if heq : a = k then by
        subst heq
        have h0 := hsum0 a (fun i => if a = i then v else 0) (fun i hi => if_neg (by omega))
        rw [h0, if_pos rfl, Int.zero_add]
      else by
        rw [if_neg heq, Int.add_zero]; exact ih (by omega)
  let hact_eq : ∀ (L : List (Nat × Int)) (g : Int → Int) (k : Int) (M : Nat),
      poly1Bound L ≤ M →
      poly1ActRaw L g k = finSumNat M (fun a => poly1Coeff L a * g (k - (a : Int))) := by
    intro L g k M hM
    induction L with
    | nil =>
      dsimp only [poly1ActRaw]; symm
      exact hsum0 M _ (fun _ _ => by dsimp only [poly1Coeff]; omega)
    | cons hd tl ih =>
      rcases hd with ⟨a, c⟩
      dsimp only [poly1Bound] at hM
      have ha : a < M := by omega
      dsimp only [poly1ActRaw]; rw [ih (by omega)]
      have hsplit : finSumNat M (fun i => poly1Coeff ((a, c) :: tl) i * g (k - (i : Int))) =
          finSumNat M (fun i => (if a = i then c * g (k - (a : Int)) else 0) +
                                poly1Coeff tl i * g (k - (i : Int))) := by
        congr 1; funext i; dsimp only [poly1Coeff]; rw [Int.add_mul]
        exact if h : a = i then by subst h; rw [if_pos rfl, if_pos rfl]
        else by rw [if_neg h, if_neg h, Int.zero_mul]
      rw [hsplit, hsum_add, hsum_delta M a (c * g (k - (a : Int))) ha]
  { Carrier := Laurent1
    zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
    add := fun f g => ⟨fun k => f.1 k + g.1 k, by
      rcases f.2 with ⟨Nf, hNf⟩; rcases g.2 with ⟨Ng, hNg⟩
      exact ⟨max Nf Ng, fun k hk => by
        dsimp only; rw [hNf k (by omega), hNg k (by omega)]; rfl⟩⟩
    neg := fun f => ⟨fun k => - f.1 k, by
      rcases f.2 with ⟨Nf, hNf⟩
      exact ⟨Nf, fun k hk => by dsimp only; rw [hNf k hk]; rfl⟩⟩
    smul := fun p g =>
      ⟨Quot.lift
        (fun L => fun k => poly1ActRaw L g.1 k)
        (fun A B hAB => funext fun k => by
          let M := max (poly1Bound A) (poly1Bound B)
          rw [hact_eq A g.1 k M (Nat.le_max_left _ _),
              hact_eq B g.1 k M (Nat.le_max_right _ _)]
          congr 1; funext a; rw [hAB a]) p,
       Quot.inductionOn p fun L => by
        rcases g.2 with ⟨Ng, hNg⟩
        refine ⟨poly1Bound L + Ng, fun k hk => ?_⟩
        change poly1ActRaw L g.1 k = 0
        induction L with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a, c⟩
          dsimp only [poly1Bound] at hk
          dsimp only [poly1ActRaw]
          have hka : Ng ≤ (k - (a : Int)).natAbs := by omega
          rw [hNg (k - (a : Int)) hka, Int.mul_zero, Int.zero_add]
          exact ih (by omega)⟩
    add_assoc := fun f g h => Subtype.ext (funext fun k => Int.add_assoc (f.1 k) (g.1 k) (h.1 k))
    add_comm := fun f g => Subtype.ext (funext fun k => Int.add_comm (f.1 k) (g.1 k))
    zero_add := fun f => Subtype.ext (funext fun k => Int.zero_add (f.1 k))
    add_neg := fun f => Subtype.ext (funext fun k => Int.add_right_neg (f.1 k))
    smul_add := fun p f g => Quot.inductionOn p fun L => Subtype.ext (funext fun k => by
      change poly1ActRaw L (fun j => f.1 j + g.1 j) k = poly1ActRaw L f.1 k + poly1ActRaw L g.1 k
      induction L with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨a, c⟩; dsimp only [poly1ActRaw]; rw [ih, Int.mul_add]; omega)
    add_smul := fun p q f => Quot.inductionOn p fun A => Quot.inductionOn q fun B => Subtype.ext (funext fun k => by
      change poly1ActRaw (A ++ B) f.1 k = poly1ActRaw A f.1 k + poly1ActRaw B f.1 k
      induction A with
      | nil => dsimp only [List.nil_append, poly1ActRaw]; omega
      | cons hd tl ih => rcases hd with ⟨a, c⟩; dsimp only [List.cons_append, poly1ActRaw]; rw [ih]; omega)
    mul_smul := fun p q f => Quot.inductionOn p fun A => Quot.inductionOn q fun B => Subtype.ext (funext fun k => by
      change poly1ActRaw (poly1MulRaw A B) f.1 k = poly1ActRaw A (fun j => poly1ActRaw B f.1 j) k
      induction A with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨a, c⟩
        dsimp only [poly1MulRaw, poly1ActRaw]
        have happ : ∀ (U V : List (Nat × Int)),
            poly1ActRaw (U ++ V) f.1 k = poly1ActRaw U f.1 k + poly1ActRaw V f.1 k := by
          intro U V; induction U with
          | nil => dsimp only [List.nil_append, poly1ActRaw]; omega
          | cons u us ihu => rcases u with ⟨x, cx⟩; dsimp only [List.cons_append, poly1ActRaw]; rw [ihu]; omega
        rw [happ, ih]
        congr 1
        clear ih
        induction B with
        | nil => dsimp only [List.map, poly1ActRaw]; omega
        | cons b bs ihb =>
          rcases b with ⟨d, cd⟩
          dsimp only [List.map, poly1ActRaw]
          rw [ihb, Int.mul_add, Int.mul_assoc]
          have hsub : k - ((a + d : Nat) : Int) = k - (a : Int) - (d : Int) := by omega
          rw [hsub])
    one_smul := fun f => Subtype.ext (funext fun k => by
      change 1 * f.1 (k - (0 : Int)) + 0 = f.1 k
      have hsub : k - (0 : Int) = k := by omega
      rw [hsub, Int.one_mul, Int.add_zero]) }

/-- Submodule `Z[t] <= Z[t, t^-1]` of elements supported on nonnegative exponents. -/
def poly1SubMod : ModData poly1Ring where
  Carrier := { f : Laurent1 // ∀ k : Int, k < 0 → f.1 k = 0 }
  zero := ⟨laurent1Mod.zero, fun _ _ => rfl⟩
  add f g := ⟨laurent1Mod.add f.1 g.1, fun k hk => by
    change f.1.1 k + g.1.1 k = 0; rw [f.2 k hk, g.2 k hk]; rfl⟩
  neg f := ⟨laurent1Mod.neg f.1, fun k hk => by
    change - f.1.1 k = 0; rw [f.2 k hk]; rfl⟩
  smul p f := ⟨laurent1Mod.smul p f.1, Quot.inductionOn p fun L k hk => by
    change poly1ActRaw L f.1.1 k = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, c⟩
      dsimp only [poly1ActRaw]
      rw [f.2 (k - (a : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]⟩
  add_assoc x y z := Subtype.ext (laurent1Mod.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (laurent1Mod.add_comm x.1 y.1)
  zero_add x := Subtype.ext (laurent1Mod.zero_add x.1)
  add_neg x := Subtype.ext (laurent1Mod.add_neg x.1)
  smul_add r x y := Subtype.ext (laurent1Mod.smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (laurent1Mod.add_smul r s x.1)
  mul_smul r s x := Subtype.ext (laurent1Mod.mul_smul r s x.1)
  one_smul x := Subtype.ext (laurent1Mod.one_smul x.1)

/-- Inclusion `Z[t] -> Z[t, t^-1]`. -/
def poly1Incl : ModHom poly1SubMod laurent1Mod where
  toFun f := f.1
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- The affine line with doubled origin `f : A^1_double -> A^1 = Spec(Z[t])`:
`M_0 = M_1 = Z[t]`, `M_01 = ((Delta_f)_* O_X)(U_0 x_Y U_1) = Z[t, t^-1]`. -/
def doubledLineGluing : TwoCoverGluing poly1Ring where
  M0 := poly1SubMod
  M1 := poly1SubMod
  M01 := laurent1Mod
  rho0 := poly1Incl
  rho1 := poly1Incl

/-! ## Section 5: Concrete Witness 2 — Affine Plane with Doubled Origin (`Z[x, y]`, `A^2 \ {0}`) -/

/-- Coefficient of `x^i y^j` in a 2-variable monomial list. -/
def poly2Coeff : List (Nat × Nat × Int) → Nat → Nat → Int
  | [], _, _ => 0
  | (a, b, c) :: rest, i, j => (if a = i ∧ b = j then c else 0) + poly2Coeff rest i j

/-- Equivalence of 2-variable monomial lists by identical coefficients. -/
def poly2Rel (L1 L2 : List (Nat × Nat × Int)) : Prop :=
  ∀ i j : Nat, poly2Coeff L1 i j = poly2Coeff L2 i j

/-- Polynomial ring `Z[x, y]` as a quotient of 2-variable monomial lists. -/
def Poly2 : Type := Quot poly2Rel

/-- Strict upper degree bound on both variables for a 2-variable monomial list. -/
def poly2Bound : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (a, b, _) :: rest => max (max (a + 1) (b + 1)) (poly2Bound rest)

/-- Raw convolution of a 2-variable monomial list `L` against `g : Int -> Int -> Int`. -/
def poly2ActRaw (L : List (Nat × Nat × Int)) (g : Int → Int → Int) (i j : Int) : Int :=
  match L with
  | [] => 0
  | (a, b, c) :: rest => c * g (i - (a : Int)) (j - (b : Int)) + poly2ActRaw rest g i j

/-- Raw 2-variable polynomial multiplication. -/
def poly2MulRaw : List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], _ => []
  | (a, b, c) :: rest, L2 =>
    L2.map (fun p => (a + p.1, b + p.2.1, c * p.2.2)) ++ poly2MulRaw rest L2

/-- The 2-variable polynomial ring `Z[x, y]` as a `CommRingData`. -/
def poly2Ring : CommRingData :=
  let hsum0 : ∀ (n : Nat) (f : Nat → Int), (∀ i < n, f i = 0) → finSumNat n f = 0 := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]; rfl
  let hsum_add : ∀ (n : Nat) (f g : Nat → Int),
      finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih]; omega
  let hsum_delta : ∀ (n a : Nat) (v : Int), a < n →
      finSumNat n (fun i => if a = i then v else 0) = v := by
    intro n a v ha
    induction n with
    | zero => omega
    | succ k ih =>
      dsimp only [finSumNat]
      exact if heq : a = k then by
        subst heq
        have h0 := hsum0 a (fun i => if a = i then v else 0) (fun i hi => if_neg (by omega))
        rw [h0, if_pos rfl, Int.zero_add]
      else by
        rw [if_neg heq, Int.add_zero]; exact ih (by omega)
  let hact_eq : ∀ (L : List (Nat × Nat × Int)) (g : Int → Int → Int) (i j : Int) (M : Nat),
      poly2Bound L ≤ M →
      poly2ActRaw L g i j =
      finSumNat M (fun a => finSumNat M (fun b => poly2Coeff L a b * g (i - (a : Int)) (j - (b : Int)))) := by
    intro L g i j M hM
    induction L with
    | nil =>
      dsimp only [poly2ActRaw]; symm
      exact hsum0 M _ (fun _ _ => hsum0 M _ (fun _ _ => by dsimp only [poly2Coeff]; omega))
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2Bound] at hM
      have ha : a < M := by omega
      have hb : b < M := by omega
      dsimp only [poly2ActRaw]; rw [ih (by omega)]
      have hsplit :
          finSumNat M (fun u => finSumNat M (fun v =>
            poly2Coeff ((a, b, c) :: tl) u v * g (i - (u : Int)) (j - (v : Int)))) =
          finSumNat M (fun u =>
            (if a = u then c * g (i - (a : Int)) (j - (b : Int)) else 0) +
            finSumNat M (fun v => poly2Coeff tl u v * g (i - (u : Int)) (j - (v : Int)))) := by
        congr 1; funext u
        have hinner :
            finSumNat M (fun v => poly2Coeff ((a, b, c) :: tl) u v * g (i - (u : Int)) (j - (v : Int))) =
            finSumNat M (fun v =>
              (if b = v then (if a = u then c * g (i - (a : Int)) (j - (b : Int)) else 0) else 0) +
              poly2Coeff tl u v * g (i - (u : Int)) (j - (v : Int))) := by
          congr 1; funext v; dsimp only [poly2Coeff]; rw [Int.add_mul]
          exact if hau : a = u then by
            subst hau
            exact if hbv : b = v then by
              subst hbv; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl]
            else by
              have hne : ¬(a = a ∧ b = v) := fun h => hbv h.2
              rw [if_neg hne, if_neg hbv, Int.zero_mul]
          else by
            have hne : ¬(a = u ∧ b = v) := fun h => hau h.1
            exact if hbv : b = v then by
              rw [if_neg hne, if_pos hbv, if_neg hau, Int.zero_mul]
            else by
              rw [if_neg hne, if_neg hbv, Int.zero_mul]
        rw [hinner, hsum_add, hsum_delta M b _ hb]
      rw [hsplit, hsum_add, hsum_delta M a (c * g (i - (a : Int)) (j - (b : Int))) ha]
  let happ : ∀ (L1 L2 : List (Nat × Nat × Int)) (i j : Nat),
      poly2Coeff (L1 ++ L2) i j = poly2Coeff L1 i j + poly2Coeff L2 i j := by
    intro L1 L2 i j
    induction L1 with
    | nil => dsimp only [List.nil_append, poly2Coeff]; omega
    | cons hd tl ih => rcases hd with ⟨a, b, c⟩; dsimp only [List.cons_append, poly2Coeff]; rw [ih]; omega
  let hmul_raw : ∀ (L1 L2 : List (Nat × Nat × Int)) (i j : Nat),
      poly2Coeff (poly2MulRaw L1 L2) i j =
      poly2ActRaw L1 (fun u v => if u < 0 ∨ v < 0 then 0 else poly2Coeff L2 u.toNat v.toNat) (i : Int) (j : Int) := by
    intro L1 L2 i j
    induction L1 with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2MulRaw, poly2ActRaw]
      rw [happ, ih]
      have hmap : ∀ (M : List (Nat × Nat × Int)),
          poly2Coeff (M.map (fun p => (a + p.1, b + p.2.1, c * p.2.2))) i j =
          c * (if (i : Int) - (a : Int) < 0 ∨ (j : Int) - (b : Int) < 0 then 0
               else poly2Coeff M ((i : Int) - (a : Int)).toNat ((j : Int) - (b : Int)).toNat) := by
        intro M
        induction M with
        | nil =>
          dsimp only [List.map, poly2Coeff]
          exact if h : (i : Int) - (a : Int) < 0 ∨ (j : Int) - (b : Int) < 0 then by rw [if_pos h, Int.mul_zero]
          else by rw [if_neg h, Int.mul_zero]
        | cons m ms ihm =>
          rcases m with ⟨u, v, d⟩
          dsimp only [List.map, poly2Coeff]
          rw [ihm]
          exact if hlt : (i : Int) - (a : Int) < 0 ∨ (j : Int) - (b : Int) < 0 then by
            have hne : ¬(a + u = i ∧ b + v = j) := by omega
            rw [if_pos hlt, if_pos hlt, if_neg hne, Int.zero_add, Int.mul_zero]
          else by
            rw [if_neg hlt, if_neg hlt, Int.mul_add]
            have hiff : (a + u = i ∧ b + v = j) ↔
                (u = ((i : Int) - (a : Int)).toNat ∧ v = ((j : Int) - (b : Int)).toNat) := by omega
            exact if hab : a + u = i ∧ b + v = j then by
              rw [if_pos hab, if_pos (hiff.mp hab)]
            else by
              have huv : ¬(u = ((i : Int) - (a : Int)).toNat ∧ v = ((j : Int) - (b : Int)).toNat) :=
                fun h => hab (hiff.mpr h)
              rw [if_neg hab, if_neg huv, Int.mul_zero]
      rw [hmap L2]
  let hneg_map : ∀ (M : List (Nat × Nat × Int)) (i j : Nat),
      poly2Coeff (M.map (fun p => (p.1, p.2.1, -p.2.2))) i j = - poly2Coeff M i j := by
    intro M i j
    induction M with
    | nil => rfl
    | cons m ms ihm =>
      rcases m with ⟨a, b, c⟩
      dsimp only [List.map, poly2Coeff]; rw [ihm]
      exact if h : a = i ∧ b = j then by rw [if_pos h, if_pos h]; omega
      else by rw [if_neg h, if_neg h]; omega
  { Carrier := Poly2
    zero := Quot.mk poly2Rel []
    one := Quot.mk poly2Rel [(0, 0, 1)]
    add :=
      Quot.lift
        (fun L1 => Quot.lift (fun L2 => Quot.mk poly2Rel (L1 ++ L2))
          (fun A B hAB => Quot.sound fun i j => by rw [happ, happ, hAB i j]))
        (fun A B hAB => funext fun q => Quot.inductionOn q fun L2 => Quot.sound fun i j => by
          rw [happ, happ, hAB i j])
    neg :=
      Quot.lift (fun L => Quot.mk poly2Rel (L.map (fun p => (p.1, p.2.1, -p.2.2))))
        (fun A B hAB => Quot.sound fun i j => by rw [hneg_map, hneg_map, hAB i j])
    mul :=
      Quot.lift
        (fun L1 => Quot.lift (fun L2 => Quot.mk poly2Rel (poly2MulRaw L1 L2))
          (fun A B hAB => Quot.sound fun i j => by
            rw [hmul_raw, hmul_raw,
                hact_eq L1 _ (i : Int) (j : Int) (poly2Bound L1) (Nat.le_refl _),
                hact_eq L1 _ (i : Int) (j : Int) (poly2Bound L1) (Nat.le_refl _)]
            congr 1; funext a; congr 1; funext b
            exact if h : (i : Int) - (a : Int) < 0 ∨ (j : Int) - (b : Int) < 0 then by
              rw [if_pos h, if_pos h]
            else by
              rw [if_neg h, if_neg h, hAB]))
        (fun A B hAB => funext fun q => Quot.inductionOn q fun L2 => Quot.sound fun i j => by
          let M := max (poly2Bound A) (poly2Bound B)
          rw [hmul_raw, hmul_raw,
              hact_eq A _ (i : Int) (j : Int) M (Nat.le_max_left _ _),
              hact_eq B _ (i : Int) (j : Int) M (Nat.le_max_right _ _)]
          congr 1; funext a; congr 1; funext b; rw [hAB a b])
    add_assoc := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun i j => by rw [happ, happ, happ, happ]; omega
    add_comm := fun a b =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B =>
        Quot.sound fun i j => by rw [happ, happ]; omega
    zero_add := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun i j => by
        rw [happ]; dsimp only [poly2Coeff]; omega
    add_neg := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun i j => by
        rw [happ, hneg_map]; dsimp only [poly2Coeff]; omega
    mul_assoc := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun i j => by
          induction A with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨r1, r2, cr⟩
            dsimp only [poly2MulRaw]
            have hdist : ∀ (U V : List (Nat × Nat × Int)),
                poly2Coeff (poly2MulRaw (U ++ V) C) i j =
                poly2Coeff (poly2MulRaw U C) i j + poly2Coeff (poly2MulRaw V C) i j := by
              intro U V; induction U with
              | nil => dsimp only [List.nil_append, poly2MulRaw, poly2Coeff]; omega
              | cons u us ihu =>
                dsimp only [List.cons_append, poly2MulRaw]
                rw [happ, happ, ihu]; omega
            rw [hdist, happ, ih]
            congr 1
            have hshift : ∀ (Y : List (Nat × Nat × Int)),
                poly2Coeff (poly2MulRaw (Y.map (fun p => (r1 + p.1, r2 + p.2.1, cr * p.2.2))) C) i j =
                poly2Coeff ((poly2MulRaw Y C).map (fun p => (r1 + p.1, r2 + p.2.1, cr * p.2.2))) i j := by
              intro Y; induction Y with
              | nil => rfl
              | cons y ys ihy =>
                rcases y with ⟨s1, s2, cs⟩
                dsimp only [List.map, poly2MulRaw]
                rw [List.map_append, happ, happ, ihy]
                congr 1
                have hmap2 : ∀ (Z : List (Nat × Nat × Int)),
                    poly2Coeff (Z.map (fun p => (r1 + s1 + p.1, r2 + s2 + p.2.1, cr * cs * p.2.2))) i j =
                    poly2Coeff ((Z.map (fun p => (s1 + p.1, s2 + p.2.1, cs * p.2.2))).map
                      (fun p => (r1 + p.1, r2 + p.2.1, cr * p.2.2))) i j := by
                  intro Z; induction Z with
                  | nil => rfl
                  | cons z zs ihz =>
                    rcases z with ⟨t1, t2, ct⟩
                    dsimp only [List.map, poly2Coeff]
                    rw [ihz, Nat.add_assoc, Nat.add_assoc, Int.mul_assoc]
                exact hmap2 C
            exact hshift B
    mul_comm := fun a b =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B =>
        Quot.sound fun i j => by
          induction A with
          | nil =>
            dsimp only [poly2MulRaw, poly2Coeff]
            induction B with
            | nil => rfl
            | cons b bs ihb => dsimp only [poly2MulRaw, List.map, List.nil_append]; exact ihb
          | cons hd tl ih =>
            rcases hd with ⟨r1, r2, cr⟩
            dsimp only [poly2MulRaw]
            rw [happ, ih]
            have hright : ∀ (Y : List (Nat × Nat × Int)),
                poly2Coeff (poly2MulRaw Y ((r1, r2, cr) :: tl)) i j =
                poly2Coeff (Y.map (fun p => (r1 + p.1, r2 + p.2.1, cr * p.2.2))) i j +
                poly2Coeff (poly2MulRaw Y tl) i j := by
              intro Y; induction Y with
              | nil => dsimp only [poly2MulRaw, List.map, poly2Coeff]; omega
              | cons y ys ihy =>
                rcases y with ⟨s1, s2, cs⟩
                dsimp only [poly2MulRaw, List.map, List.cons_append, poly2Coeff]
                rw [happ, happ, ihy, Nat.add_comm s1 r1, Nat.add_comm s2 r2, Int.mul_comm cs cr]; omega
            rw [hright B]
    one_mul := fun a =>
      Quot.inductionOn a fun A => Quot.sound fun i j => by
        dsimp only [poly2MulRaw]; rw [List.append_nil]
        induction A with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨r1, r2, cr⟩
          dsimp only [List.map, poly2Coeff]; rw [ih, Nat.zero_add, Nat.zero_add, Int.one_mul]
    left_distrib := fun a b c =>
      Quot.inductionOn a fun A => Quot.inductionOn b fun B => Quot.inductionOn c fun C =>
        Quot.sound fun i j => by
          induction A with
          | nil => dsimp only [poly2MulRaw, List.nil_append]
          | cons hd tl ih =>
            rcases hd with ⟨r1, r2, cr⟩
            dsimp only [poly2MulRaw]
            rw [List.map_append, happ, happ, happ, happ, happ, ih, happ]; omega }

/-- 2-variable Laurent polynomial `Z[x^+-1, y^+-1]` as a finitely supported function `Int -> Int -> Int`. -/
def Laurent2 : Type :=
  { f : Int → Int → Int // ∃ N : Nat, ∀ i j : Int, (N ≤ i.natAbs ∨ N ≤ j.natAbs) → f i j = 0 }

/-- `Z[x, y]`-module structure on `Z[x^+-1, y^+-1]`. -/
def laurent2Mod : ModData poly2Ring :=
  let hsum0 : ∀ (n : Nat) (f : Nat → Int), (∀ i < n, f i = 0) → finSumNat n f = 0 := by
    intro n f hf
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]; rfl
  let hsum_add : ∀ (n : Nat) (f g : Nat → Int),
      finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [finSumNat]; rw [ih]; omega
  let hsum_delta : ∀ (n a : Nat) (v : Int), a < n →
      finSumNat n (fun i => if a = i then v else 0) = v := by
    intro n a v ha
    induction n with
    | zero => omega
    | succ k ih =>
      dsimp only [finSumNat]
      exact if heq : a = k then by
        subst heq
        have h0 := hsum0 a (fun i => if a = i then v else 0) (fun i hi => if_neg (by omega))
        rw [h0, if_pos rfl, Int.zero_add]
      else by
        rw [if_neg heq, Int.add_zero]; exact ih (by omega)
  let hact_eq : ∀ (L : List (Nat × Nat × Int)) (g : Int → Int → Int) (i j : Int) (M : Nat),
      poly2Bound L ≤ M →
      poly2ActRaw L g i j =
      finSumNat M (fun a => finSumNat M (fun b => poly2Coeff L a b * g (i - (a : Int)) (j - (b : Int)))) := by
    intro L g i j M hM
    induction L with
    | nil =>
      dsimp only [poly2ActRaw]; symm
      exact hsum0 M _ (fun _ _ => hsum0 M _ (fun _ _ => by dsimp only [poly2Coeff]; omega))
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2Bound] at hM
      have ha : a < M := by omega
      have hb : b < M := by omega
      dsimp only [poly2ActRaw]; rw [ih (by omega)]
      have hsplit :
          finSumNat M (fun u => finSumNat M (fun v =>
            poly2Coeff ((a, b, c) :: tl) u v * g (i - (u : Int)) (j - (v : Int)))) =
          finSumNat M (fun u =>
            (if a = u then c * g (i - (a : Int)) (j - (b : Int)) else 0) +
            finSumNat M (fun v => poly2Coeff tl u v * g (i - (u : Int)) (j - (v : Int)))) := by
        congr 1; funext u
        have hinner :
            finSumNat M (fun v => poly2Coeff ((a, b, c) :: tl) u v * g (i - (u : Int)) (j - (v : Int))) =
            finSumNat M (fun v =>
              (if b = v then (if a = u then c * g (i - (a : Int)) (j - (b : Int)) else 0) else 0) +
              poly2Coeff tl u v * g (i - (u : Int)) (j - (v : Int))) := by
          congr 1; funext v; dsimp only [poly2Coeff]; rw [Int.add_mul]
          exact if hau : a = u then by
            subst hau
            exact if hbv : b = v then by
              subst hbv; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl]
            else by
              have hne : ¬(a = a ∧ b = v) := fun h => hbv h.2
              rw [if_neg hne, if_neg hbv, Int.zero_mul]
          else by
            have hne : ¬(a = u ∧ b = v) := fun h => hau h.1
            exact if hbv : b = v then by
              rw [if_neg hne, if_pos hbv, if_neg hau, Int.zero_mul]
            else by
              rw [if_neg hne, if_neg hbv, Int.zero_mul]
        rw [hinner, hsum_add, hsum_delta M b _ hb]
      rw [hsplit, hsum_add, hsum_delta M a (c * g (i - (a : Int)) (j - (b : Int))) ha]
  { Carrier := Laurent2
    zero := ⟨fun _ _ => 0, ⟨0, fun _ _ _ => rfl⟩⟩
    add := fun f g => ⟨fun i j => f.1 i j + g.1 i j, by
      rcases f.2 with ⟨Nf, hNf⟩; rcases g.2 with ⟨Ng, hNg⟩
      exact ⟨max Nf Ng, fun i j hij => by
        dsimp only; rw [hNf i j (by omega), hNg i j (by omega)]; rfl⟩⟩
    neg := fun f => ⟨fun i j => - f.1 i j, by
      rcases f.2 with ⟨Nf, hNf⟩
      exact ⟨Nf, fun i j hij => by dsimp only; rw [hNf i j hij]; rfl⟩⟩
    smul := fun p g =>
      ⟨Quot.lift
        (fun L => fun i j => poly2ActRaw L g.1 i j)
        (fun A B hAB => funext fun i => funext fun j => by
          let M := max (poly2Bound A) (poly2Bound B)
          rw [hact_eq A g.1 i j M (Nat.le_max_left _ _),
              hact_eq B g.1 i j M (Nat.le_max_right _ _)]
          congr 1; funext a; congr 1; funext b; rw [hAB a b]) p,
       Quot.inductionOn p fun L => by
        rcases g.2 with ⟨Ng, hNg⟩
        refine ⟨poly2Bound L + Ng, fun i j hij => ?_⟩
        change poly2ActRaw L g.1 i j = 0
        induction L with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a, b, c⟩
          dsimp only [poly2Bound] at hij
          dsimp only [poly2ActRaw]
          have hshift : Ng ≤ (i - (a : Int)).natAbs ∨ Ng ≤ (j - (b : Int)).natAbs := by omega
          rw [hNg (i - (a : Int)) (j - (b : Int)) hshift, Int.mul_zero, Int.zero_add]
          exact ih (by omega)⟩
    add_assoc := fun f g h => Subtype.ext (funext fun i => funext fun j => Int.add_assoc (f.1 i j) (g.1 i j) (h.1 i j))
    add_comm := fun f g => Subtype.ext (funext fun i => funext fun j => Int.add_comm (f.1 i j) (g.1 i j))
    zero_add := fun f => Subtype.ext (funext fun i => funext fun j => Int.zero_add (f.1 i j))
    add_neg := fun f => Subtype.ext (funext fun i => funext fun j => Int.add_right_neg (f.1 i j))
    smul_add := fun p f g => Quot.inductionOn p fun L => Subtype.ext (funext fun i => funext fun j => by
      change poly2ActRaw L (fun u v => f.1 u v + g.1 u v) i j =
             poly2ActRaw L f.1 i j + poly2ActRaw L g.1 i j
      induction L with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨a, b, c⟩; dsimp only [poly2ActRaw]; rw [ih, Int.mul_add]; omega)
    add_smul := fun p q f => Quot.inductionOn p fun A => Quot.inductionOn q fun B =>
      Subtype.ext (funext fun i => funext fun j => by
        change poly2ActRaw (A ++ B) f.1 i j = poly2ActRaw A f.1 i j + poly2ActRaw B f.1 i j
        induction A with
        | nil => dsimp only [List.nil_append, poly2ActRaw]; omega
        | cons hd tl ih => rcases hd with ⟨a, b, c⟩; dsimp only [List.cons_append, poly2ActRaw]; rw [ih]; omega)
    mul_smul := fun p q f => Quot.inductionOn p fun A => Quot.inductionOn q fun B =>
      Subtype.ext (funext fun i => funext fun j => by
        change poly2ActRaw (poly2MulRaw A B) f.1 i j =
               poly2ActRaw A (fun u v => poly2ActRaw B f.1 u v) i j
        induction A with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a, b, c⟩
          dsimp only [poly2MulRaw, poly2ActRaw]
          have happ : ∀ (U V : List (Nat × Nat × Int)),
              poly2ActRaw (U ++ V) f.1 i j = poly2ActRaw U f.1 i j + poly2ActRaw V f.1 i j := by
            intro U V; induction U with
            | nil => dsimp only [List.nil_append, poly2ActRaw]; omega
            | cons u us ihu => rcases u with ⟨x, y, cx⟩; dsimp only [List.cons_append, poly2ActRaw]; rw [ihu]; omega
          rw [happ, ih]
          congr 1
          clear ih
          induction B with
          | nil => dsimp only [List.map, poly2ActRaw]; omega
          | cons bm bs ihb =>
            rcases bm with ⟨d1, d2, cd⟩
            dsimp only [List.map, poly2ActRaw]
            rw [ihb, Int.mul_add, Int.mul_assoc]
            have hs1 : i - ((a + d1 : Nat) : Int) = i - (a : Int) - (d1 : Int) := by omega
            have hs2 : j - ((b + d2 : Nat) : Int) = j - (b : Int) - (d2 : Int) := by omega
            rw [hs1, hs2])
    one_smul := fun f => Subtype.ext (funext fun i => funext fun j => by
      change 1 * f.1 (i - (0 : Int)) (j - (0 : Int)) + 0 = f.1 i j
      have hs1 : i - (0 : Int) = i := by omega
      have hs2 : j - (0 : Int) = j := by omega
      rw [hs1, hs2, Int.one_mul, Int.add_zero]) }

/-- Submodule `Z[x^+-1, y] <= Z[x^+-1, y^+-1]` (sections on `D(x) subset A^2 \ {0}`). -/
def locXMod : ModData poly2Ring where
  Carrier := { f : Laurent2 // ∀ i j : Int, j < 0 → f.1 i j = 0 }
  zero := ⟨laurent2Mod.zero, fun _ _ _ => rfl⟩
  add f g := ⟨laurent2Mod.add f.1 g.1, fun i j hj => by
    change f.1.1 i j + g.1.1 i j = 0; rw [f.2 i j hj, g.2 i j hj]; rfl⟩
  neg f := ⟨laurent2Mod.neg f.1, fun i j hj => by
    change - f.1.1 i j = 0; rw [f.2 i j hj]; rfl⟩
  smul p f := ⟨laurent2Mod.smul p f.1, Quot.inductionOn p fun L i j hj => by
    change poly2ActRaw L f.1.1 i j = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2ActRaw]
      rw [f.2 (i - (a : Int)) (j - (b : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]⟩
  add_assoc x y z := Subtype.ext (laurent2Mod.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (laurent2Mod.add_comm x.1 y.1)
  zero_add x := Subtype.ext (laurent2Mod.zero_add x.1)
  add_neg x := Subtype.ext (laurent2Mod.add_neg x.1)
  smul_add r x y := Subtype.ext (laurent2Mod.smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (laurent2Mod.add_smul r s x.1)
  mul_smul r s x := Subtype.ext (laurent2Mod.mul_smul r s x.1)
  one_smul x := Subtype.ext (laurent2Mod.one_smul x.1)

/-- Submodule `Z[x, y^+-1] <= Z[x^+-1, y^+-1]` (sections on `D(y) subset A^2 \ {0}`). -/
def locYMod : ModData poly2Ring where
  Carrier := { f : Laurent2 // ∀ i j : Int, i < 0 → f.1 i j = 0 }
  zero := ⟨laurent2Mod.zero, fun _ _ _ => rfl⟩
  add f g := ⟨laurent2Mod.add f.1 g.1, fun i j hi => by
    change f.1.1 i j + g.1.1 i j = 0; rw [f.2 i j hi, g.2 i j hi]; rfl⟩
  neg f := ⟨laurent2Mod.neg f.1, fun i j hi => by
    change - f.1.1 i j = 0; rw [f.2 i j hi]; rfl⟩
  smul p f := ⟨laurent2Mod.smul p f.1, Quot.inductionOn p fun L i j hi => by
    change poly2ActRaw L f.1.1 i j = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2ActRaw]
      rw [f.2 (i - (a : Int)) (j - (b : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]⟩
  add_assoc x y z := Subtype.ext (laurent2Mod.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (laurent2Mod.add_comm x.1 y.1)
  zero_add x := Subtype.ext (laurent2Mod.zero_add x.1)
  add_neg x := Subtype.ext (laurent2Mod.add_neg x.1)
  smul_add r x y := Subtype.ext (laurent2Mod.smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (laurent2Mod.add_smul r s x.1)
  mul_smul r s x := Subtype.ext (laurent2Mod.mul_smul r s x.1)
  one_smul x := Subtype.ext (laurent2Mod.one_smul x.1)

/-- Submodule `Z[x, y] <= Z[x^+-1, y^+-1]` (global sections on `A^2`). -/
def poly2SubMod : ModData poly2Ring where
  Carrier := { f : Laurent2 // ∀ i j : Int, (i < 0 ∨ j < 0) → f.1 i j = 0 }
  zero := ⟨laurent2Mod.zero, fun _ _ _ => rfl⟩
  add f g := ⟨laurent2Mod.add f.1 g.1, fun i j hij => by
    change f.1.1 i j + g.1.1 i j = 0; rw [f.2 i j hij, g.2 i j hij]; rfl⟩
  neg f := ⟨laurent2Mod.neg f.1, fun i j hij => by
    change - f.1.1 i j = 0; rw [f.2 i j hij]; rfl⟩
  smul p f := ⟨laurent2Mod.smul p f.1, Quot.inductionOn p fun L i j hij => by
    change poly2ActRaw L f.1.1 i j = 0
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c⟩
      dsimp only [poly2ActRaw]
      rw [f.2 (i - (a : Int)) (j - (b : Int)) (by omega), Int.mul_zero, Int.zero_add, ih]⟩
  add_assoc x y z := Subtype.ext (laurent2Mod.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (laurent2Mod.add_comm x.1 y.1)
  zero_add x := Subtype.ext (laurent2Mod.zero_add x.1)
  add_neg x := Subtype.ext (laurent2Mod.add_neg x.1)
  smul_add r x y := Subtype.ext (laurent2Mod.smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (laurent2Mod.add_smul r s x.1)
  mul_smul r s x := Subtype.ext (laurent2Mod.mul_smul r s x.1)
  one_smul x := Subtype.ext (laurent2Mod.one_smul x.1)

/-- The punctured affine plane `A^2 \ {0} = D(x) u D(y)` over `Spec(Z[x, y])`:
its `globalSectionsMod` is `H^0(A^2 \ {0}, O) = ((Delta_f)_* O)(U_0 x_Y U_1)` and its
`cechH1Mod` is `H^1(A^2 \ {0}, O) = (R^1 (Delta_f)_* O)(U_0 x_Y U_1)`. -/
def puncturedPlaneGluing : TwoCoverGluing poly2Ring where
  M0 := locXMod
  M1 := locYMod
  M01 := laurent2Mod
  rho0 := ⟨fun f => f.1, fun _ _ => rfl, fun _ _ => rfl⟩
  rho1 := ⟨fun f => f.1, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Restriction from `A^2` to `A^2 \ {0}` as a `Z[x, y]`-module homomorphism. -/
def planeToPunctured : ModHom poly2SubMod (globalSectionsMod puncturedPlaneGluing) where
  toFun f := ⟨(⟨f.1, fun i j hj => f.2 i j (Or.inr hj)⟩,
               ⟨f.1, fun i j hi => f.2 i j (Or.inl hi)⟩), rfl⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- The affine plane with doubled origin `f : A^2_double -> A^2 = Spec(Z[x, y])`:
`M_0 = M_1 = Z[x, y]`, `M_01 = H^0(A^2 \ {0}, O) = globalSectionsMod puncturedPlaneGluing`. -/
def doubledPlaneGluing : TwoCoverGluing poly2Ring where
  M0 := poly2SubMod
  M1 := poly2SubMod
  M01 := globalSectionsMod puncturedPlaneGluing
  rho0 := planeToPunctured
  rho1 := planeToPunctured

/-! ## Main Theorem -/

/-- Complete formalization of MathOverflow 410652:
1. Direct exact sequence and finite-generation equivalence between `((Delta_f)_* F)(U_0 x_Y U_1)`
   and `R^1 f_* F` for any 2-open cover over any commutative ring `R`.
2. qcqs generalization: in a Mayer-Vietoris system with acyclic `U_0, U_1`, exact degree-shifted
   isomorphism `R^q (Delta_f)_* F ~= R^{q+1} f_* F` for every `q >= 1` (preserving finite generation).
3. Non-separated affine line with doubled origin `A^1_double -> A^1`: both `(Delta_f)_* O` and
   `R^1 f_* O` fail to be finitely generated over `Z[t]`.
4. qcqs non-separated affine plane with doubled origin `A^2_double -> A^2`: Hartogs' lemma gives
   `H^0(A^2 \ {0}, O) ~= Z[x, y]` so both `(Delta_f)_* O` and `R^1 f_* O = 0` ARE finitely
   generated over `Z[x, y]`, while `R^1 (Delta_f)_* O ~= R^2 f_* O = H^1(A^2 \ {0}, O)` is NOT
   finitely generated over `Z[x, y]`. -/
theorem main :
    -- Part 1a: Exact 4-term Mayer-Vietoris / Cech-diagonal sequence
    (∀ (R : CommRingData) (G : TwoCoverGluing R),
      (∀ x y : GlobalSections G, x.1 = y.1 → x = y) ∧
      (∀ p : G.M0.Carrier × G.M1.Carrier,
        cechDiff0 G p = G.M01.zero ↔ ∃ x : GlobalSections G, x.1 = p) ∧
      (∀ c : CechH1 G, ∃ x : G.M01.Carrier, cechH1Proj G x = c) ∧
      (∀ x : G.M01.Carrier,
        cechH1Proj G x = (cechH1Mod G).zero ↔ ∃ p : G.M0.Carrier × G.M1.Carrier, cechDiff0 G p = x)) ∧
    -- Part 1b: Direct finite-generation (coherence) transfer between (Delta_f)_* F and R^1 f_* F
    (∀ (R : CommRingData) (G : TwoCoverGluing R),
      (ModData.IsFG R G.M01 → ModData.IsFG R (cechH1Mod G)) ∧
      (ModData.IsFG R G.M0 → ModData.IsFG R G.M1 →
        ModData.IsFG R (cechH1Mod G) → ModData.IsFG R G.M01)) ∧
    -- Part 2: qcqs generalization via Mayer-Vietoris long exact sequence
    (∀ (R : CommRingData) (S : MayerVietorisSystem R),
      (∀ (q : Nat), 1 ≤ q → ∀ y : (S.cover q).Carrier, y = (S.cover q).zero) →
      (∀ z : (S.total 1).Carrier, ∃ x : (S.inter 0).Carrier, (S.delta 0).toFun x = z) ∧
      (∀ (q : Nat), 1 ≤ q →
        (∀ x1 x2 : (S.inter q).Carrier, (S.delta q).toFun x1 = (S.delta q).toFun x2 → x1 = x2) ∧
        (∀ z : (S.total (q + 1)).Carrier, ∃ x : (S.inter q).Carrier, (S.delta q).toFun x = z) ∧
        (ModData.IsFG R (S.inter q) ↔ ModData.IsFG R (S.total (q + 1))))) ∧
    -- Part 3: Non-separated affine line with doubled origin over Z[t]
    (ModData.IsFG poly1Ring doubledLineGluing.M0 ∧
     ModData.IsFG poly1Ring doubledLineGluing.M1 ∧
     ¬ ModData.IsFG poly1Ring doubledLineGluing.M01 ∧
     ¬ ModData.IsFG poly1Ring (cechH1Mod doubledLineGluing)) ∧
    -- Part 4: qcqs non-separated affine plane with doubled origin over Z[x, y]
    ((∀ a b : poly2SubMod.Carrier, planeToPunctured.toFun a = planeToPunctured.toFun b → a = b) ∧
     (∀ g : (globalSectionsMod puncturedPlaneGluing).Carrier,
       ∃ a : poly2SubMod.Carrier, planeToPunctured.toFun a = g) ∧
     ModData.IsFG poly2Ring doubledPlaneGluing.M01 ∧
     ModData.IsFG poly2Ring (cechH1Mod doubledPlaneGluing) ∧
     (∀ c : (cechH1Mod doubledPlaneGluing).Carrier, c = (cechH1Mod doubledPlaneGluing).zero) ∧
     ¬ ModData.IsFG poly2Ring (cechH1Mod puncturedPlaneGluing)) := by
  sorry

end OMA.S_mo_410652
