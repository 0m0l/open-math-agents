import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_473188

/-!
# Trace Map on Ext Groups and Hochschild Homology (`mo-473188`)

For a (possibly non-commutative) unital ring `R` and a perfect left `R`-module `M`,
the derived Hattori–Stallings / Dennis trace morphism
  `RHom_R(M, M) ←~ RHom_R(M, R) ⊗^L_R M → R ⊗^L_{R ⊗^L R^op} R ≃ HH_*(R)`
induces maps on cohomology
  `Tr^n : Ext_R^n(M, M) = H^n(RHom_R(M, M)) → H^n(C_{-•}(R)) = HH_{-n}(R)`.

We formalize:
1. **Degree-Support Vanishing (`n ≠ 0`)**:
   Whenever `A•` is cohomologically supported in non-negative degrees (`H^n(A•) = 0`
   for `n < 0`, modeling `RHom_R(M, M)` for a module `M` in degree `0`) and `B•`
   is cohomologically supported in non-positive degrees (`H^n(B•) = 0` for `n > 0`,
   modeling the Hochschild complex computing `HH_{-n}(R)`), EVERY cochain map
   `φ : A• → B•` induces the zero map on `H^n` for every `n ≠ 0`.
2. **Degree-0 Hattori–Stallings Trace (`End_R(M) → R/[R, R] = HH_0(R)`)**:
   For an arbitrary (possibly non-commutative) unital ring `R` and finitely generated
   projective (dualizable) left `R`-modules `M, N`, the Hattori–Stallings trace
   `hsTrace : End_R(M) → HH_0(R)` is additive, cyclic (`Tr_N(f ∘ g) = Tr_M(g ∘ f)`),
   and independent of the choice of finite dual basis.
3. **Non-Degenerate Non-Commutative Positive Witness (`mat2Ring = M₂(ℤ)`)**:
   `M₂(ℤ)` is non-commutative and its degree-0 Hattori–Stallings trace on the regular
   left module is nontrivial (`Tr(id) ≠ 0` in `M₂(ℤ)/[M₂(ℤ), M₂(ℤ)]`).
4. **Non-Degenerate Separation Witnesses (`n = -1` and `n = 1`)**:
   - Dropping non-negative support of `A•` (perfect complex with `H⁻¹ ≠ 0`):
     there exists a cochain map `A• → B•` with `B•` supported in degrees `≤ 0`
     whose induced map in degree `n = -1` is nonzero.
   - Dropping non-positive support of `B•` (non-affine / complex-manifold sheaf
     cohomology `RΓ(X, O_X)` with `H¹(X, O_X) ≠ 0`): there exists a cochain map
     `A• → B•` with `A•` supported in degrees `≥ 0` whose induced map in degree
     `n = 1` is nonzero.
-/

/-! ## Part 1: Abelian Groups, Cochain Complexes, and Cohomology -/

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A cochain complex of abelian groups indexed by `ℤ`. -/
structure CochainComplex where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A morphism of cochain complexes. -/
structure CochainMap (A B : CochainComplex) where
  f : ∀ n : Int, AbHom (A.obj n) (B.obj n)
  comm : ∀ (n : Int) (x : (A.obj n).Carrier),
    (f (n + 1)).toFun ((A.d n).toFun x) = (B.d n).toFun ((f n).toFun x)

/-- `n`-cocycles of a cochain complex `C`. -/
def Cocycle (C : CochainComplex) (n : Int) : Type :=
  { x : (C.obj n).Carrier // (C.d n).toFun x = (C.obj (n + 1)).zero }

/-- Coboundary relation on `n`-cocycles: `x - y = d(w)` for some `w ∈ C^{n-1}`. -/
def CoboundaryRel (C : CochainComplex) (n : Int) (x y : Cocycle C n) : Prop :=
  ∃ w : (C.obj (n - 1)).Carrier,
    (Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun w =
      (C.obj n).add x.1 ((C.obj n).neg y.1)

/-- The `n`-th cohomology group `H^n(C)` as a quotient of `n`-cocycles by coboundaries. -/
def Cohom (C : CochainComplex) (n : Int) : Type :=
  Quot (CoboundaryRel C n)

/-- The zero class in `H^n(C)`. -/
def cohomZero (C : CochainComplex) (n : Int) : Cohom C n :=
  Quot.mk (CoboundaryRel C n) ⟨(C.obj n).zero, (C.d n).map_zero⟩

/-- Induced map on `n`-th cohomology `H^n(φ) : H^n(A) → H^n(B)`. -/
def cohomMap {A B : CochainComplex} (φ : CochainMap A B) (n : Int) :
    Cohom A n → Cohom B n :=
  Quot.lift
    (fun x : Cocycle A n =>
      Quot.mk (CoboundaryRel B n)
        ⟨(φ.f n).toFun x.1, by
          rw [← φ.comm n x.1, x.2, (φ.f (n + 1)).map_zero]⟩)
    (fun x y hrel => by
      apply Quot.sound
      rcases hrel with ⟨w, hw⟩
      refine ⟨(φ.f (n - 1)).toFun w, ?_⟩
      have hcast : ∀ (m : Int) (hm : m + 1 = n) (u : (A.obj m).Carrier),
          hm ▸ (B.d m).toFun ((φ.f m).toFun u) =
            (φ.f n).toFun (hm ▸ (A.d m).toFun u) := by
        intro m hm u
        cases hm
        exact (φ.comm m u).symm
      have hneg : (φ.f n).toFun ((A.obj n).neg y.1) = (B.obj n).neg ((φ.f n).toFun y.1) := by
        have h0 : (B.obj n).add ((φ.f n).toFun ((A.obj n).neg y.1)) ((φ.f n).toFun y.1) =
            (B.obj n).zero := by
          rw [← (φ.f n).map_add, (A.obj n).add_left_neg, (φ.f n).map_zero]
        calc (φ.f n).toFun ((A.obj n).neg y.1)
            = (B.obj n).add ((φ.f n).toFun ((A.obj n).neg y.1)) (B.obj n).zero :=
              ((B.obj n).add_zero _).symm
          _ = (B.obj n).add ((φ.f n).toFun ((A.obj n).neg y.1))
                ((B.obj n).add ((φ.f n).toFun y.1) ((B.obj n).neg ((φ.f n).toFun y.1))) := by
              rw [(B.obj n).add_comm ((φ.f n).toFun y.1), (B.obj n).add_left_neg]
          _ = (B.obj n).add ((B.obj n).add ((φ.f n).toFun ((A.obj n).neg y.1)) ((φ.f n).toFun y.1))
                ((B.obj n).neg ((φ.f n).toFun y.1)) :=
              ((B.obj n).add_assoc _ _ _).symm
          _ = (B.obj n).add (B.obj n).zero ((B.obj n).neg ((φ.f n).toFun y.1)) := by rw [h0]
          _ = (B.obj n).neg ((φ.f n).toFun y.1) := (B.obj n).zero_add _
      rw [hcast (n - 1) (Int.sub_add_cancel n 1) w, hw, (φ.f n).map_add, hneg])

/-- `H^n(C)` vanishes iff every class equals `0`. -/
def CohomVanishesAt (C : CochainComplex) (n : Int) : Prop :=
  ∀ c : Cohom C n, c = cohomZero C n

/-- A cochain complex is cohomologically supported in non-negative degrees (`n ≥ 0`). -/
def SupportedNonNeg (C : CochainComplex) : Prop :=
  ∀ n : Int, n < 0 → CohomVanishesAt C n

/-- A cochain complex is cohomologically supported in non-positive degrees (`n ≤ 0`). -/
def SupportedNonPos (C : CochainComplex) : Prop :=
  ∀ n : Int, 0 < n → CohomVanishesAt C n

/-! ## Part 2: Non-Commutative Unital Rings, `HH_0(R) = R/[R, R]`, and Hattori–Stallings Trace -/

/-- A (possibly non-commutative) unital associative ring. -/
structure RingStruct where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- The additive congruence relation on `R` generated by commutators `ab ~ ba`,
whose quotient is `HH_0(R) = R / [R, R]`. -/
inductive HH0Rel (R : RingStruct) : R.Carrier → R.Carrier → Prop where
  | refl (a : R.Carrier) : HH0Rel R a a
  | symm {a b : R.Carrier} : HH0Rel R a b → HH0Rel R b a
  | trans {a b c : R.Carrier} : HH0Rel R a b → HH0Rel R b c → HH0Rel R a c
  | add_congr {a₁ a₂ b₁ b₂ : R.Carrier} :
      HH0Rel R a₁ a₂ → HH0Rel R b₁ b₂ → HH0Rel R (R.add a₁ b₁) (R.add a₂ b₂)
  | comm (a b : R.Carrier) : HH0Rel R (R.mul a b) (R.mul b a)

/-- The 0-th Hochschild homology `HH_0(R) = R / [R, R]`. -/
def HH0 (R : RingStruct) : Type :=
  Quot (HH0Rel R)

/-- Canonical projection `R → R/[R, R]`. -/
def hh0Mk (R : RingStruct) (a : R.Carrier) : HH0 R :=
  Quot.mk (HH0Rel R) a

/-- Zero element of `R/[R, R]`. -/
def hh0Zero (R : RingStruct) : HH0 R :=
  hh0Mk R R.zero

/-- Addition on `R/[R, R]`. -/
def hh0Add (R : RingStruct) : HH0 R → HH0 R → HH0 R :=
  Quot.lift
    (fun a =>
      Quot.lift (fun b => hh0Mk R (R.add a b))
        (fun _ _ h => Quot.sound (HH0Rel.add_congr (HH0Rel.refl a) h)))
    (fun _ _ h => by
      funext y
      exact Quot.inductionOn y (fun b => Quot.sound (HH0Rel.add_congr h (HH0Rel.refl b))))

/-- A left `R`-module. -/
structure LeftMod (R : RingStruct) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- The regular left `R`-module `R`. -/
def regLeftMod (R : RingStruct) : LeftMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_left_neg := R.add_left_neg
  add_comm := R.add_comm
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

/-- A homomorphism of left `R`-modules. -/
structure ModHom (R : RingStruct) (M N : LeftMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Identity morphism of a left `R`-module. -/
def modHomId (R : RingStruct) (M : LeftMod R) : ModHom R M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Zero morphism of left `R`-modules. -/
def modHomZero (R : RingStruct) (M N : LeftMod R) : ModHom R M N where
  toFun _ := N.zero
  map_add _ _ := (N.add_zero N.zero).symm
  map_smul r _ := by
    have h0 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.add_zero]
    calc N.zero = N.add (N.neg (N.smul r N.zero)) (N.smul r N.zero) := (N.add_left_neg _).symm
      _ = N.add (N.neg (N.smul r N.zero)) (N.add (N.smul r N.zero) (N.smul r N.zero)) := by
          rw [h0]
      _ = N.add (N.add (N.neg (N.smul r N.zero)) (N.smul r N.zero)) (N.smul r N.zero) :=
          (N.add_assoc _ _ _).symm
      _ = N.add N.zero (N.smul r N.zero) := by rw [N.add_left_neg]
      _ = N.smul r N.zero := N.zero_add _

/-- Sum of two module homomorphisms. -/
def modHomAdd (R : RingStruct) {M N : LeftMod R} (f g : ModHom R M N) : ModHom R M N where
  toFun x := N.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add, N.add_assoc, N.add_assoc]
    apply congrArg (N.add (f.toFun x))
    rw [← N.add_assoc (f.toFun y), N.add_comm (f.toFun y) (g.toFun x), N.add_assoc]
  map_smul r x := by
    rw [f.map_smul, g.map_smul, N.smul_add]

/-- Composition of module homomorphisms. -/
def modHomComp (R : RingStruct) {M N P : LeftMod R} (g : ModHom R N P) (f : ModHom R M N) :
    ModHom R M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

/-- Finite sum in a left `R`-module over `Fin n`. -/
def modFinSum (R : RingStruct) (M : LeftMod R) : (n : Nat) → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (modFinSum R M n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Finite sum in a ring `R` over `Fin n`. -/
def ringFinSum (R : RingStruct) : (n : Nat) → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (ringFinSum R n (fun i => f i.castSucc)) (f (Fin.last n))

/-- A finite dual basis `(x_i, φ_i)` of a finitely generated projective (perfect) left `R`-module. -/
structure DualBasis (R : RingStruct) (M : LeftMod R) where
  rank : Nat
  basis : Fin rank → M.Carrier
  coord : Fin rank → ModHom R M (regLeftMod R)
  recon : ∀ m : M.Carrier,
    modFinSum R M rank (fun i => M.smul ((coord i).toFun m) (basis i)) = m

/-- The degree-0 Hattori–Stallings trace `Tr_M : End_R(M) → HH_0(R) = R/[R, R]`. -/
def hsTrace (R : RingStruct) (M : LeftMod R) (B : DualBasis R M)
    (f : ModHom R M M) : HH0 R :=
  hh0Mk R (ringFinSum R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i))))

/-! ## Part 3: Non-Commutative Positive Witness (`M₂(ℤ)`) -/

/-- `2 × 2` integer matrices. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- The non-commutative unital ring `M₂(ℤ)`. -/
def mat2Ring : RingStruct where
  Carrier := Mat2
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
  neg x := ⟨-x.a, -x.b, -x.c, -x.d⟩
  mul x y :=
    ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
     x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
  add_assoc x y z := by
    cases x; cases y; cases z
    simp [Int.add_assoc]
  zero_add x := by
    cases x; simp
  add_zero x := by
    cases x; simp
  add_left_neg x := by
    cases x; simp [Int.add_left_neg]
  add_comm x y := by
    cases x; cases y; simp [Int.add_comm]
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_left_comm]
  one_mul x := by
    cases x; simp
  mul_one x := by
    cases x; simp
  left_distrib x y z := by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Int.mul_add, Int.add_assoc, Int.add_left_comm]
  right_distrib x y z := by
    cases x; cases y; cases z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Int.add_mul, Int.add_assoc, Int.add_left_comm]

/-- Canonical rank-1 dual basis of the regular left `M₂(ℤ)`-module. -/
def mat2RegDualBasis : DualBasis mat2Ring (regLeftMod mat2Ring) where
  rank := 1
  basis _ := mat2Ring.one
  coord _ := modHomId mat2Ring (regLeftMod mat2Ring)
  recon m := (mat2Ring.zero_add _).trans (mat2Ring.mul_one m)

/-! ## Part 4: Separation Witnesses for `n = -1` (Perfect Complex) and `n = 1` (Sheaf Cohomology) -/

/-- The trivial abelian group `{0}`. -/
def zeroAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

/-- The abelian group `(ℤ, +, 0, -)`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- A cochain complex concentrated in a single cohomological degree `k` with `ℤ` and `d = 0`. -/
def singleDegComplex (k : Int) : CochainComplex where
  obj n := if n = k then intAbGroup else zeroAbGroup
  d n :=
    { toFun := fun _ => (if n + 1 = k then intAbGroup else zeroAbGroup).zero
      map_zero := rfl
      map_add := fun _ _ =>
        ((if n + 1 = k then intAbGroup else zeroAbGroup).add_zero _).symm }
  d_sq _ _ := rfl

/-- The identity morphism on a cochain complex. -/
def idCochainMap (C : CochainComplex) : CochainMap C C where
  f _ :=
    { toFun := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl }
  comm _ _ := rfl

/-! ## Part 5: Main Theorem -/

/--
**Trace Map on Ext Groups and Hochschild Homology (`mo-473188`)**:
1. **Degree-Support Vanishing (`n ≠ 0`)**:
   For any cochain complex `A•` with `H^n(A•) = 0` for `n < 0` (modeling `RHom_R(M, M)`
   of a module `M` in degree `0`) and any cochain complex `B•` with `H^n(B•) = 0`
   for `n > 0` (modeling `C_{-•}(R)` computing `HH_{-n}(R)`), every cochain map
   `φ : A• → B•` induces `H^n(φ) = 0` for all `n ≠ 0`.
2. **Degree-0 Hattori–Stallings Trace Properties (Arbitrary Non-Commutative Ring `R`)**:
   For every unital ring `R`, finitely generated projective left `R`-modules `M, N`,
   and finite dual bases `B_M, B_M', B_N`:
   - Additivity: `Tr_M(f + g) = Tr_M(f) + Tr_M(g)` and `Tr_M(0) = 0` in `HH_0(R) = R/[R, R]`;
   - Cyclicity: `Tr_N(f ∘ g) = Tr_M(g ∘ f)` in `HH_0(R)`;
   - Basis-independence: `Tr_{M, B_M}(f) = Tr_{M, B_M'}(f)`.
3. **Non-Degenerate Non-Commutative Positive Witness (`M₂(ℤ)`)**:
   `mat2Ring` is non-commutative (`∃ x y, x * y ≠ y * x`) and the degree-0
   Hattori–Stallings trace of `id` on `M₂(ℤ)` is nonzero in `HH_0(M₂(ℤ))`.
4. **Non-Degenerate Separation Witnesses (`n = -1` and `n = 1`)**:
   - At `n = -1` (perfect complex not concentrated in degree `0`):
     `SupportedNonPos (singleDegComplex (-1))` holds, yet there is a class `c` in
     `H⁻¹(singleDegComplex (-1))` whose image under `cohomMap (idCochainMap _)` is nonzero.
   - At `n = 1` (non-affine / sheaf cohomology `H¹(X, O_X) ≠ 0`):
     `SupportedNonNeg (singleDegComplex 1)` holds, yet there is a class `c` in
     `H¹(singleDegComplex 1)` whose image under `cohomMap (idCochainMap _)` is nonzero.
-/
theorem main :
    (∀ (A B : CochainComplex) (φ : CochainMap A B),
      SupportedNonNeg A → SupportedNonPos B →
      ∀ (n : Int), n ≠ 0 → ∀ (c : Cohom A n), cohomMap φ n c = cohomZero B n) ∧
    (∀ (R : RingStruct) (M : LeftMod R) (B B' : DualBasis R M)
        (f g : ModHom R M M),
      hsTrace R M B (modHomZero R M M) = hh0Zero R ∧
      hsTrace R M B (modHomAdd R f g) =
        hh0Add R (hsTrace R M B f) (hsTrace R M B g) ∧
      hsTrace R M B f = hsTrace R M B' f) ∧
    (∀ (R : RingStruct) (M N : LeftMod R)
        (BM : DualBasis R M) (BN : DualBasis R N)
        (f : ModHom R M N) (g : ModHom R N M),
      hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f)) ∧
    ((∃ x y : mat2Ring.Carrier, mat2Ring.mul x y ≠ mat2Ring.mul y x) ∧
      hsTrace mat2Ring (regLeftMod mat2Ring) mat2RegDualBasis
        (modHomId mat2Ring (regLeftMod mat2Ring)) ≠ hh0Zero mat2Ring) ∧
    ((SupportedNonPos (singleDegComplex (-1)) ∧
        ∃ c : Cohom (singleDegComplex (-1)) (-1),
          cohomMap (idCochainMap (singleDegComplex (-1))) (-1) c ≠
            cohomZero (singleDegComplex (-1)) (-1)) ∧
      (SupportedNonNeg (singleDegComplex 1) ∧
        ∃ c : Cohom (singleDegComplex 1) 1,
          cohomMap (idCochainMap (singleDegComplex 1)) 1 c ≠
            cohomZero (singleDegComplex 1) 1)) := by
  sorry

end OMA.S_mo_473188
