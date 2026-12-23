import Mathlib.Init

/-!
# MathOverflow 438172: Using higher topos theory to study Čech cohomology

Reference: MathOverflow 438172 ("Using higher topos theory to study Cech cohomology").

Given an ordinary sheaf `A ∈ Sh(X, Ch(ℤ))` of chain/cochain complexes on a topological
space `X`, we formalize the three core theorems connecting derived global sections
`RΓ(-, A)`, Dold-Kan Eilenberg-MacLane objects `B^n F ↔ F[n]`, and Čech cohomology:

1. **∞-Sheaf Descent & Mayer-Vietoris for `RΓ(-, A)` (Theorem 3.8)**:
   - For any first-quadrant Čech-injective bicomplex `K^{p,q}` with an exact vertical
     augmentation `ε : A^• → K^{0,•}` (flasque/injective Čech acyclicity), the canonical
     edge map `A^• → Tot^•(K)` is a quasi-isomorphism (`IsQuasiIso`).
   - Any short exact sequence of cochain complexes `0 → A^• → B^• → C^• → 0` (modeling
     binary Mayer-Vietoris descent `U = U₁ ∪ U₂`) induces a well-defined connecting
     homomorphism `δ : H^n(C) → H^{n+1}(A)` with exactness at `H^n(B)`, `H^n(C)`, and
     `H^{n+1}(A)`.
2. **Dold-Kan & Eilenberg-MacLane Objects `B^n F ↔ F[n]`**:
   - The concentrated complex `EMComplex F n` (degree-`n` shift `F[n]`) has `H^n ≅ F`,
     `H^k = 0` for all `k ≠ n`, and satisfies the delooping equivalence
     `Ω(B^{n+1} F) ≃ B^n F` (`shiftDown (EMComplex F (n + 1))` is quasi-isomorphic to
     `EMComplex F n`).
3. **Čech-to-Sheaf Cohomology Comparison (Theorem 3.7)**:
   - For any first-quadrant bicomplex `K^{p,q}` with an exact horizontal augmentation
     `η : C^• → K^{•,0}` (Leray / acyclic open cover `𝒰`), the horizontal edge map
     `C^• → Tot^•(K)` is a quasi-isomorphism.
   - Combining exact rows (injective/flasque resolution) and exact columns (Leray cover,
     as in a cofinal refinement on a paracompact Hausdorff space) yields a canonical
     quasi-isomorphism zig-zag `Čech^•(𝒰, F) → Tot^•(K) ← RΓ(X, F)` inducing
     `Ȟ^n(𝒰, F) ≅ H^n(Tot(K)) ≅ H^n(X, F)` in every degree `n`.
4. **Non-Vacuity Witness**:
   - An explicit bicomplex realizing both exact rows and exact columns with non-trivial
     degree-1 cohomology `H^1 ≅ ℤ ≠ 0`.
-/

namespace OMA.S_mo_438172

/-- Abelian group packaged from first principles (no heavy algebraic hierarchy needed). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGrp) where
  toFun : G.Carrier → H.Carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (G.neg a) = H.neg (toFun a)

/-- Injectivity of an abelian group homomorphism. -/
def IsAbInj {G H : AbGrp} (f : AbHom G H) : Prop :=
  ∀ a b, f.toFun a = f.toFun b → a = b

/-- Surjectivity of an abelian group homomorphism. -/
def IsAbSurj {G H : AbGrp} (f : AbHom G H) : Prop :=
  ∀ b, ∃ a, f.toFun a = b

/-- Exactness at the middle group `B` of `A --f--> B --g--> C`: `ker g = im f`. -/
def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.Carrier, g.toFun b = C.zero ↔ ∃ a : A.Carrier, f.toFun a = b

/-- The infinite cyclic group `ℤ`. -/
def ZGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

/-- The trivial (zero) abelian group. -/
def ZeroGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl

/-- Non-negatively graded cochain complex of abelian groups. -/
structure CochainComplex where
  obj : Nat → AbGrp
  d : ∀ n, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ n x, (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- Morphism of cochain complexes. -/
structure CochainMap (A B : CochainComplex) where
  f : ∀ n, AbHom (A.obj n) (B.obj n)
  comm : ∀ n x, (B.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((A.d n).toFun x)

/-- Cocycle predicate in degree `n`: `d^n(x) = 0`. -/
def IsCocycle (A : CochainComplex) (n : Nat) (x : (A.obj n).Carrier) : Prop :=
  (A.d n).toFun x = (A.obj (n + 1)).zero

/-- Coboundary predicate in degree `n`: `x = 0` for `n = 0`, or `x ∈ im(d^{n-1})` for `n ≥ 1`. -/
def IsCoboundary (A : CochainComplex) : ∀ n, (A.obj n).Carrier → Prop
  | 0, x => x = (A.obj 0).zero
  | m + 1, x => ∃ y : (A.obj m).Carrier, (A.d m).toFun y = x

/-- Cohomologous relation in degree `n`: `x - y` is a coboundary. -/
def Cohomologous (A : CochainComplex) (n : Nat) (x y : (A.obj n).Carrier) : Prop :=
  IsCoboundary A n ((A.obj n).add x ((A.obj n).neg y))

/-- Quasi-isomorphism of cochain complexes: induces an isomorphism `H^n(A) ≅ H^n(B)` in every
degree `n` (injective on cohomology classes and surjective on cohomology classes). -/
def IsQuasiIso {A B : CochainComplex} (φ : CochainMap A B) : Prop :=
  ∀ n,
    (∀ x, IsCocycle A n x → IsCoboundary B n ((φ.f n).toFun x) → IsCoboundary A n x) ∧
    (∀ y, IsCocycle B n y → ∃ x, IsCocycle A n x ∧ Cohomologous B n ((φ.f n).toFun x) y)

/-- Short exact sequence of cochain complexes `0 → A^• --i--> B^• --p--> C^• → 0`. -/
structure ShortExactCochain (A B C : CochainComplex) where
  i : CochainMap A B
  p : CochainMap B C
  i_inj : ∀ n, IsAbInj (i.f n)
  p_surj : ∀ n, IsAbSurj (p.f n)
  exact : ∀ n, IsExactAt (i.f n) (p.f n)

/-- Sign-negation helper `(-1)^p · a` in an abelian group. -/
def signNeg (G : AbGrp) (p : Nat) (a : G.Carrier) : G.Carrier :=
  if p % 2 = 0 then a else G.neg a

/-- First-quadrant double cochain complex `K^{p,q}` with commuting horizontal (`d_h`)
and vertical (`d_v`) differentials. -/
structure Bicomplex where
  obj : Nat → Nat → AbGrp
  dh : ∀ p q, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p q, AbHom (obj p q) (obj p (q + 1))
  dh_sq : ∀ p q x, (dh (p + 1) q).toFun ((dh p q).toFun x) = (obj (p + 2) q).zero
  dv_sq : ∀ p q x, (dv p (q + 1)).toFun ((dv p q).toFun x) = (obj p (q + 2)).zero
  comm : ∀ p q x, (dv (p + 1) q).toFun ((dh p q).toFun x) = (dh p (q + 1)).toFun ((dv p q).toFun x)

/-- Degree-`n` carrier of the total complex `Tot^n(K) = ∏_{p + q = n} K^{p,q}`. -/
def TotCarrier (K : Bicomplex) (n : Nat) : Type :=
  ∀ p q : Nat, p + q = n → (K.obj p q).Carrier

/-- Degree-`n` abelian group `Tot^n(K)`. -/
def TotGrp (K : Bicomplex) (n : Nat) : AbGrp where
  Carrier := TotCarrier K n
  zero := fun p q _ => (K.obj p q).zero
  add := fun x y p q h => (K.obj p q).add (x p q h) (y p q h)
  neg := fun x p q h => (K.obj p q).neg (x p q h)
  add_assoc := fun x y z => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_assoc (x p q h) (y p q h) (z p q h)
  add_comm := fun x y => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_comm (x p q h) (y p q h)
  zero_add := fun x => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).zero_add (x p q h)
  neg_add_cancel := fun x => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).neg_add_cancel (x p q h)

/-- Total differential `D_{tot} : Tot^n(K) → Tot^{n+1}(K)` given by
`(D_{tot} x)_{p,q} = d_h(x_{p-1,q}) + (-1)^p d_v(x_{p,q-1})`. -/
def totDiffFun (K : Bicomplex) (n : Nat) (x : TotCarrier K n) : TotCarrier K (n + 1)
  | 0, 0, h => absurd h (by omega)
  | 0, q' + 1, h => (K.dv 0 q').toFun (x 0 q' (by omega))
  | p' + 1, 0, h => (K.dh p' 0).toFun (x p' 0 (by omega))
  | p' + 1, q' + 1, h =>
    (K.obj (p' + 1) (q' + 1)).add
      ((K.dh p' (q' + 1)).toFun (x p' (q' + 1) (by omega)))
      (signNeg (K.obj (p' + 1) (q' + 1)) (p' + 1)
        ((K.dv (p' + 1) q').toFun (x (p' + 1) q' (by omega))))

/-- Predicate that a cochain complex `T` is the total complex of `K` (objects `TotGrp K n`
and differentials `totDiffFun K n`). -/
def IsTotComplex (K : Bicomplex) (T : CochainComplex) : Prop :=
  ∃ hobj : ∀ n, T.obj n = TotGrp K n,
    ∀ n (x : (T.obj n).Carrier),
      cast (congrArg AbGrp.Carrier (hobj (n + 1))) ((T.d n).toFun x) =
        totDiffFun K n (cast (congrArg AbGrp.Carrier (hobj n)) x)

/-- Vertical augmentation `ε : A^• → K^{0,•}` with `d_h ∘ ε = 0` and `d_v ∘ ε = ε ∘ d_A`
(models the Čech augmentation `Γ(X, I^q) → Č^0(𝒰, I^q)`). -/
structure VertAugmentation (K : Bicomplex) (A : CochainComplex) where
  eps : ∀ q, AbHom (A.obj q) (K.obj 0 q)
  dh_eps : ∀ q a, (K.dh 0 q).toFun ((eps q).toFun a) = (K.obj 1 q).zero
  comm_dv : ∀ q a, (K.dv 0 q).toFun ((eps q).toFun a) = (eps (q + 1)).toFun ((A.d q).toFun a)

/-- Exactness of every row of `K` augmented by `ε : A^• → K^{0,•}`
(Čech acyclicity of flasque/injective sheaves). -/
def HasExactRows (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A) : Prop :=
  (∀ q, IsAbInj (ε.eps q)) ∧
  (∀ q, IsExactAt (ε.eps q) (K.dh 0 q)) ∧
  (∀ p q, IsExactAt (K.dh p q) (K.dh (p + 1) q))

/-- Horizontal augmentation `η : C^• → K^{•,0}` with `d_v ∘ η = 0` and `d_h ∘ η = η ∘ d_C`
(models the injective resolution augmentation `Č^p(𝒰, F) → Č^p(𝒰, I^0)`). -/
structure HorizAugmentation (K : Bicomplex) (C : CochainComplex) where
  eta : ∀ p, AbHom (C.obj p) (K.obj p 0)
  dv_eta : ∀ p c, (K.dv p 0).toFun ((eta p).toFun c) = (K.obj p 1).zero
  comm_dh : ∀ p c, (K.dh p 0).toFun ((eta p).toFun c) = (eta (p + 1)).toFun ((C.d p).toFun c)

/-- Exactness of every column of `K` augmented by `η : C^• → K^{•,0}`
(Leray / acyclic cover condition `H^q(U_{i_0⋯i_p}, F) = 0` for `q > 0`). -/
def HasExactColumns (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C) : Prop :=
  (∀ p, IsAbInj (η.eta p)) ∧
  (∀ p, IsExactAt (η.eta p) (K.dv p 0)) ∧
  (∀ p q, IsExactAt (K.dv p q) (K.dv p (q + 1)))

/-- Zero homomorphism between abelian groups. -/
def abZeroHom (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add H.zero).symm
  map_neg _ := by
    have h : H.add (H.neg H.zero) H.zero = H.zero := H.neg_add_cancel H.zero
    rw [H.add_comm, H.zero_add] at h
    exact h.symm

/-- Eilenberg-MacLane cochain complex `EMComplex F n` (representing `F[n] ↔ B^n F` under
Dold-Kan): equal to `F` in degree `n` and `ZeroGrp` in all other degrees. -/
def EMComplex (F : AbGrp) (n : Nat) : CochainComplex where
  obj k := if k = n then F else ZeroGrp
  d k := abZeroHom (if k = n then F else ZeroGrp) (if k + 1 = n then F else ZeroGrp)
  d_sq _ _ := rfl

/-- Delooping / degree-shift functor `shiftDown C` with `(shiftDown C)^k = C^{k+1}`
(corresponding to `Ω` on Eilenberg-MacLane objects: `Ω(B^{n+1} F) ≃ B^n F`). -/
def shiftDown (C : CochainComplex) : CochainComplex where
  obj k := C.obj (k + 1)
  d k := C.d (k + 1)
  d_sq k x := C.d_sq (k + 1) x

/-- Main theorem resolving MathOverflow 438172:
1. (∞-Sheaf Descent & Mayer-Vietoris) Every bicomplex `K` admits a total complex `Tot(K)`;
   exact rows (`HasExactRows`) imply `A^• → Tot(K)` is a quasi-isomorphism (Theorem 3.8);
   and every short exact sequence of cochain complexes induces a Mayer-Vietoris connecting
   map `δ : H^n(C) → H^{n+1}(A)` with exactness at `H^n(B)`, `H^n(C)`, and `H^{n+1}(A)`.
2. (Dold-Kan & Eilenberg-MacLane `B^n F ↔ F[n]`) `EMComplex F n` has cohomology `F` in
   degree `n` and `0` in all other degrees, and `shiftDown (EMComplex F (n + 1))` is
   quasi-isomorphic to `EMComplex F n`.
3. (Čech-to-Sheaf Comparison, Theorem 3.7) Exact columns (`HasExactColumns`) imply
   `C^• → Tot(K)` is a quasi-isomorphism; hence when a Čech-injective bicomplex has both
   exact rows and exact columns (Leray/paracompact cover), there is a canonical zig-zag of
   quasi-isomorphisms `C^• → Tot(K) ← A^•` identifying Čech and sheaf cohomology in all
   degrees.
4. (Non-Vacuity) There exists an explicit bicomplex satisfying both `HasExactRows` and
   `HasExactColumns` with non-trivial degree-1 cohomology `H^1 ≅ ℤ ≠ 0`. -/
theorem main :
    -- Part 1: Total complex existence, Čech descent (Theorem 3.8), and Mayer-Vietoris
    ((∀ K : Bicomplex, ∃ T : CochainComplex, IsTotComplex K T) ∧
     (∀ (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A),
       HasExactRows K A ε →
       ∃ (T : CochainComplex) (φ : CochainMap A T), IsTotComplex K T ∧ IsQuasiIso φ) ∧
     (∀ (A B C : CochainComplex) (S : ShortExactCochain A B C) (n : Nat),
       -- Exactness at H^n(B): ker H^n(p) = im H^n(i)
       (∀ b, IsCocycle B n b → IsCoboundary C n ((S.p.f n).toFun b) →
         ∃ a, IsCocycle A n a ∧ Cohomologous B n ((S.i.f n).toFun a) b) ∧
       -- Connecting map δ : Z^n(C) → Z^{n+1}(A), exactness at H^n(C) and H^{n+1}(A)
       (∀ c, IsCocycle C n c →
         ∃ a, IsCocycle A (n + 1) a ∧
           (IsCoboundary A (n + 1) a ↔
             ∃ b, IsCocycle B n b ∧ Cohomologous C n ((S.p.f n).toFun b) c) ∧
           IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a)) ∧
       (∀ a, IsCocycle A (n + 1) a → IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a) →
         ∃ (c : (C.obj n).Carrier) (b : (B.obj n).Carrier),
           IsCocycle C n c ∧ (S.p.f n).toFun b = c ∧
           (S.i.f (n + 1)).toFun a = (B.d n).toFun b))) ∧
    -- Part 2: Dold-Kan Eilenberg-MacLane object B^n F ↔ F[n] & delooping Ω B^{n+1} F ≃ B^n F
    (∀ (F : AbGrp) (n : Nat),
      (∀ x : ((EMComplex F n).obj n).Carrier,
        IsCocycle (EMComplex F n) n x ∧
        (∀ y, Cohomologous (EMComplex F n) n x y ↔ x = y)) ∧
      (∀ k, k ≠ n → ∀ x : ((EMComplex F n).obj k).Carrier,
        IsCocycle (EMComplex F n) k x → IsCoboundary (EMComplex F n) k x) ∧
      (∃ φ : CochainMap (shiftDown (EMComplex F (n + 1))) (EMComplex F n), IsQuasiIso φ)) ∧
    -- Part 3: Leray / Acyclic-column edge quasi-iso & Čech ≅ Sheaf Cohomology (Theorem 3.7)
    (∀ (K : Bicomplex) (A C : CochainComplex)
      (ε : VertAugmentation K A) (η : HorizAugmentation K C),
      HasExactRows K A ε →
      HasExactColumns K C η →
      ∃ (T : CochainComplex) (φA : CochainMap A T) (φC : CochainMap C T),
        IsTotComplex K T ∧ IsQuasiIso φA ∧ IsQuasiIso φC) ∧
    -- Part 4: Concrete non-vacuity witness with H^1 ≅ ℤ ≠ 0
    (∃ (K : Bicomplex) (ε : VertAugmentation K (EMComplex ZGrp 1))
      (η : HorizAugmentation K (EMComplex ZGrp 1))
      (z : ((EMComplex ZGrp 1).obj 1).Carrier),
      HasExactRows K (EMComplex ZGrp 1) ε ∧
      HasExactColumns K (EMComplex ZGrp 1) η ∧
      IsCocycle (EMComplex ZGrp 1) 1 z ∧
      ¬ IsCoboundary (EMComplex ZGrp 1) 1 z) := by
  sorry

end OMA.S_mo_438172
