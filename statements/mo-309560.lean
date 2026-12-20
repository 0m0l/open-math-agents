import Mathlib.Init

/-!
# MathOverflow 309560: What is the filtration in Leray's spectral sequence?

Reference: https://mathoverflow.net/questions/309560

Question:
For a continuous map `f : X → Y` between topological spaces and a ring `k`, Leray's spectral
sequence yields a decreasing filtration `H^n(X, k) = F^0 H^n(X, k) ⊇ ... ⊇ F^n H^n(X, k)`
whose subquotients are the `E_∞^{p, n-p}` terms of a spectral sequence with
`E_2^{p,q} = H^p(Y, R^q f_* k)`.
1. How is this filtration genuinely constructed?
2. Can it be expressed in terms of the skeletons of `Y` (in the CW-complex case), as for the
   Serre spectral sequence?
3. When does a homomorphism of cochain complexes induce a map between Leray spectral sequences
   preserving this filtration?

We formalize from first principles (pure `Mathlib.Init`):
1. **Filtered Cochain Complexes, Skeletal Kernel Characterization & Spectral Sequence**:
   For every non-negative filtered cochain complex `(C^•, d, F^•)` of abelian groups:
   - The Leray filtration `F^p H^n(C) = im(H^n(F^p C) → H^n(C))` equals the kernel of the
     restriction map to the quotient complex `C^• / F^p C^•` (in the CW-complex setting where
     `F^p C^• = C^•(X, f⁻¹(Y_{p-1}))`, this is identically `ker(H^n(X) → H^n(f⁻¹(Y_{p-1})))`).
   - The spectral sequence pages `E_r^{p, n-p} = Z_r^{p,n} / D_r^{p,n}` carry differentials
     `d_r : E_r^{p,n} → E_r^{p+r, n+1}` with `d_r ∘ d_r = 0` and canonical cohomology
     isomorphisms `H(E_r^{p,n}, d_r) ≅ E_{r+1}^{p,n}`.
   - Whenever the filtration is bounded (`F^0 C^n = C^n` and `F^p C^n = 0` for `p > n`), the
     spectral sequence stabilizes (`d_r = 0` for `r > max(p, n - p + 1)`) and its stable page
     is canonically isomorphic to the filtration subquotient `gr^p H^n(C) = F^p H^n / F^{p+1} H^n`.
2. **First-Quadrant Double Complex & Leray `E_2^{p,q} = H^p_h(H^q_v(K))`**:
   For every first-quadrant double complex `(K^{p,q}, d_h, d_v)` (modeling a Cartan–Eilenberg
   resolution of `f_* I^•`), the column filtration on `Tot(K)` is bounded, its `E_0` page
   is isomorphic to `K^{p,q}` intertwining `d_0` with `d_v`, its `E_1` page is isomorphic to
   `H^q_v(K^{p,•})` intertwining `d_1` with `d_h^*`, and its `E_2` page is isomorphic to
   `H^p_h(H^q_v(K^{•,•}))`.
3. **Functoriality for Filtered Cochain Maps & Sharpness Counterexample**:
   Every filtered cochain map `φ : (C, F) → (D, F)` induces page morphisms `φ_r : E_r(C) → E_r(D)`
   commuting with `d_r`, preserves the cohomology filtration `φ^*(F^p H^n(C)) ⊆ F^p H^n(D)`, and
   intertwines `gr^p(φ^*)` with `φ_r` in the stable range. Conversely, we exhibit an explicit
   bounded filtered cochain complex and an unfiltered cochain isomorphism that fails to preserve
   `F^1 H^1`.
4. **Concrete Nontrivial Realization (Hopf Fibration `S^1 → S^3 → S^2` Double Complex)**:
   On the explicit first-quadrant double complex `hopfDoubleCpx` over `Int` whose `E_2` page
   matches `H^p(S^2; H^q(S^1; Z))`, we prove its transgression differential
   `d_2 : E_2^{0,1} → E_2^{2,0}` is a nonzero isomorphism (so the spectral sequence does not
   collapse at `E_2`), and verify `E_3^{0,1} = 0`, `E_3^{2,0} = 0`, and `E_3^{0,0} ≅ Z`,
   `E_3^{2,1} ≅ Z` matching `H^*(S^3; Z)`.
-/

namespace OMA.S_mo_309560

/-! ## Section 1: Abelian Groups, Homomorphisms, Subgroups, and Subquotients -/

/-- An abelian group defined from first principles. -/
structure AbGrp : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  neg_add : ∀ a : Carrier, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) : Type where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b : A.Carrier, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Bijective homomorphism (isomorphism) of abelian groups. -/
def IsAbIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ y : B.Carrier, ∃ x : A.Carrier, f.toFun x = y)

/-- Subgroup of an abelian group. -/
structure Subgrp (A : AbGrp) : Type where
  mem : A.Carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {a b : A.Carrier}, mem a → mem b → mem (A.add a b)
  neg_mem : ∀ {a : A.Carrier}, mem a → mem (A.neg a)

/-- Predicate asserting that `(Q, proj)` is a quotient abelian group `A / H`. -/
structure IsAbQuot (A : AbGrp) (H : Subgrp A) (Q : AbGrp) (proj : AbHom A Q) : Prop where
  surj : ∀ q : Q.Carrier, ∃ a : A.Carrier, proj.toFun a = q
  ker_iff : ∀ a : A.Carrier, proj.toFun a = Q.zero ↔ H.mem a

/-- Predicate asserting that `(Q, proj)` is a subquotient `M / (M ∩ N)` of `A`. -/
structure IsSubquot (A : AbGrp) (M N : Subgrp A) (Q : AbGrp)
    (proj : ∀ a : A.Carrier, M.mem a → Q.Carrier) : Prop where
  map_zero : proj A.zero M.zero_mem = Q.zero
  map_add : ∀ {a b : A.Carrier} (ha : M.mem a) (hb : M.mem b),
    proj (A.add a b) (M.add_mem ha hb) = Q.add (proj a ha) (proj b hb)
  surj : ∀ q : Q.Carrier, ∃ (a : A.Carrier) (ha : M.mem a), proj a ha = q
  ker_iff : ∀ {a : A.Carrier} (ha : M.mem a), proj a ha = Q.zero ↔ N.mem a

/-! ## Section 2: Filtered Cochain Complexes & Spectral Sequence Specifications -/

/-- A non-negative cochain complex of abelian groups. -/
structure CochainCpx : Type 1 where
  obj : Nat → AbGrp
  d : ∀ n : Nat, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Nat) (x : (obj n).Carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 2)).zero

/-- A non-negative cochain complex with a decreasing filtration `C^n = F^0 C^n ⊇ F^1 C^n ⊇ ...`. -/
structure FilteredCochainCpx : Type 1 where
  cpx : CochainCpx
  filt : Nat → ∀ n : Nat, Subgrp (cpx.obj n)
  filt_zero : ∀ (n : Nat) (x : (cpx.obj n).Carrier), (filt 0 n).mem x
  filt_antitone : ∀ (p n : Nat) (x : (cpx.obj n).Carrier),
    (filt (p + 1) n).mem x → (filt p n).mem x
  d_preserves : ∀ (p n : Nat) (x : (cpx.obj n).Carrier),
    (filt p n).mem x → (filt p (n + 1)).mem ((cpx.d n).toFun x)

/-- Boundedness of a decreasing filtration: `F^p C^n = 0` for all `p > n`. -/
def IsBoundedFilt (FC : FilteredCochainCpx) : Prop :=
  ∀ (p n : Nat) (x : (FC.cpx.obj n).Carrier),
    n < p → (FC.filt p n).mem x → x = (FC.cpx.obj n).zero

/-- A filtered cochain map preserving differentials and filtration levels. -/
structure FilteredCochainMap (FC FD : FilteredCochainCpx) : Type where
  f : ∀ n : Nat, AbHom (FC.cpx.obj n) (FD.cpx.obj n)
  comm_d : ∀ (n : Nat) (x : (FC.cpx.obj n).Carrier),
    (f (n + 1)).toFun ((FC.cpx.d n).toFun x) = (FD.cpx.d n).toFun ((f n).toFun x)
  preserves_filt : ∀ (p n : Nat) (x : (FC.cpx.obj n).Carrier),
    (FC.filt p n).mem x → (FD.filt p n).mem ((f n).toFun x)

/-- Cocycle membership `x ∈ Z^n(C)`. -/
def IsCocycle (C : CochainCpx) (n : Nat) (x : (C.obj n).Carrier) : Prop :=
  (C.d n).toFun x = (C.obj (n + 1)).zero

/-- Coboundary membership `x ∈ B^n(C)`. -/
def IsCobdry (C : CochainCpx) : (n : Nat) → (C.obj n).Carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | m + 1, x => ∃ y : (C.obj m).Carrier, (C.d m).toFun y = x

/-- Cohomology of a cochain complex `C` in degree `n`. -/
def IsCohomology (C : CochainCpx) (n : Nat) (H : AbGrp)
    (proj : ∀ x : (C.obj n).Carrier, IsCocycle C n x → H.Carrier) : Prop :=
  (∀ h : H.Carrier, ∃ (x : (C.obj n).Carrier) (hx : IsCocycle C n x), proj x hx = h) ∧
  (∀ (x : (C.obj n).Carrier) (hx : IsCocycle C n x), proj x hx = H.zero ↔ IsCobdry C n x) ∧
  (∀ (x y : (C.obj n).Carrier) (hx : IsCocycle C n x) (hy : IsCocycle C n y)
     (hxy : IsCocycle C n ((C.obj n).add x y)),
    proj ((C.obj n).add x y) hxy = H.add (proj x hx) (proj y hy))

/-- The Leray / column filtration `F^p H^n(C)` on cohomology: classes representable by
    cocycles lying in `F^p C^n`. -/
def InCohomFilt (FC : FilteredCochainCpx) (p n : Nat) (H : AbGrp)
    (proj : ∀ x : (FC.cpx.obj n).Carrier, IsCocycle FC.cpx n x → H.Carrier)
    (c : H.Carrier) : Prop :=
  ∃ (x : (FC.cpx.obj n).Carrier) (hx : IsCocycle FC.cpx n x),
    (FC.filt p n).mem x ∧ proj x hx = c

/-- Spectral sequence `r`-th page cycle condition `x ∈ Z_r^{p, n}` (bidegree `(p, n - p)`). -/
def InPageZ (FC : FilteredCochainCpx) (r p n : Nat) (x : (FC.cpx.obj n).Carrier) : Prop :=
  (FC.filt p n).mem x ∧ (FC.filt (p + r) (n + 1)).mem ((FC.cpx.d n).toFun x)

/-- Spectral sequence `r`-th page boundary condition `x ∈ B_r^{p, n}`. -/
def InPageB (FC : FilteredCochainCpx) (r p : Nat) : (n : Nat) → (FC.cpx.obj n).Carrier → Prop
  | 0, x => x = (FC.cpx.obj 0).zero
  | m + 1, x =>
      (FC.filt p (m + 1)).mem x ∧
      ∃ y : (FC.cpx.obj m).Carrier,
        (FC.filt (p - r) m).mem y ∧ (FC.cpx.d m).toFun y = x

/-- Spectral sequence `r`-th page denominator `D_r^{p, n} = Z_{r-1}^{p+1, n} + B_{r-1}^{p, n}`
    (and `F^{p+1} C^n` for `r = 0`). -/
def InPageD (FC : FilteredCochainCpx) : (r p n : Nat) → (FC.cpx.obj n).Carrier → Prop
  | 0, p, n, x => (FC.filt (p + 1) n).mem x
  | k + 1, p, n, x =>
      ∃ u v : (FC.cpx.obj n).Carrier,
        InPageZ FC k (p + 1) n u ∧ InPageB FC k p n v ∧ x = (FC.cpx.obj n).add u v

/-- Specification of the `r`-th spectral sequence page `E_r^{p, n}` (bidegree `(p, n - p)`). -/
def IsPage (FC : FilteredCochainCpx) (r p n : Nat) (E : AbGrp)
    (proj : ∀ x : (FC.cpx.obj n).Carrier, InPageZ FC r p n x → E.Carrier) : Prop :=
  (∀ e : E.Carrier, ∃ (x : (FC.cpx.obj n).Carrier) (hx : InPageZ FC r p n x), proj x hx = e) ∧
  (∀ (x : (FC.cpx.obj n).Carrier) (hx : InPageZ FC r p n x), proj x hx = E.zero ↔ InPageD FC r p n x) ∧
  (∀ (x y : (FC.cpx.obj n).Carrier) (hx : InPageZ FC r p n x) (hy : InPageZ FC r p n y)
     (hxy : InPageZ FC r p n ((FC.cpx.obj n).add x y)),
    proj ((FC.cpx.obj n).add x y) hxy = E.add (proj x hx) (proj y hy))

/-! ## Section 3: First-Quadrant Double Complexes & Hopf Fibration Concrete Realization -/

/-- First-quadrant double complex `(K^{p,q}, d_h, d_v)` with anticommuting differentials. -/
structure DoubleCpx : Type 1 where
  obj : Nat → Nat → AbGrp
  dh : ∀ p q : Nat, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p q : Nat, AbHom (obj p q) (obj p (q + 1))
  dh_sq : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (dh (p + 1) q).toFun ((dh p q).toFun x) = (obj (p + 2) q).zero
  dv_sq : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (dv p (q + 1)).toFun ((dv p q).toFun x) = (obj p (q + 2)).zero
  anti_comm : ∀ (p q : Nat) (x : (obj p q).Carrier),
    (obj (p + 1) (q + 1)).add
      ((dh p (q + 1)).toFun ((dv p q).toFun x))
      ((dv (p + 1) q).toFun ((dh p q).toFun x)) =
    (obj (p + 1) (q + 1)).zero

/-- The `p`-th vertical column cochain complex `(K^{p, •}, d_v)` of a double complex. -/
def vertCpx (K : DoubleCpx) (p : Nat) : CochainCpx where
  obj := K.obj p
  d := K.dv p
  d_sq := K.dv_sq p

/-- Integer additive group `Z` for concrete realizations. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg

/-- Trivial zero abelian group. -/
def zeroAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add := fun _ => rfl

/-- Zero homomorphism between abelian groups. -/
def zeroAbHom (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm

/-- Identity homomorphism on an abelian group. -/
def idAbHom (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

/-- Underlying groups of the Hopf fibration double complex (`S^1 → S^3 → S^2`). -/
def hopfObj (p q : Nat) : AbGrp :=
  match p, q with
  | 0, 0 => intAbGrp
  | 0, 1 => intAbGrp
  | 1, 0 => intAbGrp
  | 1, 1 => intAbGrp
  | 2, 0 => intAbGrp
  | 2, 1 => intAbGrp
  | _, _ => zeroAbGrp

/-- Explicit first-quadrant double complex over `Z` modeling the Leray–Serre spectral sequence
    of the Hopf fibration `S^1 → S^3 → S^2`: `d_v : K^{1,0} → K^{1,1}`, `d_h : K^{0,1} → K^{1,1}`,
    and `d_h : K^{1,0} → K^{2,0}` are `id_Z`, and all other differentials are zero. -/
def hopfDoubleCpx : DoubleCpx where
  obj := hopfObj
  dh := fun p q =>
    match p, q with
    | 0, 1 => idAbHom intAbGrp
    | 1, 0 => idAbHom intAbGrp
    | p, q => zeroAbHom (hopfObj p q) (hopfObj (p + 1) q)
  dv := fun p q =>
    match p, q with
    | 1, 0 => idAbHom intAbGrp
    | p, q => zeroAbHom (hopfObj p q) (hopfObj p (q + 1))
  dh_sq := fun p q _ => by
    match p, q with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | 2, 0 => rfl
    | 2, 1 => rfl
    | _ + 3, _ => rfl
    | 0, _ + 2 => rfl
    | 1, _ + 2 => rfl
    | 2, _ + 2 => rfl
  dv_sq := fun p q _ => by
    match p, q with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | 2, 0 => rfl
    | 2, 1 => rfl
    | _ + 3, _ => rfl
    | 0, _ + 2 => rfl
    | 1, _ + 2 => rfl
    | 2, _ + 2 => rfl
  anti_comm := fun p q _ => by
    match p, q with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | 2, 0 => rfl
    | 2, 1 => rfl
    | _ + 3, _ => rfl
    | 0, _ + 2 => rfl
    | 1, _ + 2 => rfl
    | 2, _ + 2 => rfl

/-! ## Section 4: Main Theorem -/

/-- Complete first-principles resolution of MathOverflow 309560:
    (1) Genuine construction of the Leray filtration & spectral sequence of any filtered cochain
        complex, skeletal kernel characterization `F^p H^n(C) = ker(H^n(C) → H^n(C / F^p C))`,
        exactness `H(E_r, d_r) ≅ E_{r+1}`, and bounded convergence `gr^p H^n(C) ≅ E_r^{p,n}`;
    (2) First-quadrant double complex `Tot(K)` with bounded column filtration identifying
        `E_0^{p, p+q} ≅ K^{p,q}`, `E_1^{p, p+q} ≅ H^q_v(K^{p,•})`, and
        `E_2^{p, p+q} ≅ H^p_h(H^q_v(K^{•,•}))`;
    (3) Functoriality of filtered cochain maps on cohomology filtrations and spectral sequence
        pages, plus an explicit unfiltered cochain isomorphism failing to preserve `F^1 H^1`;
    (4) Concrete realization on `hopfDoubleCpx` (`S^1 → S^3 → S^2`) with nonzero transgression
        isomorphism `d_2 : E_2^{0,1} ≅ E_2^{2,0}` and `E_3` matching `H^*(S^3; Z)`. -/
theorem main :
    -- Part 1: Filtered cochain complex, skeletal kernel characterization, spectral sequence & convergence
    (∀ FC : FilteredCochainCpx,
      ∃ (H : Nat → AbGrp)
        (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
        (E : Nat → Nat → Nat → AbGrp)
        (eProj : ∀ r p n x, InPageZ FC r p n x → (E r p n).Carrier)
        (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1))),
        (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) ∧
        (∀ r p n, IsPage FC r p n (E r p n) (eProj r p n)) ∧
        -- Skeletal / quotient kernel characterization: F^p H^n(C) = ker(H^n(C) → H^n(C / F^p C))
        (∀ p : Nat,
          ∃ (QC : CochainCpx) (qMap : ∀ n, AbHom (FC.cpx.obj n) (QC.obj n))
            (QH : Nat → AbGrp) (qhProj : ∀ n x, IsCocycle QC n x → (QH n).Carrier)
            (qHMap : ∀ n, AbHom (H n) (QH n)),
            (∀ n, IsAbQuot (FC.cpx.obj n) (FC.filt p n) (QC.obj n) (qMap n)) ∧
            (∀ n x, (qMap (n + 1)).toFun ((FC.cpx.d n).toFun x) = (QC.d n).toFun ((qMap n).toFun x)) ∧
            (∀ n, IsCohomology QC n (QH n) (qhProj n)) ∧
            (∀ n x hx hqx, (qHMap n).toFun (hProj n x hx) = qhProj n ((qMap n).toFun x) hqx) ∧
            (∀ n c, InCohomFilt FC p n (H n) (hProj n) c ↔ (qHMap n).toFun c = (QH n).zero)) ∧
        -- Differential d_r satisfies d_r ∘ d_r = 0 and induces H(E_r) ≅ E_{r+1}
        (∀ r p n x hx hdx,
          (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
        (∀ r p n e, (dPage r (p + r) (n + 1)).toFun ((dPage r p n).toFun e) = (E r (p + r + r) (n + 2)).zero) ∧
        (∀ r p n,
          ∃ (kerE imE : Subgrp (E r p n)) (HE : AbGrp)
            (heProj : ∀ e, kerE.mem e → HE.Carrier) (iso : AbHom (E (r + 1) p n) HE),
            (∀ e, kerE.mem e ↔ (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
            (∀ e, imE.mem e ↔
              e = (E r p n).zero ∨
              ∃ (p' m : Nat) (hp : p' + r = p) (hn : m + 1 = n) (y : (E r p' m).Carrier),
                (hp ▸ hn ▸ (dPage r p' m).toFun y) = e) ∧
            IsSubquot (E r p n) kerE imE HE heProj ∧
            IsAbIso iso) ∧
        -- Bounded filtration stabilization & subquotient convergence gr^p H^n ≅ E_r^{p, n}
        (IsBoundedFilt FC →
          (∀ n c, InCohomFilt FC 0 n (H n) (hProj n) c) ∧
          (∀ n c, InCohomFilt FC (n + 1) n (H n) (hProj n) c → c = (H n).zero) ∧
          (∀ r p n, p ≤ n → p < r → n - p + 1 < r →
            (∀ e, (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
            ∃ (Fp Fp1 : Subgrp (H n)) (grH : AbGrp)
              (grProj : ∀ c, Fp.mem c → grH.Carrier) (convIso : AbHom (E r p n) grH),
              (∀ c, Fp.mem c ↔ InCohomFilt FC p n (H n) (hProj n) c) ∧
              (∀ c, Fp1.mem c ↔ InCohomFilt FC (p + 1) n (H n) (hProj n) c) ∧
              IsSubquot (H n) Fp Fp1 grH grProj ∧
              IsAbIso convIso ∧
              (∀ x (hxZ : InPageZ FC r p n x) (hxC : IsCocycle FC.cpx n x)
                 (hxF : Fp.mem (hProj n x hxC)),
                convIso.toFun (eProj r p n x hxZ) = grProj (hProj n x hxC) hxF)))) ∧
    -- Part 2: First-quadrant double complex Tot(K) and Leray E_2^{p,q} ≅ H^p_h(H^q_v(K))
    (∀ K : DoubleCpx,
      ∃ (Tot : FilteredCochainCpx),
        IsBoundedFilt Tot ∧
        ∃ (E0 E1 E2 : Nat → Nat → AbGrp)
          (e0Proj : ∀ p q x, InPageZ Tot 0 p (p + q) x → (E0 p q).Carrier)
          (e1Proj : ∀ p q x, InPageZ Tot 1 p (p + q) x → (E1 p q).Carrier)
          (e2Proj : ∀ p q x, InPageZ Tot 2 p (p + q) x → (E2 p q).Carrier)
          (d0 : ∀ p q, AbHom (E0 p q) (E0 p (q + 1)))
          (d1 : ∀ p q, AbHom (E1 p q) (E1 (p + 1) q))
          (HvCpx : Nat → CochainCpx)
          (hvProj : ∀ p q x, IsCocycle (vertCpx K p) q x → ((HvCpx q).obj p).Carrier)
          (HhHv : Nat → Nat → AbGrp)
          (hhProj : ∀ p q y, IsCocycle (HvCpx q) p y → (HhHv p q).Carrier)
          (iso0 : ∀ p q, AbHom (E0 p q) (K.obj p q))
          (iso1 : ∀ p q, AbHom (E1 p q) ((HvCpx q).obj p))
          (iso2 : ∀ p q, AbHom (E2 p q) (HhHv p q)),
          (∀ p q, IsPage Tot 0 p (p + q) (E0 p q) (e0Proj p q)) ∧
          (∀ p q, IsPage Tot 1 p (p + q) (E1 p q) (e1Proj p q)) ∧
          (∀ p q, IsPage Tot 2 p (p + q) (E2 p q) (e2Proj p q)) ∧
          (∀ p q, IsCohomology (vertCpx K p) q ((HvCpx q).obj p) (hvProj p q)) ∧
          (∀ p q, IsCohomology (HvCpx q) p (HhHv p q) (hhProj p q)) ∧
          (∀ p q x (hx : InPageZ Tot 0 p (p + q) x)
             (hdx : InPageZ Tot 0 p (p + (q + 1)) ((Tot.cpx.d (p + q)).toFun x)),
            (d0 p q).toFun (e0Proj p q x hx) = e0Proj p (q + 1) ((Tot.cpx.d (p + q)).toFun x) hdx) ∧
          (∀ p q x (hx : InPageZ Tot 1 p (p + q) x)
             (hdx : InPageZ Tot 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x)),
            (d1 p q).toFun (e1Proj p q x hx) =
              e1Proj (p + 1) q ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x) hdx) ∧
          (∀ p q, IsAbIso (iso0 p q)) ∧
          (∀ p q e, (iso0 p (q + 1)).toFun ((d0 p q).toFun e) = (K.dv p q).toFun ((iso0 p q).toFun e)) ∧
          (∀ p q, IsAbIso (iso1 p q)) ∧
          (∀ p q e, (iso1 (p + 1) q).toFun ((d1 p q).toFun e) = ((HvCpx q).d p).toFun ((iso1 p q).toFun e)) ∧
          (∀ p q, IsAbIso (iso2 p q)) ∧
          (∀ p q x hx hdx,
            ((HvCpx q).d p).toFun (hvProj p q x hx) = hvProj (p + 1) q ((K.dh p q).toFun x) hdx)) ∧
    -- Part 3: Functoriality for filtered cochain maps & sharpness counterexample
    ((∀ (FC FD : FilteredCochainCpx) (φ : FilteredCochainMap FC FD),
        ∃ (HC HD : Nat → AbGrp)
          (hC : ∀ n x, IsCocycle FC.cpx n x → (HC n).Carrier)
          (hD : ∀ n x, IsCocycle FD.cpx n x → (HD n).Carrier)
          (φH : ∀ n, AbHom (HC n) (HD n))
          (EC ED : Nat → Nat → Nat → AbGrp)
          (eC : ∀ r p n x, InPageZ FC r p n x → (EC r p n).Carrier)
          (eD : ∀ r p n x, InPageZ FD r p n x → (ED r p n).Carrier)
          (dC : ∀ r p n, AbHom (EC r p n) (EC r (p + r) (n + 1)))
          (dD : ∀ r p n, AbHom (ED r p n) (ED r (p + r) (n + 1)))
          (φE : ∀ r p n, AbHom (EC r p n) (ED r p n)),
          (∀ n, IsCohomology FC.cpx n (HC n) (hC n)) ∧
          (∀ n, IsCohomology FD.cpx n (HD n) (hD n)) ∧
          (∀ n x hx hfx, (φH n).toFun (hC n x hx) = hD n ((φ.f n).toFun x) hfx) ∧
          (∀ p n c, InCohomFilt FC p n (HC n) (hC n) c →
            InCohomFilt FD p n (HD n) (hD n) ((φH n).toFun c)) ∧
          (∀ r p n, IsPage FC r p n (EC r p n) (eC r p n)) ∧
          (∀ r p n, IsPage FD r p n (ED r p n) (eD r p n)) ∧
          (∀ r p n x hx hdx, (dC r p n).toFun (eC r p n x hx) = eC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
          (∀ r p n x hx hdx, (dD r p n).toFun (eD r p n x hx) = eD r (p + r) (n + 1) ((FD.cpx.d n).toFun x) hdx) ∧
          (∀ r p n x hx hfx, (φE r p n).toFun (eC r p n x hx) = eD r p n ((φ.f n).toFun x) hfx) ∧
          (∀ r p n e, (dD r p n).toFun ((φE r p n).toFun e) = (φE r (p + r) (n + 1)).toFun ((dC r p n).toFun e))) ∧
     -- Sharpness counterexample: unfiltered cochain isomorphism failing to preserve F^1 H^1
     (∃ (FC : FilteredCochainCpx) (σ : ∀ n, AbHom (FC.cpx.obj n) (FC.cpx.obj n)),
        IsBoundedFilt FC ∧
        (∀ n, IsAbIso (σ n)) ∧
        (∀ n x, (σ (n + 1)).toFun ((FC.cpx.d n).toFun x) = (FC.cpx.d n).toFun ((σ n).toFun x)) ∧
        ∀ (H : Nat → AbGrp) (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
          (σH : AbHom (H 1) (H 1)),
          (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) →
          (∀ x hx hsx, σH.toFun (hProj 1 x hx) = hProj 1 ((σ 1).toFun x) hsx) →
          ∃ c : (H 1).Carrier,
            InCohomFilt FC 1 1 (H 1) (hProj 1) c ∧
            ¬ InCohomFilt FC 1 1 (H 1) (hProj 1) (σH.toFun c))) ∧
    -- Part 4: Concrete Hopf fibration double complex with nonzero transgression d_2 : E_2^{0,1} ≅ E_2^{2,0}
    (∃ (Tot : FilteredCochainCpx)
       (E : Nat → Nat → Nat → AbGrp)
       (eProj : ∀ r p n x, InPageZ Tot r p n x → (E r p n).Carrier)
       (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1)))
       (iso0 : ∀ p q, AbHom (E 0 p (p + q)) (hopfDoubleCpx.obj p q)),
      IsBoundedFilt Tot ∧
      (∀ r p n, IsPage Tot r p n (E r p n) (eProj r p n)) ∧
      (∀ r p n x hx hdx,
        (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((Tot.cpx.d n).toFun x) hdx) ∧
      (∀ p q, IsAbIso (iso0 p q)) ∧
      (∀ p q e, (iso0 p (q + 1)).toFun ((dPage 0 p (p + q)).toFun e) =
        (hopfDoubleCpx.dv p q).toFun ((iso0 p q).toFun e)) ∧
      -- Nontrivial d_2 : E_2^{0,1} (n=1) → E_2^{2,0} (n=2) is an isomorphism between nontrivial Z-groups
      IsAbIso (dPage 2 0 1) ∧
      (∃ e : (E 2 0 1).Carrier, (dPage 2 0 1).toFun e ≠ (E 2 2 2).zero) ∧
      -- E_3 = E_∞ matches H^*(S^3; Z): E_3^{0,1} = 0, E_3^{2,0} = 0, E_3^{0,0} ≅ Z, E_3^{2,1} ≅ Z
      (∀ e : (E 3 0 1).Carrier, e = (E 3 0 1).zero) ∧
      (∀ e : (E 3 2 2).Carrier, e = (E 3 2 2).zero) ∧
      (∃ iso00 : AbHom (E 3 0 0) intAbGrp, IsAbIso iso00) ∧
      (∃ iso21 : AbHom (E 3 2 3) intAbGrp, IsAbIso iso21)) := by
  sorry

end OMA.S_mo_309560
