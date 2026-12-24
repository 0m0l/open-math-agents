import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 145270: Ribbon Algebras and Co-(dual)-quasi-triangular Hopf Algebras

Reference: https://mathoverflow.net/questions/145270

Question: Given a coquasitriangular (dual quasitriangular) Hopf algebra `(H, r)` (such as the
quantized coordinate algebra `G_q`), can one use `r` to give the category `M^H` of right
`H`-comodules the structure of a ribbon category, in analogy with the quasitriangular structure
`R` on `U_q(g)` and its category of modules?

Answer (Yes, via coribbon Hopf algebras and finite-rank duality):
1. Any coquasitriangular structure `r` on a finite-rank Hopf algebra `H` over a commutative ring
   `R` equips the category of finite-rank right `H`-comodules with a braided monoidal structure
   `Psi_{V,W}(v ⊗ w) = w_(0) ⊗ v_(0) r(v_(1), w_(1))` (invertible, natural, satisfying both
   hexagon axioms and the Yang-Baxter equation).
2. Equipping `(H, r)` with a coribbon functional `s : H -> R` (convolution-invertible, cocentral,
   `s(1) = 1`, `s(S(h)) = s(h)`, and `s(ab) = s(a_(1)) s(b_(1)) r(b_(2), a_(2)) r(a_(3), b_(3))`)
   gives the category of finite-rank right `H`-comodules the structure of a ribbon category via
   the twist `theta_V(v) = v_(0) s(v_(1))` (invertible, natural, `theta_1 = id`, satisfying the
   balancing axiom `theta_{V ⊗ W} = Psi_{W,V} ∘ Psi_{V,W} ∘ (theta_V ⊗ theta_W)` and the ribbon
   duality axiom `theta_{V*} = (theta_V)*` on the right dual comodule `V*`).
3. Under finite-rank Hopf algebra duality `H <-> H*`, a coquasitriangular structure `r` on `H`
   corresponds to a quasitriangular `R`-matrix on `H*`, a coribbon functional `s` on `(H, r)`
   corresponds to a ribbon element `v ∈ H*`, and the braiding and ribbon twist on right
   `H`-comodules agree identically with those on left `H*`-modules.
4. Concrete non-degenerate witnesses:
   - `F_5[Z/4]` with `r(g^a, g^b) = 2^(ab)` has a genuinely non-symmetric braiding (`Psi^2 ≠ id`)
     and admits two distinct non-trivial coribbon structures giving distinct non-trivial twists.
   - Sweedler's 4-dimensional Hopf algebra `H_4` over `Z` is non-commutative, non-cocommutative,
     with `S^2 ≠ id`, yet admits a coquasitriangular and coribbon structure with non-trivial
     braiding (`Psi ≠ flip`).
-/

namespace OMA.S_mo_145270

/-- Commutative ring data (self-contained, minimal imports). -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum of ring elements over a list. -/
def listSum (R : CommRingData) : {α : Type} → List α → (α → R.Carrier) → R.Carrier
  | _, [], _ => R.zero
  | _, a :: l, f => R.add (f a) (listSum R l f)

/-- A finite basis represented by a duplicate-free exhaustive list with decidable equality. -/
structure FinBasis where
  Carrier : Type
  dec : DecidableEq Carrier
  elems : List Carrier
  mem : ∀ x : Carrier, x ∈ elems
  nodup : elems.Nodup

/-- Kronecker delta on a finite basis over a commutative ring. -/
def delta (R : CommRingData) (B : FinBasis) (x y : B.Carrier) : R.Carrier :=
  @ite _ (x = y) (B.dec x y) R.one R.zero

/-- Basis sum shorthand. -/
def bSum (R : CommRingData) (B : FinBasis) (f : B.Carrier → R.Carrier) : R.Carrier :=
  listSum R B.elems f

/-- Cartesian product of two lists. -/
def prodList {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: l1, l2 => l2.map (fun b => (a, b)) ++ prodList l1 l2

/-- Helper for membership in `prodList`. -/
private def prodList_mem {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) (a : α) (b : β),
      a ∈ l1 → b ∈ l2 → (a, b) ∈ prodList l1 l2
  | [], _, _, _, ha, _ => nomatch ha
  | x :: l1, l2, a, b, ha, hb => by
      simp only [prodList, List.mem_append, List.mem_map]
      cases List.mem_cons.mp ha with
      | inl h => exact Or.inl ⟨b, hb, by rw [h]⟩
      | inr h => exact Or.inr (prodList_mem l1 l2 a b h hb)

/-- Helper for first-coordinate projection of `prodList`. -/
private def prodList_fst {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) (p : α × β), p ∈ prodList l1 l2 → p.1 ∈ l1
  | [], _, _, hp => nomatch hp
  | x :: l1, l2, p, hp => by
      simp only [prodList, List.mem_append, List.mem_map] at hp
      cases hp with
      | inl h =>
          rcases h with ⟨b, _, rfl⟩
          exact List.mem_cons_self
      | inr h =>
          exact List.mem_cons_of_mem x (prodList_fst l1 l2 p h)

/-- Helper for `Nodup` of `l2.map (fun b => (x, b))`. -/
private def mapPair_nodup {α β : Type} (x : α) :
    ∀ (l2 : List β), l2.Nodup → (l2.map (fun b => (x, b))).Nodup
  | [], _ => List.Pairwise.nil
  | b :: l2, h => by
      rcases List.pairwise_cons.mp h with ⟨hb, hl2⟩
      refine List.pairwise_cons.mpr ⟨?_, mapPair_nodup x l2 hl2⟩
      intro p hp heq
      rcases List.mem_map.mp hp with ⟨b', hb', rfl⟩
      injection heq with _ hbb
      exact hb b' hb' hbb

/-- Helper for `Nodup` of `prodList`. -/
private def prodList_nodup {α β : Type} :
    ∀ (l1 : List α) (l2 : List β), l1.Nodup → l2.Nodup → (prodList l1 l2).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | x :: l1, l2, h1, h2 => by
      rcases List.pairwise_cons.mp h1 with ⟨hx, hl1⟩
      dsimp only [prodList]
      refine List.pairwise_append.mpr ⟨mapPair_nodup x l2 h2, prodList_nodup l1 l2 hl1 h2, ?_⟩
      intro p hp1 q hp2 heq
      rcases List.mem_map.mp hp1 with ⟨b, _, rfl⟩
      subst heq
      exact hx x (prodList_fst l1 l2 (x, b) hp2) rfl

/-- Product of two finite bases. -/
def prodBasis (B1 B2 : FinBasis) : FinBasis where
  Carrier := B1.Carrier × B2.Carrier
  dec := @instDecidableEqProd B1.Carrier B2.Carrier B1.dec B2.dec
  elems := prodList B1.elems B2.elems
  mem := fun p => prodList_mem B1.elems B2.elems p.1 p.2 (B1.mem p.1) (B2.mem p.2)
  nodup := prodList_nodup B1.elems B2.elems B1.nodup B2.nodup

/-- Unit (rank-1) finite basis. -/
def unitBasis : FinBasis where
  Carrier := Unit
  dec := inferInstance
  elems := [()]
  mem := fun u => by cases u; exact List.mem_cons_self
  nodup := List.pairwise_singleton _ ()

/-- Matrix multiplication of linear maps between finite bases. -/
def matMul (R : CommRingData) {B1 B2 B3 : FinBasis}
    (g : B2.Carrier → B3.Carrier → R.Carrier)
    (f : B1.Carrier → B2.Carrier → R.Carrier) :
    B1.Carrier → B3.Carrier → R.Carrier :=
  fun x z => bSum R B2 (fun y => R.mul (f x y) (g y z))

/-- Identity matrix on a finite basis. -/
def matId (R : CommRingData) (B : FinBasis) : B.Carrier → B.Carrier → R.Carrier :=
  delta R B

/-- Transpose of a matrix on a finite basis. -/
def matTranspose {R : CommRingData} {B : FinBasis}
    (f : B.Carrier → B.Carrier → R.Carrier) : B.Carrier → B.Carrier → R.Carrier :=
  fun i j => f j i

/-- Tensor product of two matrices. -/
def tensorMat (R : CommRingData) {B1 B2 B1' B2' : FinBasis}
    (f : B1.Carrier → B1'.Carrier → R.Carrier)
    (g : B2.Carrier → B2'.Carrier → R.Carrier) :
    (prodBasis B1 B2).Carrier → (prodBasis B1' B2').Carrier → R.Carrier :=
  fun p q => R.mul (f p.1 q.1) (g p.2 q.2)

/-- Swap (flip) matrix `B1 ⊗ B2 -> B2 ⊗ B1`. -/
def flipMat (R : CommRingData) (B1 B2 : FinBasis) :
    (prodBasis B1 B2).Carrier → (prodBasis B2 B1).Carrier → R.Carrier :=
  fun p q => R.mul (delta R B1 p.1 q.2) (delta R B2 p.2 q.1)

/-- Associator matrix `(B1 ⊗ B2) ⊗ B3 -> B1 ⊗ (B2 ⊗ B3)`. -/
def assocMat (R : CommRingData) (B1 B2 B3 : FinBasis) :
    (prodBasis (prodBasis B1 B2) B3).Carrier →
    (prodBasis B1 (prodBasis B2 B3)).Carrier → R.Carrier :=
  fun p q =>
    R.mul (R.mul (delta R B1 p.1.1 q.1) (delta R B2 p.1.2 q.2.1)) (delta R B3 p.2 q.2.2)

/-- Inverse associator matrix `B1 ⊗ (B2 ⊗ B3) -> (B1 ⊗ B2) ⊗ B3`. -/
def assocInvMat (R : CommRingData) (B1 B2 B3 : FinBasis) :
    (prodBasis B1 (prodBasis B2 B3)).Carrier →
    (prodBasis (prodBasis B1 B2) B3).Carrier → R.Carrier :=
  fun p q =>
    R.mul (R.mul (delta R B1 p.1 q.1.1) (delta R B2 p.2.1 q.1.2)) (delta R B3 p.2.2 q.2)

/-- A finite-rank free Hopf algebra over a commutative ring `R` given by structure constants. -/
structure FinHopfAlg (R : CommRingData) where
  basis : FinBasis
  mul : basis.Carrier → basis.Carrier → basis.Carrier → R.Carrier
  unit : basis.Carrier → R.Carrier
  comul : basis.Carrier → basis.Carrier → basis.Carrier → R.Carrier
  counit : basis.Carrier → R.Carrier
  antipode : basis.Carrier → basis.Carrier → R.Carrier
  mul_assoc : ∀ a b c k,
    bSum R basis (fun x => R.mul (mul a b x) (mul x c k)) =
    bSum R basis (fun y => R.mul (mul b c y) (mul a y k))
  unit_mul : ∀ b k,
    bSum R basis (fun a => R.mul (unit a) (mul a b k)) = delta R basis b k
  mul_unit : ∀ a k,
    bSum R basis (fun b => R.mul (unit b) (mul a b k)) = delta R basis a k
  comul_coassoc : ∀ a b c d,
    bSum R basis (fun x => R.mul (comul a x d) (comul x b c)) =
    bSum R basis (fun y => R.mul (comul a b y) (comul y c d))
  counit_left : ∀ a c,
    bSum R basis (fun b => R.mul (comul a b c) (counit b)) = delta R basis a c
  counit_right : ∀ a b,
    bSum R basis (fun c => R.mul (comul a b c) (counit c)) = delta R basis a b
  comul_mul : ∀ a b c d,
    bSum R basis (fun k => R.mul (mul a b k) (comul k c d)) =
    bSum R basis (fun a1 => bSum R basis (fun a2 =>
      bSum R basis (fun b1 => bSum R basis (fun b2 =>
        R.mul (R.mul (comul a a1 a2) (comul b b1 b2))
              (R.mul (mul a1 b1 c) (mul a2 b2 d))))))
  comul_unit : ∀ c d,
    bSum R basis (fun k => R.mul (unit k) (comul k c d)) = R.mul (unit c) (unit d)
  counit_mul : ∀ a b,
    bSum R basis (fun k => R.mul (mul a b k) (counit k)) = R.mul (counit a) (counit b)
  counit_unit :
    bSum R basis (fun k => R.mul (unit k) (counit k)) = R.one
  antipode_left : ∀ a k,
    bSum R basis (fun a1 => bSum R basis (fun a2 =>
      bSum R basis (fun s => R.mul (R.mul (comul a a1 a2) (antipode a1 s)) (mul s a2 k)))) =
    R.mul (counit a) (unit k)
  antipode_right : ∀ a k,
    bSum R basis (fun a1 => bSum R basis (fun a2 =>
      bSum R basis (fun s => R.mul (R.mul (comul a a1 a2) (antipode a2 s)) (mul a1 s k)))) =
    R.mul (counit a) (unit k)

/-- Coquasitriangular (dual quasitriangular) structure on a finite-rank Hopf algebra `H`. -/
structure Coquasitriangular {R : CommRingData} (H : FinHopfAlg R) where
  r : H.basis.Carrier → H.basis.Carrier → R.Carrier
  rInv : H.basis.Carrier → H.basis.Carrier → R.Carrier
  r_inv_left : ∀ a b,
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
              (R.mul (rInv a1 b1) (r a2 b2)))))) =
    R.mul (H.counit a) (H.counit b)
  r_inv_right : ∀ a b,
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
              (R.mul (r a1 b1) (rInv a2 b2)))))) =
    R.mul (H.counit a) (H.counit b)
  r_mul_left : ∀ a b c,
    bSum R H.basis (fun k => R.mul (H.mul a b k) (r k c)) =
    bSum R H.basis (fun c1 => bSum R H.basis (fun c2 =>
      R.mul (H.comul c c1 c2) (R.mul (r a c1) (r b c2))))
  r_mul_right : ∀ a b c,
    bSum R H.basis (fun k => R.mul (H.mul b c k) (r a k)) =
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      R.mul (H.comul a a1 a2) (R.mul (r a1 c) (r a2 b))))
  quasi_comm : ∀ a b k,
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
              (R.mul (r a1 b1) (H.mul a2 b2 k)))))) =
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
              (R.mul (H.mul b1 a1 k) (r a2 b2))))))

/-- Squared braiding bilinear form `q(a, b) = r(b_(1), a_(1)) r(a_(2), b_(2))`. -/
def braidSqForm {R : CommRingData} {H : FinHopfAlg R} (C : Coquasitriangular H)
    (a b : H.basis.Carrier) : R.Carrier :=
  bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
    bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
      R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
            (R.mul (C.r b1 a1) (C.r a2 b2))))))

/-- Coribbon structure on a coquasitriangular Hopf algebra `(H, C)`. -/
structure Coribbon {R : CommRingData} {H : FinHopfAlg R} (C : Coquasitriangular H) where
  s : H.basis.Carrier → R.Carrier
  sInv : H.basis.Carrier → R.Carrier
  s_inv_left : ∀ a,
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      R.mul (H.comul a a1 a2) (R.mul (sInv a1) (s a2)))) = H.counit a
  s_inv_right : ∀ a,
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      R.mul (H.comul a a1 a2) (R.mul (s a1) (sInv a2)))) = H.counit a
  s_cocentral : ∀ a c,
    bSum R H.basis (fun b => R.mul (H.comul a b c) (s b)) =
    bSum R H.basis (fun b => R.mul (H.comul a c b) (s b))
  s_unit : bSum R H.basis (fun a => R.mul (H.unit a) (s a)) = R.one
  s_antipode : ∀ a, bSum R H.basis (fun b => R.mul (H.antipode a b) (s b)) = s a
  s_mul : ∀ a b,
    bSum R H.basis (fun k => R.mul (H.mul a b k) (s k)) =
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
              (R.mul (R.mul (s a1) (s b1)) (braidSqForm C a2 b2))))))

/-- A finite-rank right `H`-comodule. -/
structure RightComod {R : CommRingData} (H : FinHopfAlg R) where
  basis : FinBasis
  coact : basis.Carrier → basis.Carrier → H.basis.Carrier → R.Carrier
  coassoc : ∀ i k a b,
    bSum R basis (fun j => R.mul (coact i j b) (coact j k a)) =
    bSum R H.basis (fun c => R.mul (coact i k c) (H.comul c a b))
  counit : ∀ i j,
    bSum R H.basis (fun a => R.mul (coact i j a) (H.counit a)) = delta R basis i j

/-- Predicate that a linear map `f : V -> W` is a right `H`-comodule morphism. -/
def IsComodHom {R : CommRingData} {H : FinHopfAlg R}
    (V W : RightComod H) (f : V.basis.Carrier → W.basis.Carrier → R.Carrier) : Prop :=
  ∀ i k a,
    bSum R W.basis (fun j => R.mul (f i j) (W.coact j k a)) =
    bSum R V.basis (fun l => R.mul (V.coact i l a) (f l k))

/-- Tensor product coaction of two right `H`-comodules. -/
def tensorCoact {R : CommRingData} {H : FinHopfAlg R} (V W : RightComod H)
    (p q : (prodBasis V.basis W.basis).Carrier) (c : H.basis.Carrier) : R.Carrier :=
  bSum R H.basis (fun a => bSum R H.basis (fun b =>
    R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (H.mul a b c)))

/-- Predicate that a candidate coaction on `B` makes it a right `H`-comodule. -/
def IsRightComodCoact {R : CommRingData} (H : FinHopfAlg R) (B : FinBasis)
    (coact : B.Carrier → B.Carrier → H.basis.Carrier → R.Carrier) : Prop :=
  (∀ i k a b,
    bSum R B (fun j => R.mul (coact i j b) (coact j k a)) =
    bSum R H.basis (fun c => R.mul (coact i k c) (H.comul c a b))) ∧
  (∀ i j,
    bSum R H.basis (fun a => R.mul (coact i j a) (H.counit a)) = delta R B i j)

/-- Right dual coaction on `V*` defined via the antipode `S`. -/
def dualCoact {R : CommRingData} {H : FinHopfAlg R} (V : RightComod H)
    (i j : V.basis.Carrier) (c : H.basis.Carrier) : R.Carrier :=
  bSum R H.basis (fun a => R.mul (V.coact j i a) (H.antipode a c))

/-- Unit comodule coaction on `unitBasis`. -/
def unitCoact {R : CommRingData} (H : FinHopfAlg R)
    (_ _ : unitBasis.Carrier) (c : H.basis.Carrier) : R.Carrier :=
  H.unit c

/-- Braiding `Psi_{V,W} : V ⊗ W -> W ⊗ V` induced by a coquasitriangular structure `C`. -/
def braidMat {R : CommRingData} {H : FinHopfAlg R} (C : Coquasitriangular H)
    (V W : RightComod H) :
    (prodBasis V.basis W.basis).Carrier → (prodBasis W.basis V.basis).Carrier → R.Carrier :=
  fun p q =>
    bSum R H.basis (fun a => bSum R H.basis (fun b =>
      R.mul (R.mul (V.coact p.1 q.2 a) (W.coact p.2 q.1 b)) (C.r a b)))

/-- Inverse braiding `Psi_{V,W}^{-1} : W ⊗ V -> V ⊗ W`. -/
def braidInvMat {R : CommRingData} {H : FinHopfAlg R} (C : Coquasitriangular H)
    (V W : RightComod H) :
    (prodBasis W.basis V.basis).Carrier → (prodBasis V.basis W.basis).Carrier → R.Carrier :=
  fun p q =>
    bSum R H.basis (fun a => bSum R H.basis (fun b =>
      R.mul (R.mul (V.coact p.2 q.1 a) (W.coact p.1 q.2 b)) (C.rInv a b)))

/-- Ribbon twist `theta_V : V -> V` induced by a coribbon structure `K`. -/
def twistMat {R : CommRingData} {H : FinHopfAlg R} {C : Coquasitriangular H}
    (K : Coribbon C) (V : RightComod H) :
    V.basis.Carrier → V.basis.Carrier → R.Carrier :=
  fun i j => bSum R H.basis (fun a => R.mul (V.coact i j a) (K.s a))

/-- Inverse ribbon twist `theta_V^{-1} : V -> V`. -/
def twistInvMat {R : CommRingData} {H : FinHopfAlg R} {C : Coquasitriangular H}
    (K : Coribbon C) (V : RightComod H) :
    V.basis.Carrier → V.basis.Carrier → R.Carrier :=
  fun i j => bSum R H.basis (fun a => R.mul (V.coact i j a) (K.sInv a))

/-- Twist evaluated on any raw coaction `coact` (used for `dualCoact` and `unitCoact`). -/
def twistOfCoact {R : CommRingData} {H : FinHopfAlg R} {C : Coquasitriangular H}
    (K : Coribbon C) {B : FinBasis}
    (coact : B.Carrier → B.Carrier → H.basis.Carrier → R.Carrier) :
    B.Carrier → B.Carrier → R.Carrier :=
  fun i j => bSum R H.basis (fun a => R.mul (coact i j a) (K.s a))

/-- Quasitriangular structure (`R`-matrix) on a finite-rank Hopf algebra `A`. -/
structure Quasitriangular {R : CommRingData} (A : FinHopfAlg R) where
  rmat : A.basis.Carrier → A.basis.Carrier → R.Carrier
  rmatInv : A.basis.Carrier → A.basis.Carrier → R.Carrier
  rmat_inv_left : ∀ a b,
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      bSum R A.basis (fun b1 => bSum R A.basis (fun b2 =>
        R.mul (R.mul (rmatInv a1 b1) (rmat a2 b2))
              (R.mul (A.mul a1 a2 a) (A.mul b1 b2 b)))))) =
    R.mul (A.unit a) (A.unit b)
  rmat_inv_right : ∀ a b,
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      bSum R A.basis (fun b1 => bSum R A.basis (fun b2 =>
        R.mul (R.mul (rmat a1 b1) (rmatInv a2 b2))
              (R.mul (A.mul a1 a2 a) (A.mul b1 b2 b)))))) =
    R.mul (A.unit a) (A.unit b)
  comul_left : ∀ a b c,
    bSum R A.basis (fun d => R.mul (rmat d c) (A.comul d a b)) =
    bSum R A.basis (fun c1 => bSum R A.basis (fun c2 =>
      R.mul (R.mul (rmat a c1) (rmat b c2)) (A.mul c1 c2 c)))
  comul_right : ∀ a b c,
    bSum R A.basis (fun d => R.mul (rmat a d) (A.comul d b c)) =
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      R.mul (R.mul (rmat a1 c) (rmat a2 b)) (A.mul a1 a2 a)))
  quasi_cocomm : ∀ k a b,
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      bSum R A.basis (fun b1 => bSum R A.basis (fun b2 =>
        R.mul (R.mul (rmat a1 b1) (A.comul k a2 b2))
              (R.mul (A.mul a1 a2 a) (A.mul b1 b2 b)))))) =
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      bSum R A.basis (fun b1 => bSum R A.basis (fun b2 =>
        R.mul (R.mul (A.comul k b1 a1) (rmat a2 b2))
              (R.mul (A.mul a1 a2 a) (A.mul b1 b2 b))))))

/-- Ribbon element `v ∈ A` of a quasitriangular Hopf algebra `(A, QT)`. -/
structure RibbonElem {R : CommRingData} {A : FinHopfAlg R} (QT : Quasitriangular A) where
  v : A.basis.Carrier → R.Carrier
  vInv : A.basis.Carrier → R.Carrier
  v_inv_left : ∀ a,
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      R.mul (R.mul (vInv a1) (v a2)) (A.mul a1 a2 a))) = A.unit a
  v_inv_right : ∀ a,
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      R.mul (R.mul (v a1) (vInv a2)) (A.mul a1 a2 a))) = A.unit a
  v_central : ∀ a c,
    bSum R A.basis (fun b => R.mul (v b) (A.mul b c a)) =
    bSum R A.basis (fun b => R.mul (v b) (A.mul c b a))
  v_counit : bSum R A.basis (fun a => R.mul (v a) (A.counit a)) = R.one
  v_antipode : ∀ a, bSum R A.basis (fun b => R.mul (v b) (A.antipode b a)) = v a
  v_comul : ∀ a b,
    bSum R A.basis (fun k => R.mul (v k) (A.comul k a b)) =
    bSum R A.basis (fun a1 => bSum R A.basis (fun a2 =>
      bSum R A.basis (fun b1 => bSum R A.basis (fun b2 =>
        R.mul (R.mul (A.mul a1 a2 a) (A.mul b1 b2 b))
              (R.mul (R.mul (v a1) (v b1))
                (bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
                  bSum R A.basis (fun y1 => bSum R A.basis (fun y2 =>
                    R.mul (R.mul (A.mul x1 x2 a2) (A.mul y1 y2 b2))
                          (R.mul (QT.rmat y1 x1) (QT.rmat x2 y2))))))))))))

/-- Left module over a finite-rank Hopf algebra `A`. -/
structure LeftMod {R : CommRingData} (A : FinHopfAlg R) where
  basis : FinBasis
  act : A.basis.Carrier → basis.Carrier → basis.Carrier → R.Carrier
  act_mul : ∀ a b i k,
    bSum R A.basis (fun c => R.mul (A.mul a b c) (act c i k)) =
    bSum R basis (fun j => R.mul (act b i j) (act a j k))
  act_unit : ∀ i j,
    bSum R A.basis (fun a => R.mul (A.unit a) (act a i j)) = delta R basis i j

/-- Braiding on left `A`-modules induced by a quasitriangular structure `QT`. -/
def modBraidMat {R : CommRingData} {A : FinHopfAlg R} (QT : Quasitriangular A)
    (M N : LeftMod A) :
    (prodBasis M.basis N.basis).Carrier → (prodBasis N.basis M.basis).Carrier → R.Carrier :=
  fun p q =>
    bSum R A.basis (fun a => bSum R A.basis (fun b =>
      R.mul (R.mul (M.act a p.1 q.2) (N.act b p.2 q.1)) (QT.rmat a b)))

/-- Ribbon twist on a left `A`-module induced by a ribbon element `RB`. -/
def modTwistMat {R : CommRingData} {A : FinHopfAlg R} {QT : Quasitriangular A}
    (RB : RibbonElem QT) (M : LeftMod A) :
    M.basis.Carrier → M.basis.Carrier → R.Carrier :=
  fun i j => bSum R A.basis (fun a => R.mul (M.act a i j) (RB.v a))

/-- Main theorem for MO-145270:
1. Coquasitriangular Hopf algebras `(H, r)` make finite-rank right `H`-comodules a braided
   monoidal category (comodule isomorphism, naturality, both hexagons, Yang-Baxter).
2. Coribbon Hopf algebras `(H, r, s)` make finite-rank right `H`-comodules a ribbon category
   (invertible natural twist, unit normalization, balancing law, and dual compatibility
   `theta_{V*} = (theta_V)*`).
3. Finite-rank Hopf duality `H <-> H*` turns `(H, r, s)` into a quasitriangular ribbon Hopf
   algebra `(H*, R, v)` whose module braiding and ribbon twist coincide identically with the
   comodule braiding and ribbon twist of `(H, r, s)`.
4. Concrete non-degenerate witnesses:
   (a) A coquasitriangular Hopf algebra with genuinely non-symmetric braiding (`Psi^2 ≠ id`)
       and two distinct non-trivial coribbon structures giving distinct non-trivial twists.
   (b) A non-commutative, non-cocommutative Hopf algebra with `S^2 ≠ id` admitting a
       coquasitriangular and coribbon structure with non-trivial braiding (`Psi ≠ flip`). -/
theorem main :
    -- Part 1: Coquasitriangular -> Braided Monoidal Category M^H_fd
    (∀ (R : CommRingData) (H : FinHopfAlg R) (C : Coquasitriangular H),
      (∀ (V W : RightComod H),
        IsRightComodCoact H (prodBasis V.basis W.basis) (tensorCoact V W) ∧
        (∀ p q c,
          bSum R (prodBasis W.basis V.basis) (fun y => R.mul (braidMat C V W p y) (tensorCoact W V y q c)) =
          bSum R (prodBasis V.basis W.basis) (fun x => R.mul (tensorCoact V W p x c) (braidMat C V W x q))) ∧
        matMul R (braidInvMat C V W) (braidMat C V W) = matId R (prodBasis V.basis W.basis) ∧
        matMul R (braidMat C V W) (braidInvMat C V W) = matId R (prodBasis W.basis V.basis)) ∧
      (∀ (V V' W W' : RightComod H)
          (f : V.basis.Carrier → V'.basis.Carrier → R.Carrier)
          (g : W.basis.Carrier → W'.basis.Carrier → R.Carrier),
        IsComodHom V V' f → IsComodHom W W' g →
        matMul R (braidMat C V' W') (tensorMat R f g) =
        matMul R (tensorMat R g f) (braidMat C V W)) ∧
      (∀ (U V W : RightComod H),
        -- Hexagon 1: Psi_{U ⊗ V, W}
        (∀ p q,
          bSum R H.basis (fun a => bSum R H.basis (fun b =>
            R.mul (R.mul (tensorCoact U V p.1 q.2 a) (W.coact p.2 q.1 b)) (C.r a b))) =
          matMul R (assocMat R W.basis U.basis V.basis)
            (matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
              (matMul R (assocInvMat R U.basis W.basis V.basis)
                (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
                  (assocMat R U.basis V.basis W.basis)))) p q) ∧
        -- Hexagon 2: Psi_{U, V ⊗ W}
        (∀ p q,
          bSum R H.basis (fun a => bSum R H.basis (fun b =>
            R.mul (R.mul (U.coact p.1 q.2 a) (tensorCoact V W p.2 q.1 b)) (C.r a b))) =
          matMul R (assocInvMat R V.basis W.basis U.basis)
            (matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
              (matMul R (assocMat R V.basis U.basis W.basis)
                (matMul R (tensorMat R (braidMat C U V) (matId R W.basis))
                  (assocInvMat R U.basis V.basis W.basis)))) p q) ∧
        -- Yang-Baxter equation on (U ⊗ V) ⊗ W
        (matMul R
          (matMul R (tensorMat R (braidMat C V W) (matId R U.basis))
            (matMul R (assocInvMat R V.basis W.basis U.basis)
              (matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
                (assocMat R V.basis U.basis W.basis))))
          (tensorMat R (braidMat C U V) (matId R W.basis)) =
        matMul R (assocInvMat R W.basis V.basis U.basis)
          (matMul R (tensorMat R (matId R W.basis) (braidMat C U V))
            (matMul R (assocMat R W.basis U.basis V.basis)
              (matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
                (matMul R (assocInvMat R U.basis W.basis V.basis)
                  (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
                    (assocMat R U.basis V.basis W.basis))))))))) ∧
    -- Part 2: Coribbon -> Ribbon Category M^H_fd
    (∀ (R : CommRingData) (H : FinHopfAlg R) (C : Coquasitriangular H) (K : Coribbon C),
      IsRightComodCoact H unitBasis (unitCoact H) ∧
      twistOfCoact K (unitCoact H) = matId R unitBasis ∧
      (∀ (V : RightComod H),
        IsComodHom V V (twistMat K V) ∧
        matMul R (twistInvMat K V) (twistMat K V) = matId R V.basis ∧
        matMul R (twistMat K V) (twistInvMat K V) = matId R V.basis ∧
        IsRightComodCoact H V.basis (dualCoact V) ∧
        twistOfCoact K (dualCoact V) = matTranspose (twistMat K V)) ∧
      (∀ (V W : RightComod H) (f : V.basis.Carrier → W.basis.Carrier → R.Carrier),
        IsComodHom V W f →
        matMul R (twistMat K W) f = matMul R f (twistMat K V)) ∧
      (∀ (V W : RightComod H),
        twistOfCoact K (tensorCoact V W) =
        matMul R (matMul R (braidMat C W V) (braidMat C V W))
          (tensorMat R (twistMat K V) (twistMat K W)))) ∧
    -- Part 3: Finite-rank Duality (H, r, s) <-> (H*, R, v)
    (∀ (R : CommRingData) (H : FinHopfAlg R) (C : Coquasitriangular H) (K : Coribbon C),
      ∃ (Hstar : FinHopfAlg R) (QT : Quasitriangular Hstar) (RB : RibbonElem QT)
        (toMod : RightComod H → LeftMod Hstar),
        (∀ V, (toMod V).basis = V.basis) ∧
        (∀ (V W : RightComod H),
          HEq (modBraidMat QT (toMod V) (toMod W)) (braidMat C V W) ∧
          HEq (modTwistMat RB (toMod V)) (twistMat K V))) ∧
    -- Part 4a: Non-symmetric braiding & non-unique non-trivial twists (F_5[Z/4])
    (∃ (R : CommRingData) (H : FinHopfAlg R) (C : Coquasitriangular H)
        (K1 K2 : Coribbon C) (V : RightComod H),
      matMul R (braidMat C V V) (braidMat C V V) ≠ matId R (prodBasis V.basis V.basis) ∧
      twistMat K1 V ≠ matId R V.basis ∧
      twistMat K2 V ≠ matId R V.basis ∧
      twistMat K1 V ≠ twistMat K2 V) ∧
    -- Part 4b: Non-commutative, non-cocommutative, S^2 ≠ id witness (Sweedler H_4)
    (∃ (R : CommRingData) (H : FinHopfAlg R) (C : Coquasitriangular H)
        (K : Coribbon C) (V : RightComod H),
      (∃ a b k, H.mul a b k ≠ H.mul b a k) ∧
      (∃ a b c, H.comul a b c ≠ H.comul a c b) ∧
      (∃ a k, bSum R H.basis (fun b => R.mul (H.antipode a b) (H.antipode b k)) ≠ delta R H.basis a k) ∧
      braidMat C V V ≠ flipMat R V.basis V.basis) := by
  sorry

end OMA.S_mo_145270
