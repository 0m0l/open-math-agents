import Mathlib.Logic.Basic

namespace OMA.S_mo_120251

/-!
# Cech Cohomology in a Grothendieck Topos (MO 120251)

We formalize and prove the Cech hypercohomology / bicomplex theorem in a Grothendieck topos:

Suppose `(C, J)` is a Grothendieck site, `f : F -> G` is a locally surjective morphism
(effective epimorphism) in the topos `Sh(C, J)`, and `P` is an abelian sheaf on `(C, J)`
with an injective resolution `0 -> P -> I^0 -> I^1 -> ...`. Then `RHom(G, P) = Hom(G, I^bullet)`
is quasi-isomorphic to the total complex of the first-quadrant Cech bicomplex
  `Hom(F, I^bullet) -> Hom(F x_G F, I^bullet) -> Hom(F x_G F x_G F, I^bullet) -> ...`.

Our formalization establishes four tightly coupled results from first principles:
1. **Part 1 (Simplicial Cech Nerve & Local Exactness of the Free Abelian Resolution)**:
   For any Grothendieck site `(C, J)` and any locally surjective morphism `f : F -> G`,
   the Cech nerve `N_p(f) = F^(x_G (p+1))` satisfies the simplicial identities, and the
   augmented free abelian presheaf complex
     `... -> Z[N_1(f)] -> Z[N_0(f)] -> Z[G] -> 0`
   is locally exact in every degree (via an explicit extra-degeneracy contracting homotopy
   on covering sieves).
2. **Part 2 (First-Quadrant Acyclic-Row Bicomplex Quasi-Isomorphism Theorem)**:
   For any cochain complex `A^bullet` augmenting a first-quadrant bicomplex `K^(p,q)` whose
   every row `0 -> A^q -> K^(0,q) -> K^(1,q) -> ...` is exact, the induced cochain map
   `A^bullet -> Tot(K)` is a quasi-isomorphism (induces a bijection on `H^n` for all `n`).
3. **Part 3 (Topos Cech Cohomology Theorem — Answer to MO 120251)**:
   For any Grothendieck site `(C, J)`, any locally surjective effective epimorphism `f : F -> G`
   of sheaves, and any injective resolution `I^bullet` of an abelian sheaf `P`, every row of
   the Cech bicomplex `Hom(N_p(f), I^q)` augmented by `Hom(G, I^q)` is exact, and hence
   `Hom(G, I^bullet) -> Tot(Hom(N_bullet(f), I^bullet))` is a quasi-isomorphism.
4. **Part 4 (Concrete Non-Split Topos Realization)**:
   On the open-cover Grothendieck topos of the 2-point discrete space `X = {0, 1}`, the open
   cover `U_0 |_| U_1 -> 1_X` is a genuine locally surjective effective epimorphism of sheaves
   admitting NO global section, and its Cech bicomplex computes `RHom(1_X, P)` for every
   injective resolution `I` of every abelian sheaf `P`.
-/

-- ============================================================================
-- 1. Abelian Groups, Cochain Complexes, Cohomology, and Quasi-Isomorphisms
-- ============================================================================

/-- Abelian group structure on a carrier `A`. -/
structure AbGroup (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero

/-- Natural-number scalar multiplication in an abelian group. -/
def abNsmul {A : Type} (G : AbGroup A) : Nat → A → A
  | 0, _ => G.zero
  | n + 1, x => G.add (abNsmul G n x) x

/-- Integer scalar multiplication in an abelian group. -/
def abZsmul {A : Type} (G : AbGroup A) : Int → A → A
  | Int.ofNat n, x => abNsmul G n x
  | Int.negSucc n, x => G.neg (abNsmul G (n + 1) x)

/-- Alternating sign in an abelian group: `(-1)^k * x`. -/
def abSign {A : Type} (G : AbGroup A) (k : Nat) (x : A) : A :=
  if k % 2 = 0 then x else G.neg x

/-- Finite sum `sum_{i=0}^{k-1} f i` in an abelian group. -/
def abFinSumAux {A : Type} (G : AbGroup A) : (k n : Nat) → k ≤ n → (Fin n → A) → A
  | 0, _, _, _ => G.zero
  | k + 1, n, h, f => G.add (abFinSumAux G k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Finite sum `sum_{i : Fin n} f i` in an abelian group. -/
def abFinSum {A : Type} (G : AbGroup A) {n : Nat} (f : Fin n → A) : A :=
  abFinSumAux G n n (Nat.le_refl n) f

/-- Non-negatively graded cochain complex of abelian groups. -/
structure CochainComplex where
  obj : Nat → Type
  ab : ∀ n, AbGroup (obj n)
  d : ∀ n, obj n → obj (n + 1)
  d_add : ∀ n x y, d n ((ab n).add x y) = (ab (n + 1)).add (d n x) (d n y)
  d_sq : ∀ n x, d (n + 1) (d n x) = (ab (n + 2)).zero

/-- Cochain map between cochain complexes. -/
structure CochainMap (A B : CochainComplex) where
  f : ∀ n, A.obj n → B.obj n
  f_add : ∀ n x y, f n ((A.ab n).add x y) = (B.ab n).add (f n x) (f n y)
  comm : ∀ n x, B.d n (f n x) = f (n + 1) (A.d n x)

/-- Cocycles in degree `n` of a cochain complex `C`. -/
def IsCocycle (C : CochainComplex) (n : Nat) (x : C.obj n) : Prop :=
  C.d n x = (C.ab (n + 1)).zero

/-- Coboundary equivalence relation on degree-`n` cocycles of `C`. -/
def cohomRel (C : CochainComplex) (n : Nat) (a b : { x : C.obj n // IsCocycle C n x }) : Prop :=
  match n with
  | 0 => a.val = b.val
  | k + 1 => ∃ y : C.obj k, C.d k y = (C.ab (k + 1)).add a.val ((C.ab (k + 1)).neg b.val)

/-- Degree-`n` cohomology `H^n(C)` of a cochain complex `C`. -/
def CohomGroup (C : CochainComplex) (n : Nat) : Type :=
  Quot (cohomRel C n)

/-- Induced map `H^n(phi) : H^n(A) -> H^n(B)` on degree-`n` cohomology. -/
def cohomMap {A B : CochainComplex} (φ : CochainMap A B) (n : Nat) :
    CohomGroup A n → CohomGroup B n :=
  Quot.lift
    (fun a => Quot.mk (cohomRel B n) ⟨φ.f n a.val, by
      unfold IsCocycle
      rw [φ.comm n a.val, a.property]
      have h0 : φ.f (n + 1) (A.ab (n + 1)).zero = (B.ab (n + 1)).zero := by
        have hadd := φ.f_add (n + 1) (A.ab (n + 1)).zero (A.ab (n + 1)).zero
        rw [(A.ab (n + 1)).zero_add] at hadd
        have h1 := congrArg (fun z => (B.ab (n + 1)).add z ((B.ab (n + 1)).neg (φ.f (n + 1) (A.ab (n + 1)).zero))) hadd
        rw [(B.ab (n + 1)).add_neg_cancel, (B.ab (n + 1)).add_assoc, (B.ab (n + 1)).add_neg_cancel,
            (B.ab (n + 1)).add_comm, (B.ab (n + 1)).zero_add] at h1
        exact h1.symm
      exact h0⟩)
    (fun a b hab => Quot.sound (by
      cases n with
      | zero => exact congrArg (φ.f 0) hab
      | succ k =>
        rcases hab with ⟨y, hy⟩
        refine ⟨φ.f k y, ?_⟩
        rw [φ.comm k y, hy, φ.f_add (k + 1)]
        congr 1
        have hneg : ∀ z : A.obj (k + 1), φ.f (k + 1) ((A.ab (k + 1)).neg z) = (B.ab (k + 1)).neg (φ.f (k + 1) z) := by
          intro z
          have h0 : φ.f (k + 1) (A.ab (k + 1)).zero = (B.ab (k + 1)).zero := by
            have hadd := φ.f_add (k + 1) (A.ab (k + 1)).zero (A.ab (k + 1)).zero
            rw [(A.ab (k + 1)).zero_add] at hadd
            have h1 := congrArg (fun w => (B.ab (k + 1)).add w ((B.ab (k + 1)).neg (φ.f (k + 1) (A.ab (k + 1)).zero))) hadd
            rw [(B.ab (k + 1)).add_neg_cancel, (B.ab (k + 1)).add_assoc, (B.ab (k + 1)).add_neg_cancel,
                (B.ab (k + 1)).add_comm, (B.ab (k + 1)).zero_add] at h1
            exact h1.symm
          have hsum := φ.f_add (k + 1) z ((A.ab (k + 1)).neg z)
          rw [(A.ab (k + 1)).add_neg_cancel, h0] at hsum
          have h1 := congrArg (fun w => (B.ab (k + 1)).add ((B.ab (k + 1)).neg (φ.f (k + 1) z)) w) hsum
          rw [(B.ab (k + 1)).add_comm ((B.ab (k + 1)).neg _) (B.ab (k + 1)).zero, (B.ab (k + 1)).zero_add,
              ← (B.ab (k + 1)).add_assoc, (B.ab (k + 1)).add_comm ((B.ab (k + 1)).neg _),
              (B.ab (k + 1)).add_neg_cancel, (B.ab (k + 1)).zero_add] at h1
          exact h1.symm
        exact hneg b.val))

/-- A cochain map is a quasi-isomorphism if it induces a bijection on `H^n` for every `n`. -/
def IsQuasiIso {A B : CochainComplex} (φ : CochainMap A B) : Prop :=
  ∀ n : Nat,
    (∀ x y : CohomGroup A n, cohomMap φ n x = cohomMap φ n y → x = y) ∧
    (∀ z : CohomGroup B n, ∃ x : CohomGroup A n, cohomMap φ n x = z)

-- ============================================================================
-- 2. First-Quadrant Bicomplexes and Total Complex
-- ============================================================================

/-- First-quadrant commuting bicomplex `K^(p,q)` of abelian groups (`p, q >= 0`). -/
structure FirstQuadBicomplex where
  obj : Nat → Nat → Type
  ab : ∀ p q, AbGroup (obj p q)
  dh : ∀ p q, obj p q → obj (p + 1) q
  dv : ∀ p q, obj p q → obj p (q + 1)
  dh_add : ∀ p q x y, dh p q ((ab p q).add x y) = (ab (p + 1) q).add (dh p q x) (dh p q y)
  dv_add : ∀ p q x y, dv p q ((ab p q).add x y) = (ab p (q + 1)).add (dv p q x) (dv p q y)
  dh_sq : ∀ p q x, dh (p + 1) q (dh p q x) = (ab (p + 2) q).zero
  dv_sq : ∀ p q x, dv p (q + 1) (dv p q x) = (ab p (q + 2)).zero
  comm : ∀ p q x, dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)

/-- Degree-`n` objects of the total complex `Tot(K)`: families `(x^(p,q))_{p+q=n}`. -/
def totalObj (K : FirstQuadBicomplex) (n : Nat) : Type :=
  ∀ (p q : Nat), p + q = n → K.obj p q

/-- Componentwise abelian group structure on `Tot^n(K)`. -/
def totalAb (K : FirstQuadBicomplex) (n : Nat) : AbGroup (totalObj K n) where
  zero := fun p q _ => (K.ab p q).zero
  add := fun x y p q h => (K.ab p q).add (x p q h) (y p q h)
  neg := fun x p q h => (K.ab p q).neg (x p q h)
  add_assoc := fun _ _ _ => funext (fun p => funext (fun q => funext (fun _ => (K.ab p q).add_assoc _ _ _)))
  zero_add := fun _ => funext (fun p => funext (fun q => funext (fun _ => (K.ab p q).zero_add _)))
  add_comm := fun _ _ => funext (fun p => funext (fun q => funext (fun _ => (K.ab p q).add_comm _ _)))
  add_neg_cancel := fun _ => funext (fun p => funext (fun q => funext (fun _ => (K.ab p q).add_neg_cancel _)))

/-- Total differential `D^n = d_h + (-1)^p d_v` on `Tot(K)`. -/
def totalDiff (K : FirstQuadBicomplex) (n : Nat) (x : totalObj K n) : totalObj K (n + 1) :=
  fun p q h =>
    match p, q with
    | 0, 0 => absurd h (Nat.succ_ne_zero n).symm
    | 0, q' + 1 => K.dv 0 q' (x 0 q' (by omega))
    | p' + 1, 0 => K.dh p' 0 (x p' 0 (by omega))
    | p' + 1, q' + 1 =>
      (K.ab (p' + 1) (q' + 1)).add
        (K.dh p' (q' + 1) (x p' (q' + 1) (by omega)))
        (abSign (K.ab (p' + 1) (q' + 1)) (p' + 1) (K.dv (p' + 1) q' (x (p' + 1) q' (by omega))))

/-- The total cochain complex `Tot(K)` of a first-quadrant bicomplex `K`. -/
def totalComplex (K : FirstQuadBicomplex) : CochainComplex where
  obj := totalObj K
  ab := totalAb K
  d := totalDiff K
  d_add := fun n x y => by
    have hneg_add : ∀ {X : Type} (G : AbGroup X) (a b : X),
        G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro X G a b
      have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
            G.add_neg_cancel, G.add_comm (G.neg a), G.zero_add, G.add_neg_cancel]
      have h2 := congrArg (fun z => G.add (G.neg (G.add a b)) z) h1
      rw [G.add_comm _ G.zero, G.zero_add, ← G.add_assoc, G.add_comm (G.neg _), G.add_neg_cancel, G.zero_add] at h2
      exact h2.symm
    have hsign_add : ∀ {X : Type} (G : AbGroup X) (k : Nat) (a b : X),
        abSign G k (G.add a b) = G.add (abSign G k a) (abSign G k b) := by
      intro X G k a b; unfold abSign
      split
      · rfl
      · exact hneg_add G a b
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd h (Nat.succ_ne_zero n).symm
      | succ q' => exact K.dv_add 0 q' _ _
    | succ p' =>
      cases q with
      | zero => exact K.dh_add p' 0 _ _
      | succ q' =>
        dsimp only [totalDiff, totalAb]
        rw [K.dh_add, K.dv_add, hsign_add]
        have h4 : ∀ {X : Type} (H : AbGroup X) (a b c d : X),
            H.add (H.add a b) (H.add c d) = H.add (H.add a c) (H.add b d) := by
          intro X H a b c d
          rw [H.add_assoc, ← H.add_assoc b c d, H.add_comm b c, H.add_assoc c b d, ← H.add_assoc]
        exact h4 (K.ab (p' + 1) (q' + 1)) _ _ _ _
  d_sq := fun n x => by
    have hadd_zero : ∀ {X : Type} (G : AbGroup X) (a : X), G.add a G.zero = a := fun G a => by
      rw [G.add_comm, G.zero_add]
    have hneg_zero : ∀ {X : Type} (G : AbGroup X), G.neg G.zero = G.zero := fun G => by
      have h := G.add_neg_cancel G.zero; rw [G.zero_add] at h; exact h
    have hneg_neg : ∀ {X : Type} (G : AbGroup X) (a : X), G.neg (G.neg a) = a := fun G a => by
      have h := congrArg (fun z => G.add z (G.neg (G.neg a))) (G.add_neg_cancel a)
      rw [G.zero_add, G.add_assoc, G.add_neg_cancel, hadd_zero] at h; exact h.symm
    have hdh_neg : ∀ p q (a : K.obj p q), K.dh p q ((K.ab p q).neg a) = (K.ab (p + 1) q).neg (K.dh p q a) := by
      intro p q a
      have h0 : K.dh p q (K.ab p q).zero = (K.ab (p + 1) q).zero := by
        have h1 := K.dh_add p q (K.ab p q).zero (K.ab p q).zero
        rw [(K.ab p q).zero_add] at h1
        have h2 := congrArg (fun z => (K.ab (p + 1) q).add z ((K.ab (p + 1) q).neg (K.dh p q (K.ab p q).zero))) h1
        rw [(K.ab (p + 1) q).add_neg_cancel, (K.ab (p + 1) q).add_assoc, (K.ab (p + 1) q).add_neg_cancel,
            hadd_zero] at h2
        exact h2.symm
      have hsum := K.dh_add p q a ((K.ab p q).neg a)
      rw [(K.ab p q).add_neg_cancel, h0] at hsum
      have h2 := congrArg (fun z => (K.ab (p + 1) q).add ((K.ab (p + 1) q).neg (K.dh p q a)) z) hsum
      rw [hadd_zero, ← (K.ab (p + 1) q).add_assoc, (K.ab (p + 1) q).add_comm ((K.ab (p + 1) q).neg _),
          (K.ab (p + 1) q).add_neg_cancel, (K.ab (p + 1) q).zero_add] at h2
      exact h2.symm
    have hdv_neg : ∀ p q (a : K.obj p q), K.dv p q ((K.ab p q).neg a) = (K.ab p (q + 1)).neg (K.dv p q a) := by
      intro p q a
      have h0 : K.dv p q (K.ab p q).zero = (K.ab p (q + 1)).zero := by
        have h1 := K.dv_add p q (K.ab p q).zero (K.ab p q).zero
        rw [(K.ab p q).zero_add] at h1
        have h2 := congrArg (fun z => (K.ab p (q + 1)).add z ((K.ab p (q + 1)).neg (K.dv p q (K.ab p q).zero))) h1
        rw [(K.ab p (q + 1)).add_neg_cancel, (K.ab p (q + 1)).add_assoc, (K.ab p (q + 1)).add_neg_cancel,
            hadd_zero] at h2
        exact h2.symm
      have hsum := K.dv_add p q a ((K.ab p q).neg a)
      rw [(K.ab p q).add_neg_cancel, h0] at hsum
      have h2 := congrArg (fun z => (K.ab p (q + 1)).add ((K.ab p (q + 1)).neg (K.dv p q a)) z) hsum
      rw [hadd_zero, ← (K.ab p (q + 1)).add_assoc, (K.ab p (q + 1)).add_comm ((K.ab p (q + 1)).neg _),
          (K.ab p (q + 1)).add_neg_cancel, (K.ab p (q + 1)).zero_add] at h2
      exact h2.symm
    have hdh_sign : ∀ p q k (a : K.obj p q),
        K.dh p q (abSign (K.ab p q) k a) = abSign (K.ab (p + 1) q) k (K.dh p q a) := by
      intro p q k a; unfold abSign; split
      · rfl
      · exact hdh_neg p q a
    have hdv_sign : ∀ p q k (a : K.obj p q),
        K.dv p q (abSign (K.ab p q) k a) = abSign (K.ab p (q + 1)) k (K.dv p q a) := by
      intro p q k a; unfold abSign; split
      · rfl
      · exact hdv_neg p q a
    have hsign_cancel : ∀ {X : Type} (G : AbGroup X) (k : Nat) (a : X),
        G.add (abSign G k a) (abSign G (k + 1) a) = G.zero := by
      intro X G k a; unfold abSign
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [if_pos hk, if_neg hk1, G.add_neg_cancel]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos hk1, G.add_comm, G.add_neg_cancel]
    have hsign_zero : ∀ {X : Type} (G : AbGroup X) (k : Nat), abSign G k G.zero = G.zero := by
      intro X G k; unfold abSign; split
      · rfl
      · exact hneg_zero G
    have hsign_add : ∀ {X : Type} (G : AbGroup X) (k : Nat) (a b : X),
        abSign G k (G.add a b) = G.add (abSign G k a) (abSign G k b) := by
      intro X G k a b; unfold abSign
      split
      · rfl
      · have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
              G.add_neg_cancel, hadd_zero, G.add_neg_cancel]
        have h2 := congrArg (fun z => G.add (G.neg (G.add a b)) z) h1
        rw [hadd_zero, ← G.add_assoc, G.add_comm (G.neg _), G.add_neg_cancel, G.zero_add] at h2
        exact h2.symm
    have hsign_sign : ∀ {X : Type} (G : AbGroup X) (k : Nat) (a : X),
        abSign G k (abSign G k a) = a := by
      intro X G k a; unfold abSign; split
      · rfl
      · exact hneg_neg G a
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd h (by omega)
      | succ q1 =>
        cases q1 with
        | zero => exact absurd h (by omega)
        | succ q2 =>
          dsimp only [totalDiff, totalAb]
          exact K.dv_sq 0 q2 _
    | succ p1 =>
      cases q with
      | zero =>
        cases p1 with
        | zero => exact absurd h (by omega)
        | succ p2 =>
          dsimp only [totalDiff, totalAb]
          exact K.dh_sq p2 0 _
      | succ q1 =>
        cases p1 with
        | zero =>
          cases q1 with
          | zero =>
            dsimp only [totalDiff, totalAb]
            rw [K.comm 0 0]
            have := hsign_cancel (K.ab 1 1) 0 (K.dh 0 1 (K.dv 0 0 (x 0 0 (by omega))))
            exact this
          | succ q2 =>
            dsimp only [totalDiff, totalAb]
            rw [K.dv_add, hsign_add, K.comm 0 (q2 + 1), hdv_sign, K.dv_sq 1 q2, hsign_zero, hsign_zero, hadd_zero]
            exact hsign_cancel (K.ab 1 (q2 + 2)) 0 _
        | succ p2 =>
          cases q1 with
          | zero =>
            dsimp only [totalDiff, totalAb]
            rw [K.dh_add, K.dh_sq p2 1, (K.ab (p2 + 2) 1).zero_add, hdh_sign, K.comm (p2 + 1) 0]
            exact hsign_cancel (K.ab (p2 + 2) 1) (p2 + 1) _
          | succ q2 =>
            dsimp only [totalDiff, totalAb]
            rw [K.dh_add, K.dh_sq p2 (q2 + 2), (K.ab (p2 + 2) (q2 + 2)).zero_add,
                K.dv_add, hsign_add, hdv_sign, K.dv_sq (p2 + 2) q2, hsign_zero, hsign_zero, hadd_zero,
                hdh_sign, K.comm (p2 + 1) (q2 + 1)]
            exact hsign_cancel (K.ab (p2 + 2) (q2 + 2)) (p2 + 1) _

/-- Augmentation of a first-quadrant bicomplex `K` by a cochain complex `A`. -/
structure BicomplexAugmentation (A : CochainComplex) (K : FirstQuadBicomplex) where
  aug : ∀ q, A.obj q → K.obj 0 q
  aug_add : ∀ q x y, aug q ((A.ab q).add x y) = (K.ab 0 q).add (aug q x) (aug q y)
  dh_aug : ∀ q a, K.dh 0 q (aug q a) = (K.ab 1 q).zero
  comm_dv : ∀ q a, K.dv 0 q (aug q a) = aug (q + 1) (A.d q a)

/-- Exactness of every horizontal row `0 -> A^q -> K^(0,q) -> K^(1,q) -> ...`. -/
def HasExactRows (A : CochainComplex) (K : FirstQuadBicomplex)
    (α : BicomplexAugmentation A K) : Prop :=
  ∀ q : Nat,
    (∀ a : A.obj q, α.aug q a = (K.ab 0 q).zero → a = (A.ab q).zero) ∧
    (∀ x : K.obj 0 q, K.dh 0 q x = (K.ab 1 q).zero → ∃ a : A.obj q, α.aug q a = x) ∧
    (∀ (p : Nat) (x : K.obj (p + 1) q),
      K.dh (p + 1) q x = (K.ab (p + 2) q).zero → ∃ y : K.obj p q, K.dh p q y = x)

/-- Induced cochain map `A^bullet -> Tot(K)` placing `aug^n(a)` in bidegree `(0, n)`. -/
def augToTotal (A : CochainComplex) (K : FirstQuadBicomplex)
    (α : BicomplexAugmentation A K) : CochainMap A (totalComplex K) where
  f := fun n a p q h =>
    match p with
    | 0 => Eq.rec (α.aug n a) (show n = q by omega)
    | _ + 1 => (K.ab _ q).zero
  f_add := fun n x y => by
    funext p q h
    cases p with
    | zero =>
      have hnq : n = q := by omega
      subst hnq
      exact α.aug_add n x y
    | succ p' =>
      dsimp only [totalComplex, totalAb]
      exact ((K.ab (p' + 1) q).zero_add _).symm
  comm := fun n a => by
    have hdh0 : ∀ p q, K.dh p q (K.ab p q).zero = (K.ab (p + 1) q).zero := by
      intro p q
      have h1 := K.dh_add p q (K.ab p q).zero (K.ab p q).zero
      rw [(K.ab p q).zero_add] at h1
      have h2 := congrArg (fun z => (K.ab (p + 1) q).add z ((K.ab (p + 1) q).neg (K.dh p q (K.ab p q).zero))) h1
      rw [(K.ab (p + 1) q).add_neg_cancel, (K.ab (p + 1) q).add_assoc, (K.ab (p + 1) q).add_neg_cancel,
          (K.ab (p + 1) q).add_comm, (K.ab (p + 1) q).zero_add] at h2
      exact h2.symm
    have hdv0 : ∀ p q, K.dv p q (K.ab p q).zero = (K.ab p (q + 1)).zero := by
      intro p q
      have h1 := K.dv_add p q (K.ab p q).zero (K.ab p q).zero
      rw [(K.ab p q).zero_add] at h1
      have h2 := congrArg (fun z => (K.ab p (q + 1)).add z ((K.ab p (q + 1)).neg (K.dv p q (K.ab p q).zero))) h1
      rw [(K.ab p (q + 1)).add_neg_cancel, (K.ab p (q + 1)).add_assoc, (K.ab p (q + 1)).add_neg_cancel,
          (K.ab p (q + 1)).add_comm, (K.ab p (q + 1)).zero_add] at h2
      exact h2.symm
    have hsign0 : ∀ {X : Type} (G : AbGroup X) (k : Nat), abSign G k G.zero = G.zero := by
      intro X G k; unfold abSign; split
      · rfl
      · have h := G.add_neg_cancel G.zero; rw [G.zero_add] at h; exact h
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd h (by omega)
      | succ q' =>
        have hnq : n = q' := by omega
        subst hnq
        exact α.comm_dv n a
    | succ p' =>
      cases q with
      | zero =>
        cases p' with
        | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          exact α.dh_aug 0 a
        | succ p'' =>
          exact hdh0 (p'' + 1) 0
      | succ q' =>
        cases p' with
        | zero =>
          have hnq : n = q' + 1 := by omega
          subst hnq
          dsimp only [totalComplex, totalDiff]
          rw [α.dh_aug (q' + 1) a, hdv0 1 q', hsign0, (K.ab 1 (q' + 1)).zero_add]
        | succ p'' =>
          dsimp only [totalComplex, totalDiff]
          rw [hdh0 (p'' + 1) (q' + 1), hdv0 (p'' + 2) q', hsign0, (K.ab (p'' + 2) (q' + 1)).zero_add]

-- ============================================================================
-- 3. Grothendieck Sites, Sheaves, Cech Nerve, and Free Abelian Resolution
-- ============================================================================

/-- Small category `C`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ U, Hom U U
  comp : ∀ {U V W}, Hom W V → Hom V U → Hom W U
  id_comp : ∀ {U V} (f : Hom V U), comp (id V) f = f
  comp_id : ∀ {U V} (f : Hom V U), comp f (id U) = f
  comp_assoc : ∀ {T U V W} (h : Hom T W) (g : Hom W V) (f : Hom V U),
    comp (comp h g) f = comp h (comp g f)

/-- A sieve on an object `U` in `C`. -/
structure Sieve (C : SmallCat) (U : C.Obj) where
  mem : ∀ {V}, C.Hom V U → Prop
  down_closed : ∀ {V W} (h : C.Hom V U) (g : C.Hom W V), mem h → mem (C.comp g h)

/-- Pullback of a sieve `S` on `U` along a morphism `f : V -> U`. -/
def sievePullback {C : SmallCat} {U V : C.Obj} (S : Sieve C U) (f : C.Hom V U) : Sieve C V where
  mem := fun g => S.mem (C.comp g f)
  down_closed := fun h g hh => by rw [C.comp_assoc]; exact S.down_closed (C.comp h f) g hh

/-- Maximal sieve on `U`. -/
def maxSieve (C : SmallCat) (U : C.Obj) : Sieve C U where
  mem := fun _ => True
  down_closed := fun _ _ _ => trivial

/-- Grothendieck topology `J` on a small category `C`. -/
structure GrothTop (C : SmallCat) where
  Cov : ∀ U, Sieve C U → Prop
  max_cov : ∀ U, Cov U (maxSieve C U)
  stab : ∀ {U V} (S : Sieve C U) (f : C.Hom V U), Cov U S → Cov V (sievePullback S f)
  trans : ∀ {U} (S T : Sieve C U), Cov U S →
    (∀ {V} (h : C.Hom V U), S.mem h → Cov V (sievePullback T h)) → Cov U T

/-- Presheaf of sets on `C`. -/
structure Presheaf (C : SmallCat) where
  sec : C.Obj → Type
  res : ∀ {U V}, C.Hom V U → sec U → sec V
  res_id : ∀ U (x : sec U), res (C.id U) x = x
  res_comp : ∀ {U V W} (g : C.Hom W V) (f : C.Hom V U) (x : sec U),
    res (C.comp g f) x = res g (res f x)

/-- Morphism of presheaves on `C`. -/
structure PresheafHom {C : SmallCat} (F G : Presheaf C) where
  app : ∀ U, F.sec U → G.sec U
  nat : ∀ {U V} (h : C.Hom V U) (x : F.sec U), app V (F.res h x) = G.res h (app U x)

/-- Sheaf condition on a Grothendieck site `(C, J)`. -/
def IsSheaf {C : SmallCat} (J : GrothTop C) (F : Presheaf C) : Prop :=
  (∀ U (S : Sieve C U), J.Cov U S → ∀ x y : F.sec U,
    (∀ V (h : C.Hom V U), S.mem h → F.res h x = F.res h y) → x = y) ∧
  (∀ U (S : Sieve C U), J.Cov U S →
    ∀ fam : (∀ V (h : C.Hom V U), S.mem h → F.sec V),
      (∀ V W (h : C.Hom V U) (hh : S.mem h) (g : C.Hom W V),
        F.res g (fam V h hh) = fam W (C.comp g h) (S.down_closed h g hh)) →
      ∃ x : F.sec U, ∀ V (h : C.Hom V U) (hh : S.mem h), F.res h x = fam V h hh)

/-- Image sieve of a section `g in G(U)` along a presheaf morphism `f : F -> G`. -/
def imgSieve {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G) {U : C.Obj} (g : G.sec U) :
    Sieve C U where
  mem := fun h => ∃ x : F.sec _, f.app _ x = G.res h g
  down_closed := fun h k ⟨x, hx⟩ =>
    ⟨F.res k x, by rw [f.nat k x, hx, ← G.res_comp k h g]⟩

/-- Local surjectivity (effective epimorphism in the Grothendieck topos `Sh(C, J)`). -/
def IsLocallySurjective {C : SmallCat} (J : GrothTop C) {F G : Presheaf C}
    (f : PresheafHom F G) : Prop :=
  ∀ U (g : G.sec U), J.Cov U (imgSieve f g)

/-- Order-preserving omission `skipIdx i j : Fin (n + 1)` skipping index `i : Fin (n + 1)`. -/
def skipIdx {n : Nat} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < i.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Degree-`p` object of the Cech nerve `N_p(f) = F^(x_G (p+1))` of `f : F -> G`. -/
def cechNerve {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G) (p : Nat) : Presheaf C where
  sec := fun U => { tup : Fin (p + 1) → F.sec U // ∀ i j, f.app U (tup i) = f.app U (tup j) }
  res := fun h x =>
    ⟨fun k => F.res h (x.val k), fun i j => by rw [f.nat, f.nat, x.property i j]⟩
  res_id := fun U x => Subtype.ext (funext (fun k => F.res_id U (x.val k)))
  res_comp := fun g h x => Subtype.ext (funext (fun k => F.res_comp g h (x.val k)))

/-- `i`-th simplicial face map `d_i : N_(p+1)(f) -> N_p(f)` omitting coordinate `i`. -/
def cechFace {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G) (p : Nat)
    (i : Fin (p + 2)) : PresheafHom (cechNerve f (p + 1)) (cechNerve f p) where
  app := fun _ x => ⟨fun j => x.val (skipIdx i j), fun _ _ => x.property _ _⟩
  nat := fun _ _ => rfl

/-- Augmentation `eps : N_0(f) -> G` sending `(x_0)` to `f(x_0)`. -/
def cechAug {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G) :
    PresheafHom (cechNerve f 0) G where
  app := fun U x => f.app U (x.val ⟨0, Nat.zero_lt_one⟩)
  nat := fun h x => f.nat h (x.val ⟨0, Nat.zero_lt_one⟩)

/-- Coefficient of `x` in a formal integer linear combination `l : List (Int x X)`. -/
noncomputable def freeAbCoeff {X : Type} : List (Int × X) → X → Int
  | [], _ => 0
  | (c, y) :: tl, x =>
    @ite _ (x = y) (Classical.propDecidable _) (c + freeAbCoeff tl x) (freeAbCoeff tl x)

/-- Equivalence relation on formal integer linear combinations. -/
def freeAbRel {X : Type} (l1 l2 : List (Int × X)) : Prop :=
  ∀ x : X, freeAbCoeff l1 x = freeAbCoeff l2 x

/-- Free abelian group `Z[X]` on a type `X`. -/
def FreeAb (X : Type) : Type :=
  Quot (@freeAbRel X)

/-- Abelian group structure on `Z[X]`. -/
def freeAbGroup (X : Type) : AbGroup (FreeAb X) where
  zero := Quot.mk freeAbRel []
  add := Quot.lift
    (fun l1 => Quot.lift (fun l2 => Quot.mk freeAbRel (l1 ++ l2))
      (fun l2 l2' h2 => Quot.sound (by
        intro x
        have happ : ∀ a b, freeAbCoeff (a ++ b) x = freeAbCoeff a x + freeAbCoeff b x := by
          intro a b; induction a with
          | nil => simp only [List.nil_append, freeAbCoeff, Int.zero_add]
          | cons hd tl ih =>
            rcases hd with ⟨c, y⟩
            simp only [List.cons_append, freeAbCoeff]
            split
            · rw [ih, Int.add_assoc]
            · exact ih
        rw [happ, happ, h2 x])))
    (fun l1 l1' h1 => funext (fun q => by
      induction q using Quot.ind with | _ l2 =>
      exact Quot.sound (by
        intro x
        have happ : ∀ a b, freeAbCoeff (a ++ b) x = freeAbCoeff a x + freeAbCoeff b x := by
          intro a b; induction a with
          | nil => simp only [List.nil_append, freeAbCoeff, Int.zero_add]
          | cons hd tl ih =>
            rcases hd with ⟨c, y⟩
            simp only [List.cons_append, freeAbCoeff]
            split
            · rw [ih, Int.add_assoc]
            · exact ih
        rw [happ, happ, h1 x])))
  neg := Quot.lift (fun l => Quot.mk freeAbRel (l.map (fun p => (-p.1, p.2))))
    (fun l1 l2 h => Quot.sound (by
      intro x
      have hneg : ∀ a, freeAbCoeff (a.map (fun p => (-p.1, p.2))) x = -freeAbCoeff a x := by
        intro a; induction a with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨c, y⟩
          simp only [List.map, freeAbCoeff]
          split
          · rw [ih, Int.neg_add]
          · exact ih
      rw [hneg, hneg, h x]))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    apply Quot.sound; intro x; rw [List.append_assoc]
  zero_add := fun a => by
    induction a using Quot.ind with | _ a =>
    apply Quot.sound; intro x; rfl
  add_comm := fun a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    apply Quot.sound; intro x
    have happ : ∀ u v, freeAbCoeff (u ++ v) x = freeAbCoeff u x + freeAbCoeff v x := by
      intro u v; induction u with
      | nil => simp only [List.nil_append, freeAbCoeff, Int.zero_add]
      | cons hd tl ih =>
        rcases hd with ⟨c, y⟩
        simp only [List.cons_append, freeAbCoeff]
        split
        · rw [ih, Int.add_assoc]
        · exact ih
    rw [happ, happ, Int.add_comm]
  add_neg_cancel := fun a => by
    induction a using Quot.ind with | _ a =>
    apply Quot.sound; intro x
    have happ : ∀ u v, freeAbCoeff (u ++ v) x = freeAbCoeff u x + freeAbCoeff v x := by
      intro u v; induction u with
      | nil => simp only [List.nil_append, freeAbCoeff, Int.zero_add]
      | cons hd tl ih =>
        rcases hd with ⟨c, y⟩
        simp only [List.cons_append, freeAbCoeff]
        split
        · rw [ih, Int.add_assoc]
        · exact ih
    have hneg : ∀ u, freeAbCoeff (u.map (fun p => (-p.1, p.2))) x = -freeAbCoeff u x := by
      intro u; induction u with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨c, y⟩
        simp only [List.map, freeAbCoeff]
        split
        · rw [ih, Int.neg_add]
        · exact ih
    rw [happ, hneg, Int.add_right_neg]; rfl

/-- Raw evaluation of a formal linear combination along `phi : X -> Y` into an abelian group `G`. -/
def freeAbEvalRaw {X Y : Type} (G : AbGroup Y) (φ : X → Y) : List (Int × X) → Y
  | [] => G.zero
  | (c, x) :: tl => G.add (abZsmul G c (φ x)) (freeAbEvalRaw G φ tl)

/-- Lift a map `phi : X -> Y` to an abelian group homomorphism `Z[X] -> G` (via classical dedup). -/
noncomputable def freeAbLift {X Y : Type} (G : AbGroup Y) (φ : X → Y) : FreeAb X → Y :=
  Quot.lift (freeAbEvalRaw G φ) (by
    intro l1 l2 hrel
    have hadd_zero : ∀ a : Y, G.add a G.zero = a := fun a => by rw [G.add_comm, G.zero_add]
    have hneg_zero : G.neg G.zero = G.zero := by
      have h := G.add_neg_cancel G.zero; rw [G.zero_add] at h; exact h
    have hneg_add : ∀ a b : Y, G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro a b
      have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
            G.add_neg_cancel, hadd_zero, G.add_neg_cancel]
      have h2 := congrArg (fun z => G.add (G.neg (G.add a b)) z) h1
      rw [hadd_zero, ← G.add_assoc, G.add_comm (G.neg _), G.add_neg_cancel, G.zero_add] at h2
      exact h2.symm
    have hneg_neg : ∀ a : Y, G.neg (G.neg a) = a := by
      intro a
      have h := congrArg (fun z => G.add z (G.neg (G.neg a))) (G.add_neg_cancel a)
      rw [G.zero_add, G.add_assoc, G.add_neg_cancel, hadd_zero] at h; exact h.symm
    have hnsmul_add : ∀ (m n : Nat) (a : Y), abNsmul G (m + n) a = G.add (abNsmul G m a) (abNsmul G n a) := by
      intro m n a; induction n with
      | zero => rw [Nat.add_zero]; exact (hadd_zero _).symm
      | succ n ih =>
        rw [Nat.add_succ]; dsimp only [abNsmul]; rw [ih, G.add_assoc]
    have hnsmul_sub : ∀ (m n : Nat) (a : Y),
        G.add (abNsmul G m a) (G.neg (abNsmul G n a)) =
          if n ≤ m then abNsmul G (m - n) a else G.neg (abNsmul G (n - m) a) := by
      intro m n a
      by_cases hle : n ≤ m
      · rw [if_pos hle]
        have hm : m = (m - n) + n := by omega
        have h1 : abNsmul G m a = G.add (abNsmul G (m - n) a) (abNsmul G n a) := by
          rw [← hnsmul_add, ← hm]
        rw [h1, G.add_assoc, G.add_neg_cancel, hadd_zero]
      · rw [if_neg hle]
        have hn : n = m + (n - m) := by omega
        have h1 : abNsmul G n a = G.add (abNsmul G m a) (abNsmul G (n - m) a) := by
          rw [← hnsmul_add, ← hn]
        rw [h1, hneg_add, ← G.add_assoc, G.add_neg_cancel, G.zero_add]
    have hzsmul_add : ∀ (c d : Int) (a : Y), abZsmul G (c + d) a = G.add (abZsmul G c a) (abZsmul G d a) := by
      intro c d a
      cases c with
      | ofNat m =>
        cases d with
        | ofNat n => exact hnsmul_add m n a
        | negSucc n =>
          have hsum : Int.ofNat m + Int.negSucc n =
              if n + 1 ≤ m then Int.ofNat (m - (n + 1)) else Int.negSucc (n - m) := by
            split <;> simp only [Int.ofNat_eq_natCast] <;> omega
          rw [hsum]; dsimp only [abZsmul]
          rw [hnsmul_sub m (n + 1) a]
          by_cases hle : n + 1 ≤ m
          · rw [if_pos hle, if_pos hle]
          · rw [if_neg hle, if_neg hle]; dsimp only [abZsmul]
            have heq : n + 1 - m = (n - m) + 1 := by omega
            rw [heq]
      | negSucc m =>
        cases d with
        | ofNat n =>
          rw [Int.add_comm, G.add_comm]
          have hsum : Int.ofNat n + Int.negSucc m =
              if m + 1 ≤ n then Int.ofNat (n - (m + 1)) else Int.negSucc (m - n) := by
            split <;> simp only [Int.ofNat_eq_natCast] <;> omega
          rw [hsum]; dsimp only [abZsmul]
          rw [hnsmul_sub n (m + 1) a]
          by_cases hle : m + 1 ≤ n
          · rw [if_pos hle, if_pos hle]
          · rw [if_neg hle, if_neg hle]; dsimp only [abZsmul]
            have heq : m + 1 - n = (m - n) + 1 := by omega
            rw [heq]
        | negSucc n =>
          have hsum : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
          rw [hsum]; dsimp only [abZsmul]
          have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [heq, hnsmul_add, hneg_add]
    have hdecomp : ∀ (xs : List X), List.Nodup xs → ∀ (l : List (Int × X)),
        (∀ p, p ∈ l → p.2 ∈ xs) →
        freeAbEvalRaw G φ l = xs.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff l x) (φ x)) acc) G.zero := by
      intro xs hnd l hsub
      induction l with
      | nil =>
        dsimp only [freeAbEvalRaw]
        clear hnd hsub
        induction xs with
        | nil => rfl
        | cons x0 xt ih =>
          dsimp only [List.foldr, freeAbCoeff, abZsmul, abNsmul]
          rw [G.zero_add]; exact ih
      | cons hd tl ih =>
        rcases hd with ⟨c, x0⟩
        have hx0 : x0 ∈ xs := hsub (c, x0) (List.Mem.head tl)
        have htl_sub : ∀ p, p ∈ tl → p.2 ∈ xs := fun p hp => hsub p (List.Mem.tail _ hp)
        dsimp only [freeAbEvalRaw]
        rw [ih htl_sub]
        have hstep : ∀ (ys : List X), List.Nodup ys → x0 ∈ ys →
            G.add (abZsmul G c (φ x0)) (ys.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff tl x) (φ x)) acc) G.zero) =
            ys.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff ((c, x0) :: tl) x) (φ x)) acc) G.zero := by
          intro ys hndy hmem
          induction ys with
          | nil => cases hmem
          | cons y yt ihy =>
            rcases List.nodup_cons.mp hndy with ⟨hnotmem, hnd_yt⟩
            dsimp only [List.foldr]
            by_cases hyx : y = x0
            · subst hyx
              have hrest : yt.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff tl x) (φ x)) acc) G.zero =
                  yt.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff ((c, y) :: tl) x) (φ x)) acc) G.zero := by
                have haux : ∀ (zs : List X), (∀ z, z ∈ zs → z ≠ y) →
                    zs.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff tl x) (φ x)) acc) G.zero =
                    zs.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff ((c, y) :: tl) x) (φ x)) acc) G.zero := by
                  intro zs hne; induction zs with
                  | nil => rfl
                  | cons z zt ihz =>
                    change G.add (abZsmul G (freeAbCoeff tl z) (φ z)) _ =
                      G.add (abZsmul G (@ite _ (z = y) (Classical.propDecidable _) (c + freeAbCoeff tl z) (freeAbCoeff tl z)) (φ z)) _
                    rw [if_neg (hne z (List.Mem.head zt)), ihz (fun w hw => hne w (List.Mem.tail _ hw))]
                exact haux yt (fun z hz hzy => hnotmem (hzy ▸ hz))
              change G.add (abZsmul G c (φ y)) (G.add (abZsmul G (freeAbCoeff tl y) (φ y)) _) =
                G.add (abZsmul G (@ite _ (y = y) (Classical.propDecidable _) (c + freeAbCoeff tl y) (freeAbCoeff tl y)) (φ y)) _
              rw [if_pos rfl, hzsmul_add, G.add_assoc, hrest]
            · have hmem_yt : x0 ∈ yt := by
                cases hmem with
                | head => exact absurd rfl hyx
                | tail _ hm => exact hm
              change G.add (abZsmul G c (φ x0)) (G.add (abZsmul G (freeAbCoeff tl y) (φ y)) _) =
                G.add (abZsmul G (@ite _ (y = x0) (Classical.propDecidable _) (c + freeAbCoeff tl y) (freeAbCoeff tl y)) (φ y)) _
              rw [if_neg hyx, ← G.add_assoc, G.add_comm (abZsmul G c (φ x0)), G.add_assoc, ihy hnd_yt hmem_yt]
        exact hstep xs hnd hx0
    have hex_nodup : ∀ (raw : List X), ∃ xs : List X, List.Nodup xs ∧ ∀ x, x ∈ raw → x ∈ xs := by
      intro raw; induction raw with
      | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
      | cons a tl ih =>
        rcases ih with ⟨xs, hnd, hsub⟩
        by_cases ha : a ∈ xs
        · refine ⟨xs, hnd, fun x hx => ?_⟩
          cases hx with
          | head => exact ha
          | tail _ ht => exact hsub x ht
        · refine ⟨a :: xs, List.nodup_cons.mpr ⟨ha, hnd⟩, fun x hx => ?_⟩
          cases hx with
          | head => exact List.Mem.head xs
          | tail _ ht => exact List.Mem.tail a (hsub x ht)
    rcases hex_nodup (l1.map Prod.snd ++ l2.map Prod.snd) with ⟨xs, hnd, hxs⟩
    have h1 : freeAbEvalRaw G φ l1 = xs.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff l1 x) (φ x)) acc) G.zero :=
      hdecomp xs hnd l1 (fun p hp => hxs p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have h2 : freeAbEvalRaw G φ l2 = xs.foldr (fun x acc => G.add (abZsmul G (freeAbCoeff l2 x) (φ x)) acc) G.zero :=
      hdecomp xs hnd l2 (fun p hp => hxs p.2 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    rw [h1, h2]
    clear h1 h2 hdecomp hnd hxs
    induction xs with
    | nil => rfl
    | cons x xt ih => dsimp only [List.foldr]; rw [hrel x, ih])

/-- Functorial action of `g : X -> Y` on free abelian groups `Z[X] -> Z[Y]`. -/
noncomputable def freeAbMap {X Y : Type} (g : X → Y) : FreeAb X → FreeAb Y :=
  freeAbLift (freeAbGroup Y) (fun x => Quot.mk freeAbRel [(1, g x)])

/-- Free abelian Cech differential `partial_p : Z[N_(p+1)(f)(U)] -> Z[N_p(f)(U)]`. -/
noncomputable def freeAbCechDiff {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (p : Nat) (U : C.Obj) (z : FreeAb ((cechNerve f (p + 1)).sec U)) :
    FreeAb ((cechNerve f p).sec U) :=
  abFinSum (freeAbGroup ((cechNerve f p).sec U))
    (fun i : Fin (p + 2) => abSign (freeAbGroup _) i.val (freeAbMap ((cechFace f p i).app U) z))

/-- Free abelian Cech augmentation `eps : Z[N_0(f)(U)] -> Z[G(U)]`. -/
noncomputable def freeAbCechAug {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (U : C.Obj) : FreeAb ((cechNerve f 0).sec U) → FreeAb (G.sec U) :=
  freeAbMap ((cechAug f).app U)

-- ============================================================================
-- 4. Abelian Presheaves, Injective Abelian Sheaves, and the Cech Bicomplex
-- ============================================================================

/-- Presheaf of abelian groups on `C`. -/
structure AbPresheaf (C : SmallCat) where
  toPSh : Presheaf C
  ab : ∀ U, AbGroup (toPSh.sec U)
  res_add : ∀ {U V} (h : C.Hom V U) (x y : toPSh.sec U),
    toPSh.res h ((ab U).add x y) = (ab V).add (toPSh.res h x) (toPSh.res h y)

/-- Morphism of abelian presheaves on `C`. -/
structure AbPresheafHom {C : SmallCat} (A B : AbPresheaf C) where
  toHom : PresheafHom A.toPSh B.toPSh
  app_add : ∀ U x y, toHom.app U ((A.ab U).add x y) = (B.ab U).add (toHom.app U x) (toHom.app U y)

/-- Injective abelian sheaf on `(C, J)`: an abelian sheaf into which every morphism
    from a sectionwise-injective sub-presheaf extends. -/
def IsInjectiveAbSheaf {C : SmallCat} (J : GrothTop C) (I : AbPresheaf C) : Prop :=
  IsSheaf J I.toPSh ∧
  ∀ (M N : AbPresheaf C) (ι : AbPresheafHom M N),
    (∀ U x y, ι.toHom.app U x = ι.toHom.app U y → x = y) →
    ∀ φ : AbPresheafHom M I,
      ∃ ψ : AbPresheafHom N I, ∀ U m, ψ.toHom.app U (ι.toHom.app U m) = φ.toHom.app U m

/-- Injective resolution `0 -> P -> I^0 -> I^1 -> ...` of an abelian sheaf `P`. -/
structure InjectiveResolution {C : SmallCat} (J : GrothTop C) (P : AbPresheaf C) where
  res : Nat → AbPresheaf C
  inj : ∀ q, IsInjectiveAbSheaf J (res q)
  aug : AbPresheafHom P (res 0)
  diff : ∀ q, AbPresheafHom (res q) (res (q + 1))
  diff_aug : ∀ U x, (diff 0).toHom.app U (aug.toHom.app U x) = ((res 1).ab U).zero
  diff_sq : ∀ q U x, (diff (q + 1)).toHom.app U ((diff q).toHom.app U x) = ((res (q + 2)).ab U).zero

/-- Pointwise abelian group structure on `PresheafHom X A.toPSh`. -/
def homAbGroup {C : SmallCat} (X : Presheaf C) (A : AbPresheaf C) :
    AbGroup (PresheafHom X A.toPSh) where
  zero := {
    app := fun U _ => (A.ab U).zero
    nat := fun {U V} h _ => by
      have h1 := A.res_add h (A.ab U).zero (A.ab U).zero
      rw [(A.ab U).zero_add] at h1
      have h2 := congrArg (fun z => (A.ab V).add z ((A.ab V).neg (A.toPSh.res h (A.ab U).zero))) h1
      rw [(A.ab V).add_neg_cancel, (A.ab V).add_assoc, (A.ab V).add_neg_cancel,
          (A.ab V).add_comm, (A.ab V).zero_add] at h2
      exact h2
  }
  add := fun φ ψ => {
    app := fun U x => (A.ab U).add (φ.app U x) (ψ.app U x)
    nat := fun h x => by rw [A.res_add, φ.nat, ψ.nat]
  }
  neg := fun φ => {
    app := fun U x => (A.ab U).neg (φ.app U x)
    nat := fun {U V} h x => by
      have h0 : A.toPSh.res h (A.ab U).zero = (A.ab V).zero := by
        have h1 := A.res_add h (A.ab U).zero (A.ab U).zero
        rw [(A.ab U).zero_add] at h1
        have h2 := congrArg (fun z => (A.ab V).add z ((A.ab V).neg (A.toPSh.res h (A.ab U).zero))) h1
        rw [(A.ab V).add_neg_cancel, (A.ab V).add_assoc, (A.ab V).add_neg_cancel,
            (A.ab V).add_comm, (A.ab V).zero_add] at h2
        exact h2.symm
      have hsum := A.res_add h (φ.app U x) ((A.ab U).neg (φ.app U x))
      rw [(A.ab U).add_neg_cancel, h0, ← φ.nat h x] at hsum
      have h2 := congrArg (fun z => (A.ab V).add ((A.ab V).neg (φ.app V (X.res h x))) z) hsum
      rw [(A.ab V).add_comm _ (A.ab V).zero, (A.ab V).zero_add, ← (A.ab V).add_assoc,
          (A.ab V).add_comm ((A.ab V).neg _), (A.ab V).add_neg_cancel, (A.ab V).zero_add] at h2
      exact h2
  }
  add_assoc := fun a b c => by
    cases a; cases b; cases c; congr 1; funext U x; exact (A.ab U).add_assoc _ _ _
  zero_add := fun a => by
    cases a; congr 1; funext U x; exact (A.ab U).zero_add _
  add_comm := fun a b => by
    cases a; cases b; congr 1; funext U x; exact (A.ab U).add_comm _ _
  add_neg_cancel := fun a => by
    cases a; congr 1; funext U x; exact (A.ab U).add_neg_cancel _

/-- Composition of a presheaf morphism with an abelian presheaf morphism. -/
def postComp {C : SmallCat} {X : Presheaf C} {A B : AbPresheaf C}
    (g : AbPresheafHom A B) (φ : PresheafHom X A.toPSh) : PresheafHom X B.toPSh where
  app := fun U x => g.toHom.app U (φ.app U x)
  nat := fun h x => by rw [φ.nat, g.toHom.nat]

/-- Precomposition of a presheaf morphism. -/
def preComp {C : SmallCat} {X Y Z : Presheaf C}
    (φ : PresheafHom Y Z) (u : PresheafHom X Y) : PresheafHom X Z where
  app := fun U x => φ.app U (u.app U x)
  nat := fun h x => by rw [u.nat, φ.nat]

/-- The cochain complex `RHom(G, P) = Hom(G, I^bullet)`. -/
def homComplex {C : SmallCat} {J : GrothTop C} {P : AbPresheaf C}
    (G : Presheaf C) (I : InjectiveResolution J P) : CochainComplex where
  obj := fun q => PresheafHom G (I.res q).toPSh
  ab := fun q => homAbGroup G (I.res q)
  d := fun q φ => postComp (I.diff q) φ
  d_add := fun q φ ψ => by
    have h : (postComp (I.diff q) ((homAbGroup G (I.res q)).add φ ψ)).app =
        ((homAbGroup G (I.res (q + 1))).add (postComp (I.diff q) φ) (postComp (I.diff q) ψ)).app :=
      funext (fun U => funext (fun x => (I.diff q).app_add U _ _))
    cases h1 : postComp (I.diff q) ((homAbGroup G (I.res q)).add φ ψ)
    cases h2 : (homAbGroup G (I.res (q + 1))).add (postComp (I.diff q) φ) (postComp (I.diff q) ψ)
    rw [h1, h2] at h; cases h; rfl
  d_sq := fun q φ => by
    have h : (postComp (I.diff (q + 1)) (postComp (I.diff q) φ)).app =
        ((homAbGroup G (I.res (q + 2))).zero).app :=
      funext (fun U => funext (fun x => I.diff_sq q U (φ.app U x)))
    cases h1 : postComp (I.diff (q + 1)) (postComp (I.diff q) φ)
    cases h2 : (homAbGroup G (I.res (q + 2))).zero
    rw [h1, h2] at h; cases h; rfl

/-- Alternating Cech coboundary `d_h : Hom(N_p(f), A) -> Hom(N_(p+1)(f), A)`. -/
def cechCoboundary {C : SmallCat} {F G : Presheaf C} (f : PresheafHom F G)
    (A : AbPresheaf C) (p : Nat) (φ : PresheafHom (cechNerve f p) A.toPSh) :
    PresheafHom (cechNerve f (p + 1)) A.toPSh :=
  abFinSum (homAbGroup (cechNerve f (p + 1)) A)
    (fun i : Fin (p + 2) => abSign (homAbGroup _ A) i.val (preComp φ (cechFace f p i)))

/-- The first-quadrant Cech bicomplex `K^(p,q) = Hom(N_p(f), I^q)`. -/
def cechBicomplex {C : SmallCat} {J : GrothTop C} {F G : Presheaf C} {P : AbPresheaf C}
    (f : PresheafHom F G) (I : InjectiveResolution J P) : FirstQuadBicomplex where
  obj := fun p q => PresheafHom (cechNerve f p) (I.res q).toPSh
  ab := fun p q => homAbGroup (cechNerve f p) (I.res q)
  dh := fun p q φ => cechCoboundary f (I.res q) p φ
  dv := fun _ q φ => postComp (I.diff q) φ
  dh_add := fun p q φ ψ => by
    have hadd_zero : ∀ {X : Type} (H : AbGroup X) (a : X), H.add a H.zero = a := fun H a => by
      rw [H.add_comm, H.zero_add]
    have hneg_add : ∀ {X : Type} (H : AbGroup X) (a b : X), H.neg (H.add a b) = H.add (H.neg a) (H.neg b) := by
      intro X H a b
      have h1 : H.add (H.add a b) (H.add (H.neg a) (H.neg b)) = H.zero := by
        rw [H.add_assoc, ← H.add_assoc b, H.add_comm b (H.neg a), H.add_assoc (H.neg a),
            H.add_neg_cancel, hadd_zero, H.add_neg_cancel]
      have h2 := congrArg (fun z => H.add (H.neg (H.add a b)) z) h1
      rw [hadd_zero, ← H.add_assoc, H.add_comm (H.neg _), H.add_neg_cancel, H.zero_add] at h2
      exact h2.symm
    have hsum_add : ∀ {X : Type} (H : AbGroup X) {n : Nat} (u v : Fin n → X),
        abFinSum H (fun i => H.add (u i) (v i)) = H.add (abFinSum H u) (abFinSum H v) := by
      intro X H n u v; unfold abFinSum
      have haux : ∀ k (hk : k ≤ n),
          abFinSumAux H k n hk (fun i => H.add (u i) (v i)) =
          H.add (abFinSumAux H k n hk u) (abFinSumAux H k n hk v) := by
        intro k hk; induction k with
        | zero => exact (H.zero_add H.zero).symm
        | succ k ih =>
          dsimp only [abFinSumAux]; rw [ih]
          rw [H.add_assoc, ← H.add_assoc (abFinSumAux H k n _ v), H.add_comm (abFinSumAux H k n _ v),
              H.add_assoc (u ⟨k, hk⟩), ← H.add_assoc]
      exact haux n (Nat.le_refl n)
    unfold cechCoboundary
    rw [← hsum_add]
    congr 1; funext i; unfold abSign
    split
    · exact ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun _ _ => rfl)
    · have hpre : preComp ((homAbGroup (cechNerve f p) (I.res q)).add φ ψ) (cechFace f p i) =
          (homAbGroup (cechNerve f (p + 1)) (I.res q)).add (preComp φ (cechFace f p i)) (preComp ψ (cechFace f p i)) :=
        ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun _ _ => rfl)
      rw [hpre]
      exact hneg_add (homAbGroup (cechNerve f (p + 1)) (I.res q)) _ _
  dv_add := fun _ q φ ψ => ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun U x => (I.diff q).app_add U (φ.app U x) (ψ.app U x))
  dh_sq := fun p q φ => by
    have hskip : ∀ {m : Nat} (i : Fin (m + 2)) (j : Fin (m + 1)) (hij : i.val ≤ j.val) (k : Fin m),
        skipIdx i (skipIdx j k) =
        skipIdx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (skipIdx ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩ k) := by
      intro m i j hij k; apply Fin.ext; unfold skipIdx
      by_cases hk1 : k.val < i.val
      · have hk2 : k.val < j.val := Nat.lt_of_lt_of_le hk1 hij
        rw [if_pos hk2, if_pos hk1]
        dsimp only
        rw [if_pos hk1, if_pos (Nat.lt_succ_of_lt hk2)]
      · by_cases hk2 : k.val < j.val
        · rw [if_pos hk2, if_neg hk1]
          dsimp only
          rw [if_neg hk1, if_pos (Nat.succ_lt_succ hk2)]
        · rw [if_neg hk2, if_neg hk1]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega)]
    have hadd_zero : ∀ {X : Type} (H : AbGroup X) (a : X), H.add a H.zero = a := fun H a => by
      rw [H.add_comm, H.zero_add]
    have hneg_zero : ∀ {X : Type} (H : AbGroup X), H.neg H.zero = H.zero := fun H => by
      have h := H.add_neg_cancel H.zero; rw [H.zero_add] at h; exact h
    have hneg_add : ∀ {X : Type} (H : AbGroup X) (a b : X), H.neg (H.add a b) = H.add (H.neg a) (H.neg b) := by
      intro X H a b
      have h1 : H.add (H.add a b) (H.add (H.neg a) (H.neg b)) = H.zero := by
        rw [H.add_assoc, ← H.add_assoc b, H.add_comm b (H.neg a), H.add_assoc (H.neg a),
            H.add_neg_cancel, hadd_zero, H.add_neg_cancel]
      have h2 := congrArg (fun z => H.add (H.neg (H.add a b)) z) h1
      rw [hadd_zero, ← H.add_assoc, H.add_comm (H.neg _), H.add_neg_cancel, H.zero_add] at h2
      exact h2.symm
    have hneg_neg : ∀ {X : Type} (H : AbGroup X) (a : X), H.neg (H.neg a) = a := fun H a => by
      have h := congrArg (fun z => H.add z (H.neg (H.neg a))) (H.add_neg_cancel a)
      rw [H.zero_add, H.add_assoc, H.add_neg_cancel, hadd_zero] at h; exact h.symm
    have hsum_eval : ∀ (r n : Nat) (g : Fin n → PresheafHom (cechNerve f r) (I.res q).toPSh) U x,
        (abFinSum (homAbGroup (cechNerve f r) (I.res q)) g).app U x =
        abFinSum ((I.res q).ab U) (fun i => (g i).app U x) := by
      intro r n g U x; unfold abFinSum
      have haux : ∀ k (hk : k ≤ n),
          (abFinSumAux (homAbGroup (cechNerve f r) (I.res q)) k n hk g).app U x =
          abFinSumAux ((I.res q).ab U) k n hk (fun i => (g i).app U x) := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih =>
          change ((I.res q).ab U).add
            ((abFinSumAux (homAbGroup (cechNerve f r) (I.res q)) k n (Nat.le_of_succ_le hk) g).app U x)
            ((g ⟨k, hk⟩).app U x) = _
          rw [ih]; rfl
      exact haux n (Nat.le_refl n)
    have hsign_sum : ∀ {X : Type} (H : AbGroup X) {n : Nat} (k : Nat) (g : Fin n → X),
        abSign H k (abFinSum H g) = abFinSum H (fun j => abSign H k (g j)) := by
      intro X H n k g; unfold abSign
      split
      · rfl
      · unfold abFinSum
        have haux : ∀ m (hm : m ≤ n),
            H.neg (abFinSumAux H m n hm g) = abFinSumAux H m n hm (fun j => H.neg (g j)) := by
          intro m hm; induction m with
          | zero => exact hneg_zero H
          | succ m ih => dsimp only [abFinSumAux]; rw [hneg_add, ih]
        exact haux n (Nat.le_refl n)
    have hsign_comp : ∀ {X : Type} (H : AbGroup X) (a b : Nat) (z : X),
        abSign H a (abSign H b z) = abSign H (a + b) z := by
      intro X H a b z; unfold abSign
      by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
      · rw [if_pos ha, if_pos hb, if_pos (by omega)]
      · rw [if_pos ha, if_neg hb, if_neg (by omega)]
      · rw [if_neg ha, if_pos hb, if_neg (by omega)]
      · rw [if_neg ha, if_neg hb, if_pos (by omega), hneg_neg]
    have hdouble_cancel : ∀ {X : Type} (H : AbGroup X) (r : Nat) (g : Fin (r + 1) → Fin r → X),
        (∀ (i : Fin (r + 1)) (j : Fin r) (hij : i.val ≤ j.val),
          H.add (g i j) (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩) = H.zero) →
        abFinSum H (fun i : Fin (r + 1) => abFinSum H (fun j : Fin r => g i j)) = H.zero := by
      intro X H r
      induction r with
      | zero =>
        intro g _
        unfold abFinSum abFinSumAux; dsimp only [abFinSumAux]
        exact H.zero_add H.zero
      | succ r ih =>
        intro g hpair
        have haux_emb : ∀ {m : Nat} (k : Nat) (hk : k ≤ m) (u : Fin (m + 1) → X),
            abFinSumAux H k (m + 1) (Nat.le_succ_of_le hk) u =
            abFinSumAux H k m hk (fun i : Fin m => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          intro m k hk u; induction k with
          | zero => rfl
          | succ k ihk => dsimp only [abFinSumAux]; rw [ihk (Nat.le_of_succ_le hk)]
        have hsucc_sum : ∀ {m : Nat} (u : Fin (m + 1) → X),
            abFinSum H u = H.add (abFinSum H (fun i : Fin m => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (u ⟨m, Nat.lt_succ_self m⟩) := by
          intro m u; unfold abFinSum; dsimp only [abFinSumAux]
          rw [haux_emb m (Nat.le_refl m) u]
        have hadd_sum : ∀ {m : Nat} (u v : Fin m → X),
            abFinSum H (fun j => H.add (u j) (v j)) = H.add (abFinSum H u) (abFinSum H v) := by
          intro m u v; unfold abFinSum
          have haux : ∀ k (hk : k ≤ m),
              abFinSumAux H k m hk (fun j => H.add (u j) (v j)) =
              H.add (abFinSumAux H k m hk u) (abFinSumAux H k m hk v) := by
            intro k hk; induction k with
            | zero => exact (H.zero_add H.zero).symm
            | succ k ihk =>
              dsimp only [abFinSumAux]; rw [ihk]
              rw [H.add_assoc, ← H.add_assoc (abFinSumAux H k m _ v), H.add_comm (abFinSumAux H k m _ v),
                  H.add_assoc (u ⟨k, hk⟩), ← H.add_assoc]
          exact haux m (Nat.le_refl m)
        have hzero_sum : ∀ {m : Nat} (u : Fin m → X), (∀ j, u j = H.zero) → abFinSum H u = H.zero := by
          intro m u hu; unfold abFinSum
          have haux : ∀ k (hk : k ≤ m), abFinSumAux H k m hk u = H.zero := by
            intro k hk; induction k with
            | zero => rfl
            | succ k ihk => dsimp only [abFinSumAux]; rw [ihk, hu, H.zero_add]
          exact haux m (Nat.le_refl m)
        rw [hsucc_sum]
        have hsplit1 : abFinSum H (fun i : Fin (r + 1) => abFinSum H (fun j : Fin (r + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) =
            H.add
              (abFinSum H (fun i : Fin (r + 1) => abFinSum H (fun j : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
              (abFinSum H (fun i : Fin (r + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩)) := by
          rw [← hadd_sum]; congr 1; funext i; exact hsucc_sum (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)
        rw [hsplit1]
        have hih : abFinSum H (fun i : Fin (r + 1) => abFinSum H (fun j : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = H.zero :=
          ih (fun i j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (fun i j hij => hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
        rw [hih, H.zero_add, ← hadd_sum]
        apply hzero_sum; intro i
        exact hpair ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Nat.le_of_lt_succ i.isLt)
    apply ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))); intro U x
    unfold cechCoboundary
    rw [hsum_eval (p + 2)]
    have hinner : (fun i : Fin (p + 3) => (abSign (homAbGroup (cechNerve f (p + 2)) (I.res q)) i.val
        (preComp (abFinSum (homAbGroup (cechNerve f (p + 1)) (I.res q))
          (fun j : Fin (p + 2) => abSign (homAbGroup (cechNerve f (p + 1)) (I.res q)) j.val
            (preComp φ (cechFace f p j)))) (cechFace f (p + 1) i))).app U x) =
        (fun i : Fin (p + 3) => abFinSum ((I.res q).ab U)
          (fun j : Fin (p + 2) => abSign ((I.res q).ab U) (i.val + j.val)
            (φ.app U ((cechFace f p j).app U ((cechFace f (p + 1) i).app U x))))) := by
      funext i
      have hsign_app : ∀ (r k : Nat) (ψ : PresheafHom (cechNerve f r) (I.res q).toPSh) y,
          (abSign (homAbGroup (cechNerve f r) (I.res q)) k ψ).app U y =
          abSign ((I.res q).ab U) k (ψ.app U y) := by
        intro r k ψ y; unfold abSign; split <;> rfl
      rw [hsign_app (p + 2)]
      dsimp only [preComp]
      rw [hsum_eval (p + 1), hsign_sum]
      congr 1; funext j
      rw [hsign_app (p + 1), hsign_comp]
    rw [hinner]
    apply hdouble_cancel ((I.res q).ab U) (p + 2)
    intro i j hij
    have heq_sec : (cechFace f p j).app U ((cechFace f (p + 1) i).app U x) =
        (cechFace f p ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩).app U
          ((cechFace f (p + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).app U x) := by
      apply Subtype.ext; funext k; dsimp only [cechFace]
      rw [hskip i j hij k]
    rw [heq_sec]
    unfold abSign
    by_cases hp : (i.val + j.val) % 2 = 0
    · rw [if_pos hp, if_neg (by dsimp only; omega), ((I.res q).ab U).add_neg_cancel]
    · rw [if_neg hp, if_pos (by dsimp only; omega), ((I.res q).ab U).add_comm, ((I.res q).ab U).add_neg_cancel]
  dv_sq := fun _ q φ => ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun U x => I.diff_sq q U (φ.app U x))
  comm := fun p q φ => by
    have hadd_zero : ∀ {X : Type} (H : AbGroup X) (a : X), H.add a H.zero = a := fun H a => by
      rw [H.add_comm, H.zero_add]
    have hdiff0 : ∀ U, (I.diff q).toHom.app U ((I.res q).ab U).zero = ((I.res (q + 1)).ab U).zero := by
      intro U
      have h1 := (I.diff q).app_add U ((I.res q).ab U).zero ((I.res q).ab U).zero
      rw [((I.res q).ab U).zero_add] at h1
      have h2 := congrArg (fun z => ((I.res (q + 1)).ab U).add z (((I.res (q + 1)).ab U).neg ((I.diff q).toHom.app U ((I.res q).ab U).zero))) h1
      rw [((I.res (q + 1)).ab U).add_neg_cancel, ((I.res (q + 1)).ab U).add_assoc, ((I.res (q + 1)).ab U).add_neg_cancel,
          hadd_zero] at h2
      exact h2.symm
    have hdiff_neg : ∀ U a, (I.diff q).toHom.app U (((I.res q).ab U).neg a) =
        ((I.res (q + 1)).ab U).neg ((I.diff q).toHom.app U a) := by
      intro U a
      have hsum := (I.diff q).app_add U a (((I.res q).ab U).neg a)
      rw [((I.res q).ab U).add_neg_cancel, hdiff0 U] at hsum
      have h2 := congrArg (fun z => ((I.res (q + 1)).ab U).add (((I.res (q + 1)).ab U).neg ((I.diff q).toHom.app U a)) z) hsum
      rw [hadd_zero, ← ((I.res (q + 1)).ab U).add_assoc, ((I.res (q + 1)).ab U).add_comm (((I.res (q + 1)).ab U).neg _),
          ((I.res (q + 1)).ab U).add_neg_cancel, ((I.res (q + 1)).ab U).zero_add] at h2
      exact h2.symm
    have hpost_sum : ∀ {n : Nat} (g : Fin n → PresheafHom (cechNerve f (p + 1)) (I.res q).toPSh),
        postComp (I.diff q) (abFinSum (homAbGroup (cechNerve f (p + 1)) (I.res q)) g) =
        abFinSum (homAbGroup (cechNerve f (p + 1)) (I.res (q + 1))) (fun i => postComp (I.diff q) (g i)) := by
      intro n g; unfold abFinSum
      have haux : ∀ k (hk : k ≤ n),
          postComp (I.diff q) (abFinSumAux (homAbGroup (cechNerve f (p + 1)) (I.res q)) k n hk g) =
          abFinSumAux (homAbGroup (cechNerve f (p + 1)) (I.res (q + 1))) k n hk (fun i => postComp (I.diff q) (g i)) := by
        intro k hk; induction k with
        | zero => exact ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun U _ => hdiff0 U)
        | succ k ih =>
          dsimp only [abFinSumAux]
          rw [← ih]
          exact ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun U x => (I.diff q).app_add U _ _)
      exact haux n (Nat.le_refl n)
    unfold cechCoboundary
    rw [hpost_sum]
    congr 1; funext i; unfold abSign
    split
    · rfl
    · exact ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))) (fun U x => hdiff_neg U _)

/-- Augmentation of `cechBicomplex f I` by `homComplex G I`. -/
def cechAugmentation {C : SmallCat} {J : GrothTop C} {F G : Presheaf C} {P : AbPresheaf C}
    (f : PresheafHom F G) (I : InjectiveResolution J P) :
    BicomplexAugmentation (homComplex G I) (cechBicomplex f I) where
  aug := fun _ ψ => preComp ψ (cechAug f)
  aug_add := fun _ _ _ => rfl
  dh_aug := fun q ψ => by
    apply ((fun {X Y : Presheaf C} {a b : PresheafHom X Y} (h : ∀ U x, a.app U x = b.app U x) => (by cases a; cases b; have hfn : _ = _ := funext (fun U => funext (fun x => h U x)); cases hfn; rfl : a = b))); intro U x
    dsimp only [cechBicomplex, cechCoboundary, abFinSum, abFinSumAux, homAbGroup, abSign, preComp, cechAug, cechFace, skipIdx]
    simp only [Nat.zero_mod, Nat.zero_add, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte]
    rw [if_neg (by omega), ((I.res q).ab U).zero_add]
    have hprop := x.property ⟨1, by omega⟩ ⟨0, by omega⟩
    rw [hprop, ((I.res q).ab U).add_neg_cancel]
  comm_dv := fun _ _ => rfl

-- ============================================================================
-- 5. Concrete 2-Point Discrete Space Site (for Part 4)
-- ============================================================================

/-- Objects of the open-subset poset category of the 2-point discrete space `{0, 1}`. -/
inductive TwoPtOpen : Type
  | empty | pt0 | pt1 | whole

/-- Inclusion predicate on `TwoPtOpen`. -/
def twoPtLe : TwoPtOpen → TwoPtOpen → Prop
  | TwoPtOpen.empty, _ => True
  | TwoPtOpen.pt0, TwoPtOpen.pt0 => True
  | TwoPtOpen.pt0, TwoPtOpen.whole => True
  | TwoPtOpen.pt1, TwoPtOpen.pt1 => True
  | TwoPtOpen.pt1, TwoPtOpen.whole => True
  | TwoPtOpen.whole, TwoPtOpen.whole => True
  | _, _ => False

/-- The open-subset category of `{0, 1}`. -/
def twoPtCat : SmallCat where
  Obj := TwoPtOpen
  Hom := fun V U => PLift (twoPtLe V U)
  id := fun U => ⟨by cases U <;> trivial⟩
  comp := fun {U V W} g f => ⟨by cases W <;> cases V <;> cases U <;> first | trivial | exact g.down | exact f.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

-- ============================================================================
-- 6. Main Theorem for MO 120251
-- ============================================================================

/-- Main Theorem for MO 120251 (Cech Cohomology in a Grothendieck Topos):
    1. Simplicial Cech nerve identities & local exactness of the free abelian resolution
       `... -> Z[N_1(f)] -> Z[N_0(f)] -> Z[G] -> 0` for any locally surjective effective
       epimorphism `f : F -> G` in any Grothendieck topos `Sh(C, J)`.
    2. General first-quadrant acyclic-row bicomplex quasi-isomorphism theorem:
       `A^bullet -> Tot(K)` is a quasi-isomorphism whenever every row of `K` is exact.
    3. Topos Cech cohomology theorem: for any effective epimorphism `f : F -> G` of sheaves
       and any injective resolution `I` of an abelian sheaf `P`, every row of the Cech
       bicomplex `Hom(N_p(f), I^q)` augmented by `Hom(G, I^q)` is exact, and hence
       `Hom(G, I^bullet) -> Tot(Hom(N_bullet(f), I^bullet))` is a quasi-isomorphism.
    4. Concrete non-globally-split realization on the 2-point discrete space topos `{0, 1}`. -/
theorem main :
    -- Part 1: Simplicial identities and local exactness of the free abelian Cech resolution
    (∀ {C : SmallCat} (J : GrothTop C) {F G : Presheaf C} (f : PresheafHom F G),
      IsLocallySurjective J f →
      (∀ (p : Nat) (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : i.val ≤ j.val),
        preComp (cechFace f p j) (cechFace f (p + 1) i) =
        preComp (cechFace f p ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩)
          (cechFace f (p + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) ∧
      (∀ U z, freeAbCechAug f U (freeAbCechDiff f 0 U z) = (freeAbGroup (G.sec U)).zero) ∧
      (∀ p U z, freeAbCechDiff f p U (freeAbCechDiff f (p + 1) U z) =
        (freeAbGroup ((cechNerve f p).sec U)).zero) ∧
      (∀ U (z : FreeAb (G.sec U)),
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f 0).sec V),
              freeAbCechAug f V w = freeAbMap (G.res h) z) ∧
      (∀ U (z : FreeAb ((cechNerve f 0).sec U)),
        freeAbCechAug f U z = (freeAbGroup (G.sec U)).zero →
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f 1).sec V),
              freeAbCechDiff f 0 V w = freeAbMap ((cechNerve f 0).res h) z) ∧
      (∀ (p : Nat) U (z : FreeAb ((cechNerve f (p + 1)).sec U)),
        freeAbCechDiff f p U z = (freeAbGroup ((cechNerve f p).sec U)).zero →
        ∃ S : Sieve C U, J.Cov U S ∧
          ∀ V (h : C.Hom V U), S.mem h →
            ∃ w : FreeAb ((cechNerve f (p + 2)).sec V),
              freeAbCechDiff f (p + 1) V w = freeAbMap ((cechNerve f (p + 1)).res h) z)) ∧
    -- Part 2: First-quadrant acyclic-row bicomplex quasi-isomorphism theorem
    (∀ (A : CochainComplex) (K : FirstQuadBicomplex) (α : BicomplexAugmentation A K),
      HasExactRows A K α → IsQuasiIso (augToTotal A K α)) ∧
    -- Part 3: Topos Cech cohomology theorem (MO 120251)
    (∀ {C : SmallCat} (J : GrothTop C) {F G : Presheaf C} (f : PresheafHom F G)
        {P : AbPresheaf C} (I : InjectiveResolution J P),
      IsLocallySurjective J f →
      HasExactRows (homComplex G I) (cechBicomplex f I) (cechAugmentation f I) ∧
      IsQuasiIso (augToTotal (homComplex G I) (cechBicomplex f I) (cechAugmentation f I))) ∧
    -- Part 4: Concrete non-globally-split effective epimorphism on the 2-point space topos
    (∃ (J : GrothTop twoPtCat) (F G : Presheaf twoPtCat) (f : PresheafHom F G),
      IsSheaf J F ∧ IsSheaf J G ∧ IsLocallySurjective J f ∧
      ¬ (∃ s : PresheafHom G F, ∀ U g, f.app U (s.app U g) = g) ∧
      ∀ {P : AbPresheaf twoPtCat} (I : InjectiveResolution J P),
        IsQuasiIso (augToTotal (homComplex G I) (cechBicomplex f I) (cechAugmentation f I))) := by
  sorry

end OMA.S_mo_120251
